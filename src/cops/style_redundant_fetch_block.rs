//! `Style/RedundantFetchBlock`, matched on Prism's AST.
//!
//! Upstream matches `(block $(call _ :fetch _) (args) ${nil? basic_literal?
//! const_type?})`: a literal block (not a numblock or itblock) with no
//! parameters (`||` counts as none, `|;a|` does not) on a `fetch` call with
//! exactly one argument, whose body is empty or one `str`/`sym`/numeric/
//! `true`/`false`/`nil` literal or a constant. Parser shapes reproduced: a
//! string literal spanning source lines is a `dstr` (not basic), as is an
//! empty heredoc; `__FILE__` is a `str`, `__LINE__` an `int`, `__ENCODING__`
//! a `const`; under parser_whitequark `- 1` is an `int`.
//!
//! A constant body needs `SafeForConstants`; a string body needs
//! `frozen_string_literals_enabled?` (the leading comment lines' magic
//! comment, else `AllCops: StringLiteralsFrozenByDefault`). `Rails.cache`
//! receivers and splat, `*`, `**` or brace-less hash arguments are skipped.
//! The correction copies the key and body source through
//! `SourceFile::buffer_bytes`, as Parser's buffer holds them.
//!
//! Upstream quirks kept on purpose: whether `- 1` (sign, space, number) is a
//! literal depends on the parser engine (an `int` under parser_whitequark,
//! below Ruby 3.3; a `-@` send under Prism), so the same file is flagged at
//! TargetRubyVersion 2.7 and not at 3.4; `__ENCODING__` counts as a constant
//! (needs `SafeForConstants`); `Rails&.cache.fetch` and `Rails.cache(x).fetch`
//! are not skipped, as `rails_cache?` matches only `(send (const _ :Rails)
//! :cache)`.

use super::style_string_literals::line_chunks;
use super::util::signed_numeric;
use super::util::{literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::cell::OnceCell;

pub const COP_NAME: &str = "Style/RedundantFetchBlock";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantFetchBlock),
    notes: "zero diffs: spec corpus, src+default repos, SafeForConstants/Safe/\
            StringLiteralsFrozenByDefault/TargetRubyVersion 3.4 variants, magic-comment, \
            `- 1` (2.7 vs 3.4) and ISO-8859-1/Shift_JIS LF/CRLF fixtures (-A byte-identical), \
            difftest -a/-A and specs -A",
};

pub struct RedundantFetchBlock;

struct Configured {
    safe_for_constants: bool,
    correction_safe: bool,
    /// `StringLiteralsFrozenByDefault`, when no magic comment says.
    frozen_by_default: bool,
}

impl super::NativeCop for RedundantFetchBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_some_and(|v| v.truthy());
        let not_false = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe_for_constants: truthy("SafeForConstants"),
            correction_safe: not_false("Safe") && not_false("SafeAutoCorrect"),
            frozen_by_default: config
                .all_cops("StringLiteralsFrozenByDefault")
                .is_some_and(|v| v.truthy()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            cfg: self,
            file,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            frozen: OnceCell::new(),
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

/// The body kinds the pattern accepts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    Str,
    Const,
    Other,
}

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    whitequark: bool,
    /// `frozen_string_literals_enabled?`, computed on first need.
    frozen: OnceCell<bool>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"fetch" {
            return;
        }
        let Some(block) = literal_block(call) else {
            return;
        };
        match block.parameters() {
            None => {}
            Some(p) => {
                let Some(bp) = p.as_block_parameters_node() else {
                    return; // numblock / itblock
                };
                if bp.parameters().is_some() || !bp.locals().is_empty() {
                    return;
                }
            }
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let key = args.iter().next().expect("one argument");
        let body = match block.body() {
            None => None,
            Some(b) => {
                let Some(stmts) = b.as_statements_node() else {
                    return; // rescue / ensure
                };
                let list = stmts.body();
                if list.len() != 1 {
                    return;
                }
                Some(list.iter().next().expect("one statement"))
            }
        };
        let kind = match &body {
            None => Body::Other,
            Some(b) => match self.body_kind(b) {
                Some(k) => k,
                None => return,
            },
        };
        // should_not_check?
        if kind == Body::Const && !self.cfg.safe_for_constants {
            return;
        }
        if kind == Body::Str && !self.frozen_string_literals_enabled() {
            return;
        }
        if call.receiver().is_some_and(|r| rails_cache(&r)) {
            return;
        }
        if key.as_splat_node().is_some() || key.as_keyword_hash_node().is_some() {
            return;
        }

        let src = self.file.source;
        let text = |n: &Node<'_>| {
            let l = n.location();
            src.text(l.start() as usize, l.end() as usize).into_owned()
        };
        let key_src = text(&key);
        let body_src = body.as_ref().map(text);
        let default = body_src.as_deref().unwrap_or("nil");
        let good = format!("fetch({key_src}, {default})");
        let bad = match &body_src {
            Some(b) => format!("fetch({key_src}) {{ {b} }}"),
            None => format!("fetch({key_src}) {{}}"),
        };
        // The correction copies source as Parser's buffer holds it.
        let slice = |n: &Node<'_>, out: &mut Vec<u8>| {
            let l = n.location();
            src.buffer_bytes(l.start() as usize, l.end() as usize, out);
        };
        let mut replacement = b"fetch(".to_vec();
        slice(&key, &mut replacement);
        replacement.extend_from_slice(b", ");
        match &body {
            Some(b) => slice(b, &mut replacement),
            None => replacement.extend_from_slice(b"nil"),
        }
        replacement.push(b')');
        let begin = call.message_loc().expect("fetch selector").start() as usize;
        let end = block.closing_loc().end() as usize;
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `{good}` instead of `{bad}`."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        );
        o.correction_safe = self.cfg.correction_safe;
        self.offenses.push(o);
    }

    /// `basic_literal?` (as `Str` for a `str`, `Other` otherwise) or
    /// `const_type?` for a body statement; `None` for anything else.
    fn body_kind(&self, node: &Node<'_>) -> Option<Body> {
        if node.as_nil_node().is_some()
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
            || node.as_source_line_node().is_some()
        {
            return Some(Body::Other);
        }
        if let Some(c) = node.as_call_node() {
            return (self.whitequark && signed_numeric(&c).is_some()).then_some(Body::Other);
        }
        if let Some(s) = node.as_symbol_node() {
            return (!dsym(&self.file.source.raw, &s)).then_some(Body::Other);
        }
        if node.as_source_file_node().is_some() {
            return Some(Body::Str);
        }
        if let Some(s) = node.as_string_node() {
            // A literal whose content spans source lines is a `dstr` of one
            // `str` per line, as is an empty heredoc (with no children).
            let opening = s.opening_loc().map(|o| o.as_slice()).unwrap_or_default();
            let content = s.content_loc();
            let (b, e) = (content.start() as usize, content.end() as usize);
            if opening.starts_with(b"<<") && b == e {
                return None;
            }
            let plain = opening.starts_with(b"'")
                || opening.starts_with(b"%q")
                || opening.starts_with(b"<<") && opening.contains(&b'\'');
            let chunks = line_chunks(&self.file.source.raw, b, e, !plain);
            return (chunks.len() == 1).then_some(Body::Str);
        }
        if let Some(s) = node.as_interpolated_string_node() {
            // Prism splits a heredoc at a line continuation (`a\` then a
            // newline); Parser joins the lines into one `str`.
            let heredoc = s
                .opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"));
            let parts = s.parts();
            if !heredoc || parts.iter().any(|p| p.as_string_node().is_none()) {
                return None;
            }
            let (first, last) = (parts.iter().next()?, parts.iter().last()?);
            let (b, e) = (
                first.location().start() as usize,
                last.location().end() as usize,
            );
            let chunks = line_chunks(&self.file.source.raw, b, e, true);
            return (chunks.len() == 1).then_some(Body::Str);
        }
        if node.as_constant_read_node().is_some()
            || node.as_constant_path_node().is_some()
            || node.as_source_encoding_node().is_some()
        {
            return Some(Body::Const);
        }
        None
    }

    fn frozen_string_literals_enabled(&self) -> bool {
        *self.frozen.get_or_init(|| {
            let file = self.file;
            let tokens = file.tokens();
            let lines = match tokens.sorted().find(|t| !t.comment()) {
                Some(t) => tokens.line(t) - 1,
                None => file.source.line_count(),
            };
            for line0 in 0..lines {
                if let Some(value) = frozen_string_literal(&file.source.line_text(line0)) {
                    return value.eq_ignore_ascii_case("true");
                }
            }
            self.cfg.frozen_by_default
        })
    }
}

/// Whether Parser makes a `dsym` of a quoted symbol: an empty one (`:""`,
/// `%s()`) or one whose content spans source lines.
fn dsym(src: &[u8], s: &ruby_prism::SymbolNode<'_>) -> bool {
    let Some(opening) = s.opening_loc().map(|l| l.as_slice()) else {
        return false;
    };
    if !(opening.starts_with(b":\"") || opening.starts_with(b":'") || opening.starts_with(b"%s")) {
        return false;
    }
    let v = s.content_loc();
    let (b, e) = (v.start() as usize, v.end() as usize);
    b == e || line_chunks(src, b, e, opening.starts_with(b":\"")).len() > 1
}

/// `(send (const _ :Rails) :cache)`.
fn rails_cache(node: &Node<'_>) -> bool {
    let Some(c) = node.as_call_node() else {
        return false;
    };
    if c.is_safe_navigation()
        || c.name().as_slice() != b"cache"
        || c.arguments().is_some()
        || c.block().is_some()
    {
        return false;
    }
    c.receiver().is_some_and(|r| {
        r.as_constant_read_node()
            .is_some_and(|k| k.name().as_slice() == b"Rails")
            || r.as_constant_path_node()
                .is_some_and(|k| k.name().is_some_and(|n| n.as_slice() == b"Rails"))
    })
}

/// `MagicComment.parse(line).frozen_string_literal` as the raw setting:
/// `Some` when the line specifies one.
fn frozen_string_literal(line: &str) -> Option<String> {
    if let Some(token) = emacs_token(line) {
        return token.split(';').find_map(|t| emacs_value(ruby_strip(t)));
    }
    if vim_comment(line) {
        return None;
    }
    simple_value(line)
}

/// `EmacsComment::REGEXP`, `/-\*-(?<token>.+)-\*-/`.
fn emacs_token(line: &str) -> Option<&str> {
    let marks: Vec<usize> = (0..line.len())
        .filter(|&i| line.as_bytes()[i..].starts_with(b"-*-"))
        .collect();
    for &i in &marks {
        if let Some(&j) = marks.iter().rev().find(|&&j| j >= i + 4) {
            return Some(&line[i + 3..j]);
        }
    }
    None
}

/// `String#strip`: leading whitespace, trailing whitespace and NULs.
fn ruby_strip(s: &str) -> &str {
    let ws = |c: char| matches!(c, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r');
    s.trim_start_matches(ws)
        .trim_end_matches(|c: char| ws(c) || c == '\0')
}

fn is_ruby_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `[[:alnum:]\-_]+` at the start of `s`: its byte length.
fn token_len(s: &str) -> usize {
    s.char_indices()
        .find(|&(_, c)| !(crate::unicode::is_alnum(c) || c == '-' || c == '_'))
        .map_or(s.len(), |(i, _)| i)
}

/// `frozen[_-]string[_-]literal` at the start of `s` (ASCII case-insensitive
/// when `icase`, where `ſ` also matches `s`): the rest of `s`.
fn strip_keyword(s: &str, icase: bool) -> Option<&str> {
    let mut rest = s;
    for (n, part) in ["frozen", "string", "literal"].iter().enumerate() {
        if n > 0 {
            rest = rest.strip_prefix(['_', '-'])?;
        }
        for want in part.chars() {
            let mut it = rest.chars();
            let c = it.next()?;
            let ok = if icase {
                c.eq_ignore_ascii_case(&want) || (want == 's' && c == 'ſ')
            } else {
                c == want
            };
            if !ok {
                return None;
            }
            rest = it.as_str();
        }
    }
    Some(rest)
}

fn skip_space(s: &str) -> &str {
    s.trim_start_matches(|c: char| c.is_ascii() && is_ruby_space(c as u8))
}

/// `/\A#{keyword}\s*:\s*#{TOKEN}\z/` on one Emacs token.
fn emacs_value(t: &str) -> Option<String> {
    let rest = skip_space(strip_keyword(t, false)?);
    let rest = skip_space(rest.strip_prefix(':')?);
    let n = token_len(rest);
    (n > 0 && n == rest.len()).then(|| rest.to_lowercase())
}

/// `VimComment::REGEXP`, `/#\s*vim:\s*(?<token>.+)/`.
fn vim_comment(line: &str) -> bool {
    line.match_indices('#').any(|(i, _)| {
        skip_space(&line[i + 1..])
            .strip_prefix("vim:")
            .is_some_and(|r| !r.is_empty())
    })
}

/// `SimpleComment#extract_frozen_string_literal`:
/// `/\A\s*#\s*#{keyword}:\s*#{TOKEN}\s*\z/io`.
fn simple_value(line: &str) -> Option<String> {
    let rest = skip_space(skip_space(line).strip_prefix('#')?);
    let rest = skip_space(strip_keyword(rest, true)?.strip_prefix(':')?);
    let n = token_len(rest);
    (n > 0 && skip_space(&rest[n..]).is_empty()).then(|| rest[..n].to_string())
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn magic_comments() {
        let v = |s: &str| frozen_string_literal(s);
        assert_eq!(v("# frozen_string_literal: true"), Some("true".into()));
        assert_eq!(
            v("  #  Frozen-String_LITERAL:  TRUE  "),
            Some("TRUE".into())
        );
        assert_eq!(v("# frozen_string_literal: yes"), Some("yes".into()));
        assert_eq!(v("# frozen_string_literal: true # x"), None);
        assert_eq!(v("# frozen_string_literal:"), None);
        assert_eq!(v("x # frozen_string_literal: true"), None);
        assert_eq!(
            v("# -*- coding: utf-8; frozen_string_literal: TRUE -*-"),
            Some("true".into())
        );
        assert_eq!(v("# -*- Frozen_string_literal: true -*-"), None);
        assert_eq!(v("# vim: frozen_string_literal: true"), None);
        assert_eq!(v("# frozen_ſtring_literal: true"), Some("true".into()));
    }

    #[test]
    fn emacs() {
        assert_eq!(emacs_token("-*- a -*-"), Some(" a "));
        assert_eq!(emacs_token("-*--*-"), None);
        assert_eq!(emacs_token("-*-a-*-b-*-"), Some("a-*-b"));
        assert_eq!(emacs_token("x"), None);
    }
}

#[cfg(test)]
mod cop_tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense text, message) per offense.
    fn run(src: &str, yml: &str) -> Vec<(String, String)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-redundant-fetch-block-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = RedundantFetchBlock.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let _ = std::fs::remove_dir_all(&dir);
        offenses
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    const Y34: &str = "AllCops:\n  TargetRubyVersion: 3.4\n";
    const Y32: &str = "AllCops:\n  TargetRubyVersion: 3.2\n";

    fn texts(src: &str, yml: &str) -> Vec<String> {
        run(src, yml).into_iter().map(|(t, _)| t).collect()
    }

    #[test]
    fn literals() {
        let r = run("h.fetch(:k) { 5 }\nh&.fetch(:k) do end\n", Y34);
        assert_eq!(
            r,
            vec![
                (
                    "fetch(:k) { 5 }".into(),
                    "Use `fetch(:k, 5)` instead of `fetch(:k) { 5 }`.".into()
                ),
                (
                    "fetch(:k) do end".into(),
                    "Use `fetch(:k, nil)` instead of `fetch(:k) {}`.".into()
                ),
            ]
        );
        assert_eq!(texts("h.fetch(:k) { || -1r }", Y34).len(), 1);
        assert!(texts("h.fetch(:k) { |;a| 1 }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { _1 }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { 1; 2 }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { (1) }", Y34).is_empty());
        assert!(texts("h.fetch(:k, 1) { 1 }", Y34).is_empty());
        assert!(texts("h.fetch { 1 }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { - 1 }", Y34).is_empty());
        assert_eq!(texts("h.fetch(:k) { - 1 }", Y32).len(), 1);
        assert_eq!(texts("h.fetch(:k) { :a }", Y34).len(), 1);
        assert_eq!(texts("h.fetch(:k) { :\"a\" }", Y34).len(), 1);
        assert!(texts("h.fetch(:k) { :\"\" }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { :'a\nb' }", Y34).is_empty());
        assert_eq!(texts("h.fetch(:k) { :\"a\\\nb\" }", Y34).len(), 1);
        assert!(texts("h.fetch(:k) { :'a\\\nb' }", Y34).is_empty());
        assert!(texts("h.fetch(:k) { %s() }", Y34).is_empty());
        assert_eq!(texts("h.fetch(:k) { %s(a\n) }", Y34).len(), 1);
        assert!(texts("h.fetch(:k) { :\"#{a}\" }", Y34).is_empty());
        assert_eq!(texts("h.fetch(:k) { __LINE__ }", Y34).len(), 1);
    }

    #[test]
    fn skipped_receivers_and_arguments() {
        assert!(texts("Rails.cache.fetch(:k) { 1 }", Y34).is_empty());
        assert!(texts("::Rails.cache.fetch(:k) { 1 }", Y34).is_empty());
        assert_eq!(texts("Rails&.cache.fetch(:k) { 1 }", Y34).len(), 1);
        assert_eq!(texts("Rails.cache(1).fetch(:k) { 1 }", Y34).len(), 1);
        assert!(texts("h.fetch(*a) { 1 }", Y34).is_empty());
        assert!(texts("h.fetch(**a) { 1 }", Y34).is_empty());
        assert!(texts("h.fetch(a: 1) { 1 }", Y34).is_empty());
        assert_eq!(texts("h.fetch({ a: 1 }) { 1 }", Y34).len(), 1);
    }

    #[test]
    fn constants() {
        let safe = "AllCops:\n  TargetRubyVersion: 3.4\nStyle/RedundantFetchBlock:\n  SafeForConstants: true\n";
        assert!(texts("h.fetch(:k) { A }", Y34).is_empty());
        assert_eq!(texts("h.fetch(:k) { A::B }", safe).len(), 1);
        assert_eq!(texts("h.fetch(:k) { __ENCODING__ }", safe).len(), 1);
    }

    #[test]
    fn strings() {
        let fsl = "# frozen_string_literal: true\nh.fetch(:k) { 'a' }\n";
        assert_eq!(texts(fsl, Y34).len(), 1);
        assert!(texts("h.fetch(:k) { 'a' }\n", Y34).is_empty());
        assert!(texts("# frozen_string_literal: false\nh.fetch(:k) { 'a' }\n", Y34).is_empty());
        let by_default =
            "AllCops:\n  TargetRubyVersion: 3.4\n  StringLiteralsFrozenByDefault: true\n";
        assert_eq!(texts("h.fetch(:k) { 'a' }\n", by_default).len(), 1);
        assert!(
            texts(
                "# frozen_string_literal: no\nh.fetch(:k) { 'a' }\n",
                by_default
            )
            .is_empty()
        );
        let body = |b: &str| {
            texts(
                &format!("# frozen_string_literal: true\nh.fetch(:k) {{ {b}"),
                Y34,
            )
        };
        assert_eq!(body("?a }").len(), 1);
        assert_eq!(body("__FILE__ }").len(), 1);
        assert_eq!(body("\"\" }").len(), 1);
        assert_eq!(body("'a\n' }").len(), 1);
        assert!(body("'a\nb' }").is_empty());
        assert_eq!(body("\"a\\\nb\" }").len(), 1);
        assert!(body("'a\\\nb' }").is_empty());
        assert!(body("%q(a\nb) }").is_empty());
        assert!(body("<<~X }\nX\n").is_empty());
        assert!(body("<<X }\nX\n").is_empty());
        assert_eq!(body("<<~X }\n\nX\n").len(), 1);
        assert_eq!(body("<<-X }\n\nX\n").len(), 1);
        assert_eq!(body("<<-X }\n a\nX\n").len(), 1);
        assert!(body("<<'X' }\n a\\\n b\nX\n").is_empty());
        assert_eq!(body("<<~X }\n  a\\\n  b\nX\n").len(), 1);
        assert!(body("<<~X }\n  a\n\n  b\nX\n").is_empty());
        assert!(body("\"#{a}\" }").is_empty());
        assert!(body("'a' 'b' }").is_empty());
    }
}
