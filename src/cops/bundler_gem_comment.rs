//! `Bundler/GemComment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `gem_declaration?` send (`(send
//! nil? :gem str ...)`, see [`gem_declaration`]) whose name is not in
//! `AllowedGems`, and reports the `send` (without a literal block) unless
//! the send or one of its Parser descendants is "commented", and, when
//! `OnlyFor` has a truthy entry, only if one of the checked options is
//! present: `version_specifiers` (the second Parser argument is a `str`),
//! `restrictive_version_specifiers` (a `str` argument after the name whose
//! value matches `\A\s*(?:<|~>|\d|=)`), or an option name (a `sym`/`str` key
//! of a trailing hash argument; a `&blk` argument is the last argument in
//! Parser, so it hides the hash). Only strings in `OnlyFor`/`AllowedGems`
//! can match; `OnlyFor` that is not an array makes `configure` return `Err`
//! (upstream raises on `nil.any?` or treats a hash as a hash).
//!
//! A node is commented when the last comment `ast_with_comments` (Parser's
//! `Comment::Associator#associate_by_identity`) gives it, among those on or
//! above the node's first line, is on that line or the one above and its
//! source matches `^\s*#` (an `=begin` block does not, unless a line in it
//! starts with `#`). The association is replayed over Prism (`Walk`): every
//! comment (after the leading shebang/magic/encoding directives) goes to the
//! first event, in Parser's pre-order with children in source order, that
//! takes it: entering a node it ends before (not for `begin` nodes), or
//! leaving a node it ends inside or whose last line it is on. Parser nodes
//! Prism lacks are added (the `send` of a `block`, `lambda`'s `->`, `def`
//! args with their parentheses, `rescue`/`ensure`/`resbody` wrappers, the
//! implicit `begin` of two or more statements); Prism wrappers Parser lacks
//! are skipped. Only lines matter here (a comment runs to the end of its
//! line), so Parser nodes that sit on their parent's lines (`cbase`, `mlhs`,
//! an `op_asgn` lhs, the `array` of a rescue list) are not added, and the
//! per-line `str` children of a multi-line literal are not modelled.
//!
//! Upstream quirks reproduced: a comment above `gem 'x' if c` or `gem 'x' do
//! ... end` belongs to the `if`/`block`, and one above a body with `rescue`
//! to the `rescue` node, so such gems are reported; a comment after
//! `source 'x'` on the line above a gem decorates `'x'`, not the gem.
//! With `restrictive_version_specifiers`, an uncommented gem whose version
//! string is invalid in its encoding (`"\xFF"`) raises `ArgumentError`
//! from the regexp match, even on a line a directive disables.

use super::style_string_literals::line_chunks;
use super::util::{column, literal_block, offense, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BeginNode, CallNode, DefNode, ForwardingSuperNode, IfNode, LambdaNode, Node, ParenthesesNode,
    RescueModifierNode, RescueNode, StatementsNode, SuperNode, UnlessNode, UntilNode, Visit,
    WhileNode,
};

pub const COP_NAME: &str = "Bundler/GemComment";
const MSG: &str = "Missing gem description comment.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&GemComment),
    notes: "0 diffs (offenses and cop errors): spec corpus, 10 corpus variants, \
            difftest --only; fixtures for OnlyFor ([], version_specifiers, \
            restrictive_version_specifiers, option names, mixed, non-string/nil \
            entries, nil/string/hash values), AllowedGems (array, string, \
            non-string), Gemfile/gems.rb/*.gemfile/*.gemspec, comment association \
            (blocks, rescue, if, heredocs, =begin, shebang/magic/encoding \
            comments, directives), _1/it at Ruby 2.6/3.4, CRLF, UTF-8/latin-1/ \
            windows-1252/binary sources (invalid-byte version strings raise \
            ArgumentError like upstream, non-ASCII option symbols). No autocorrect.",
};

/// The `GemDeclaration` mixin: `gem_declaration?`, for the Bundler cops.
pub mod gem_declaration {
    use super::line_chunks;
    use ruby_prism::{CallNode, Node};

    /// `gem_declaration?(node)`: `(send nil? :gem str ...)`, a receiverless
    /// `gem` call whose first Parser argument is a `str` ([`is_parser_str`]).
    pub fn is_gem_declaration(call: &CallNode<'_>) -> bool {
        call.receiver().is_none()
            && call.name().as_slice() == b"gem"
            && parser_arguments(call).first().is_some_and(is_parser_str)
    }

    /// The call's Parser arguments: Prism's arguments, then a `&blk`
    /// (a `block_pass` argument in Parser).
    pub fn parser_arguments<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map_or(vec![], |a| a.arguments().iter().collect());
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        args
    }

    /// Whether a Prism node is a Parser `str`: `__FILE__` (a
    /// `SourceFileNode`, which Parser emits as a `str` of the buffer name), or
    /// a `StringNode` that Parser does not make a `dstr` of. Parser splits a literal whose content
    /// spans several physical lines into a `dstr` (a `\`-newline in an
    /// interpolating literal does not split), makes a heredoc with more
    /// than one body line a `dstr`, and an empty heredoc or `%`-literal a
    /// childless `dstr`. Adjacent literals and interpolation are
    /// `InterpolatedStringNode`s (`dstr`).
    pub fn is_parser_str(node: &Node<'_>) -> bool {
        if node.as_source_file_node().is_some() {
            return true;
        }
        let Some(s) = node.as_string_node() else {
            return false;
        };
        let Some(open) = s.opening_loc() else {
            return true;
        };
        let open = open.as_slice();
        if open.starts_with(b"?") {
            return true;
        }
        let content = s.content_loc().as_slice();
        let interpolating = if let Some(id) = open.strip_prefix(b"<<") {
            let id = id
                .strip_prefix(b"~")
                .or(id.strip_prefix(b"-"))
                .unwrap_or(id);
            !id.starts_with(b"'")
        } else {
            !(open == b"'" || open.starts_with(b"%q"))
        };
        let empty_is_dstr = open.starts_with(b"<<") || open.starts_with(b"%");
        if content.is_empty() {
            return !empty_is_dstr;
        }
        line_chunks(content, 0, content.len(), interpolating).len() == 1
    }

    /// What [`parser_str_value`] needs from the file.
    #[derive(Clone, Copy)]
    pub struct StrCtx<'a> {
        /// `processed_source.file_path`, the value of `__FILE__`.
        pub path: &'a [u8],
        pub source: &'a crate::source::SourceFile,
    }

    /// The value of a Parser `str` ([`is_parser_str`]) as upstream holds it:
    /// for `__FILE__` the buffer name, `ctx.path`; else the `StringNode`'s
    /// unescaped content as UTF-8 ([`utf8_value`]).
    pub fn parser_str_value(node: &Node<'_>, ctx: StrCtx<'_>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return Some(ctx.path.to_vec());
        }
        Some(utf8_value(ctx.source, &node.as_string_node()?))
    }

    /// A string literal's value as Parser has it. Parser's buffer re-encodes
    /// a non-UTF-8 source to UTF-8 before lexing, so literal characters are
    /// UTF-8 there, while Prism's `unescaped` keeps them in the source
    /// encoding; a `\u` escape (Prism's forced-UTF-8 flag) is UTF-8 in both.
    ///
    /// Parser transcodes the source before it unescapes, so in a non-UTF-8
    /// source the bytes an escape spells (`"\xC3\xA9"`) are kept as they are
    /// rather than transcoded with the literal characters: an interpolating
    /// literal with a backslash is unescaped again from its transcoded text
    /// ([`reunescape`]).
    pub fn utf8_value(
        source: &crate::source::SourceFile,
        s: &ruby_prism::StringNode<'_>,
    ) -> Vec<u8> {
        let open = s.opening_loc().map_or(&b""[..], |l| l.as_slice());
        let close = s.closing_loc().map_or(&b""[..], |l| l.as_slice());
        let content = s.content_loc().as_slice();
        if interpolating_open(open) {
            let sep: &[u8] = if open.starts_with(b"<<") { b"\n" } else { b"" };
            if let Some(v) = reunescape(source, content, &[open, sep, content, close]) {
                return v;
            }
        }
        utf8_bytes(source, s.unescaped(), s.is_forced_utf8_encoding())
    }

    /// [`utf8_value`] for a symbol (`:"a"`, a `"a":` label, `:a`, `%s(a)`).
    pub fn utf8_symbol_value(
        source: &crate::source::SourceFile,
        s: &ruby_prism::SymbolNode<'_>,
    ) -> Vec<u8> {
        let open = s.opening_loc().map_or(&b""[..], |l| l.as_slice());
        let content = s.content_loc().as_slice();
        if (open == b":\"" || open == b"\"")
            && let Some(v) = reunescape(source, content, &[b":\"", content, b"\""])
        {
            return v;
        }
        utf8_bytes(source, s.unescaped(), s.is_forced_utf8_encoding())
    }

    /// Whether a string literal's opening makes it interpolating (so that it
    /// unescapes `\x..`, octal, `\M-` and the like).
    fn interpolating_open(open: &[u8]) -> bool {
        if let Some(id) = open.strip_prefix(b"<<") {
            let id = id
                .strip_prefix(b"~")
                .or(id.strip_prefix(b"-"))
                .unwrap_or(id);
            return !id.starts_with(b"'");
        }
        !(open == b"'" || open.starts_with(b"%q"))
    }

    /// In a source that is neither UTF-8 nor binary, the value Parser gives
    /// a literal whose `content` holds a backslash: the literal's source
    /// pieces `lit`, transcoded to UTF-8, unescaped by Prism. `None` when
    /// no re-unescaping is needed or the rebuilt literal does not parse to a
    /// single string or symbol.
    fn reunescape(
        source: &crate::source::SourceFile,
        content: &[u8],
        lit: &[&[u8]],
    ) -> Option<Vec<u8>> {
        let enc = source.encoding();
        if enc.is_binary()
            || enc.name.eq_ignore_ascii_case("UTF-8")
            || !source.decode_bytes(content).contains('\\')
        {
            return None;
        }
        let text: String = lit.iter().map(|p| source.decode_bytes(p)).collect();
        let parsed = ruby_prism::parse(text.as_bytes());
        if parsed.errors().next().is_some() {
            return None;
        }
        let program = parsed.node();
        let body = program.as_program_node()?.statements().body();
        if body.len() != 1 {
            return None;
        }
        let node = body.iter().next()?;
        if let Some(s) = node.as_string_node() {
            Some(s.unescaped().to_vec())
        } else {
            node.as_symbol_node().map(|s| s.unescaped().to_vec())
        }
    }

    /// [`utf8_value`] for any literal's unescaped bytes; `forced_utf8` is
    /// Prism's forced-UTF-8 flag on the node.
    pub fn utf8_bytes(source: &crate::source::SourceFile, v: &[u8], forced_utf8: bool) -> Vec<u8> {
        let enc = source.encoding();
        if v.is_ascii() || forced_utf8 || enc.is_binary() || enc.name.eq_ignore_ascii_case("UTF-8")
        {
            return v.to_vec();
        }
        source.decode_bytes(v).into_owned().into_bytes()
    }

    /// Whether a Parser `str`'s value (`value`, as [`parser_str_value`] gives
    /// it) is a string broken in its encoding, which a regexp match raises on.
    /// An `ASCII-8BIT` (binary source) string never is; in a UTF-8 source it is
    /// when `value` is invalid UTF-8. Parser transcodes any other source to
    /// UTF-8 before lexing, so its literal characters are valid, but the bytes
    /// of escapes (`"\xFF"`) stay as they are: the value is rebuilt by
    /// unescaping the transcoded content as a double-quoted literal.
    pub fn broken(node: &Node<'_>, value: &[u8], path: StrCtx<'_>) -> bool {
        let enc = path.source.encoding();
        if enc.is_binary() {
            return false;
        }
        if enc.name.eq_ignore_ascii_case("UTF-8") {
            return std::str::from_utf8(value).is_err();
        }
        let Some(s) = node.as_string_node() else {
            return false;
        };
        let content = s.content_loc().as_slice();
        let open = s.opening_loc().map_or(&b""[..], |l| l.as_slice());
        let plain = open == b"'"
            || open.starts_with(b"%q")
            || open.strip_prefix(b"<<").is_some_and(|id| {
                id.strip_prefix(b"~")
                    .or(id.strip_prefix(b"-"))
                    .unwrap_or(id)
                    .starts_with(b"'")
            });
        if plain || !content.contains(&b'\\') {
            return false;
        }
        let decoded = path.source.decode_bytes(content);
        let mut lit = b"\"".to_vec();
        let mut bytes = decoded.as_bytes().iter();
        while let Some(&b) = bytes.next() {
            match b {
                b'\\' => {
                    lit.push(b);
                    if let Some(&n) = bytes.next() {
                        lit.push(n);
                    }
                }
                b'"' => lit.extend_from_slice(b"\\\""),
                _ => lit.push(b),
            }
        }
        lit.push(b'"');
        let parsed = ruby_prism::parse(&lit);
        let stmts = parsed.node().as_program_node().map(|p| p.statements());
        stmts
            .and_then(|st| st.body().iter().next())
            .and_then(|n| n.as_string_node().map(|s| s.unescaped().to_vec()))
            .is_some_and(|v| std::str::from_utf8(&v).is_err())
    }
}

use gem_declaration::{
    StrCtx, broken, is_gem_declaration, is_parser_str, parser_arguments, parser_str_value,
    utf8_symbol_value,
};

pub struct GemComment;

pub struct Cfg {
    allowed: Vec<Vec<u8>>,
    /// `cop_config['OnlyFor'].any?`.
    only_for_any: bool,
    /// The strings in `OnlyFor`.
    only_for: Vec<Vec<u8>>,
}

impl super::NativeCop for GemComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let strings = |v: &[Value]| -> Vec<Vec<u8>> {
            v.iter()
                .filter_map(|e| match e {
                    Value::Str(s) => Some(s.as_bytes().to_vec()),
                    _ => None,
                })
                .collect()
        };
        let allowed = strings(
            &cop_config
                .get("AllowedGems")
                .map_or(vec![], Value::to_array),
        );
        let Some(Value::Array(only)) = cop_config.get("OnlyFor") else {
            return Err("OnlyFor is not an array".into());
        };
        Ok(Box::new(Cfg {
            allowed,
            only_for_any: only.iter().any(Value::truthy),
            only_for: strings(only),
        }))
    }
}

impl Cfg {
    fn only(&self, name: &[u8]) -> bool {
        self.only_for.iter().any(|o| o == name)
    }

    /// Everything upstream's `on_send` checks but the comments; `Err` when
    /// upstream raises (`RESTRICTIVE_VERSION_PATTERN.match?` on a string
    /// that is not valid in its encoding: `ArgumentError`).
    fn wants(&self, call: &CallNode<'_>, path: StrCtx<'_>) -> Result<bool, ()> {
        let args = parser_arguments(call);
        let name = parser_str_value(&args[0], path).expect("str");
        if self.allowed.contains(&name) {
            return Ok(false);
        }
        Ok(!self.only_for_any || self.checked_options_present(&args, path)?)
    }

    fn checked_options_present(&self, args: &[Node<'_>], path: StrCtx<'_>) -> Result<bool, ()> {
        let version_specified = args.get(1).is_some_and(is_parser_str);
        if self.only(b"version_specifiers") && version_specified {
            return Ok(true);
        }
        if self.only(b"restrictive_version_specifiers") && version_specified {
            for a in &args[1..] {
                if !is_parser_str(a) {
                    continue;
                }
                let Some(v) = parser_str_value(a, path) else {
                    continue;
                };
                if broken(a, &v, path) {
                    return Err(());
                }
                if restrictive(&v) {
                    return Ok(true);
                }
            }
        }
        Ok(gem_options(args, path).iter().any(|o| self.only(o)))
    }
}

/// `RESTRICTIVE_VERSION_PATTERN`: `/\A\s*(?:<|~>|\d|=)/`.
fn restrictive(value: &[u8]) -> bool {
    let i = value
        .iter()
        .take_while(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'))
        .count();
    let rest = &value[i..];
    rest.starts_with(b"~>")
        || rest
            .first()
            .is_some_and(|&b| b == b'<' || b == b'=' || b.is_ascii_digit())
}

/// `gem_options`: the `sym`/`str` keys of a trailing hash argument.
fn gem_options<'pr>(args: &[Node<'pr>], path: StrCtx<'_>) -> Vec<Vec<u8>> {
    let Some(last) = args.last() else {
        return vec![];
    };
    let elements = if let Some(h) = last.as_keyword_hash_node() {
        h.elements()
    } else if let Some(h) = last.as_hash_node() {
        h.elements()
    } else {
        return vec![];
    };
    elements
        .iter()
        .filter_map(|e| {
            let key = e.as_assoc_node()?.key();
            if let Some(s) = key.as_symbol_node() {
                Some(utf8_symbol_value(path.source, &s))
            } else if is_parser_str(&key) {
                parser_str_value(&key, path)
            } else {
                None
            }
        })
        .collect()
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Only a gem declaration is reported (or raises): without one, skip
        // the comment association walk.
        if !file.nodes().calls().any(|(_, c)| is_gem_declaration(&c)) {
            return vec![];
        }
        let src: &[u8] = &file.source.raw;
        let mut line_starts = vec![0];
        line_starts.extend(
            src.iter()
                .enumerate()
                .filter(|&(_, &b)| b == b'\n')
                .map(|(i, _)| i + 1),
        );
        let mut w = Walk {
            comments: comments(src, file.parse, &line_starts),
            line_starts,
            next: 0,
            nodes: vec![],
            stack: vec![],
            cfg: self,
            path: StrCtx {
                path: file.path.as_os_str().as_encoded_bytes(),
                source: file.source,
            },
            gems: vec![],
        };
        w.visit(&file.parse.node());
        let mut offenses = vec![];
        for &(idx, begin, end, raised) in &w.gems {
            if (idx..w.nodes[idx].subtree_end).any(|i| w.commented(i)) {
                continue;
            }
            if raised {
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(file.source.line_index().line_of(begin) as u64 + 1),
                    column: Some(column(file.source, begin) as u64),
                    class: "ArgumentError".into(),
                    message: "invalid byte sequence in UTF-8".into(),
                });
                continue;
            }
            offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
        offenses
    }
}

// ---------------------------------------------------------------------------
// `processed_source.ast_with_comments`.

struct Comment {
    end: usize,
    line: usize,
    /// `comment_line?(comment.source)`: `/^\s*#/`.
    comment_line: bool,
}

/// The comments the associator walks: all but a leading shebang, magic
/// comment and encoding comment (`advance_through_directives`).
fn comments(
    src: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
    line_starts: &[usize],
) -> Vec<Comment> {
    let all: Vec<(usize, usize)> = parse
        .comments()
        .map(|c| {
            let l = c.location();
            (l.start() as usize, l.end() as usize)
        })
        .collect();
    let mut skip = 0;
    let text = |i: usize| all.get(i).map(|&(s, e)| &src[s..e]);
    if text(skip).is_some_and(|t| t.starts_with(b"#!")) {
        skip += 1;
    }
    if text(skip).is_some_and(magic_comment) {
        skip += 1;
    }
    if text(skip).is_some_and(encoding_comment) {
        skip += 1;
    }
    all[skip..]
        .iter()
        .map(|&(s, e)| Comment {
            end: e,
            line: line_starts.partition_point(|&l| l <= s),
            comment_line: comment_line(&src[s..e]),
        })
        .collect()
}

/// `/^\s*#/` (Ruby's `\s`: space, `\t`, `\n`, `\v`, `\f`, `\r`).
fn comment_line(text: &[u8]) -> bool {
    let ws = |b: &u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r');
    (0..text.len())
        .filter(|&i| i == 0 || text[i - 1] == b'\n')
        .any(|i| text[i..].iter().find(|b| !ws(b)) == Some(&b'#'))
}

/// Parser's `MAGIC_COMMENT_RE`.
fn magic_comment(text: &[u8]) -> bool {
    let Some(rest) = text.strip_prefix(b"#") else {
        return false;
    };
    let ws = |s: &[u8]| -> usize { s.iter().take_while(|b| b.is_ascii_whitespace()).count() };
    let rest = &rest[ws(rest)..];
    let (emacs, rest) = match rest.strip_prefix(b"-*-") {
        Some(r) => (true, r),
        None => (false, rest),
    };
    let rest = &rest[ws(rest)..];
    let keyword = [
        &b"frozen_string_literal:"[..],
        b"warn_indent:",
        b"warn_past_scope:",
    ]
    .iter()
    .any(|k| rest.starts_with(k));
    keyword && (!emacs || text.ends_with(b"-*-"))
}

/// Parser's `Buffer::ENCODING_RE` (an encoding name of at least one
/// character after `coding[:=]`).
fn encoding_comment(text: &[u8]) -> bool {
    let mut i = 0;
    while let Some(off) = text[i..].windows(6).position(|w| w == b"coding") {
        let at = i + off;
        let pre = if at >= 2 && &text[at - 2..at] == b"en" {
            at.checked_sub(3).map(|p| text[p])
        } else {
            None
        };
        let pre_direct = at.checked_sub(1).map(|p| text[p]);
        let sep = |b: Option<u8>| b.is_some_and(|b| b == b'#' || b.is_ascii_whitespace());
        if sep(pre) || sep(pre_direct) {
            let mut j = at + 6;
            while j < text.len() && text[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < text.len() && (text[j] == b':' || text[j] == b'=') {
                j += 1;
                while j < text.len() && text[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < text.len()
                    && (text[j].is_ascii_alphanumeric() || text[j] == b'_' || text[j] == b'-')
                {
                    return true;
                }
            }
        }
        i = at + 1;
    }
    false
}

/// A Parser node of the association walk.
struct PNode {
    end: usize,
    first_line: usize,
    /// The comments associated with it, in order.
    comments: Vec<usize>,
    /// One past its last descendant in `Walk::nodes` (pre-order).
    subtree_end: usize,
}

struct Walk<'c> {
    comments: Vec<Comment>,
    line_starts: Vec<usize>,
    next: usize,
    nodes: Vec<PNode>,
    /// Per visited Prism node: its Parser node, if it is one.
    stack: Vec<Option<usize>>,
    cfg: &'c Cfg,
    /// The file, for string values (`__FILE__`, encoding).
    path: StrCtx<'c>,
    /// Gem declarations to report unless commented: (node, begin, end).
    /// `(node, begin, end, raised)` of the gems upstream reports unless
    /// commented (`raised`: upstream raises instead).
    gems: Vec<(usize, usize, usize, bool)>,
}

impl Walk<'_> {
    fn line(&self, pos: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= pos)
    }

    /// Enters a Parser node: `process_leading_comments` (not for `begin`).
    fn pre(&mut self, begin: usize, end: usize, is_begin: bool) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(PNode {
            end,
            first_line: self.line(begin),
            comments: vec![],
            subtree_end: idx + 1,
        });
        if !is_begin {
            while self.comments.get(self.next).is_some_and(|c| c.end <= begin) {
                self.take(idx);
            }
        }
        idx
    }

    /// Leaves it: `process_trailing_comments`, sparse then decorating.
    fn post(&mut self, idx: usize) {
        let end = self.nodes[idx].end;
        while self.comments.get(self.next).is_some_and(|c| c.end <= end) {
            self.take(idx);
        }
        let last_line = self.line(end);
        while self
            .comments
            .get(self.next)
            .is_some_and(|c| c.line == last_line)
        {
            self.take(idx);
        }
        self.nodes[idx].subtree_end = self.nodes.len();
    }

    fn take(&mut self, idx: usize) {
        self.nodes[idx].comments.push(self.next);
        self.next += 1;
    }

    fn around(
        &mut self,
        begin: usize,
        end: usize,
        is_begin: bool,
        f: impl FnOnce(&mut Self),
    ) -> usize {
        let idx = self.pre(begin, end, is_begin);
        f(self);
        self.post(idx);
        idx
    }

    /// `commented?(node)`: the last comment associated with the node on or
    /// above its first line is on that line or the one above, and is a
    /// comment line.
    fn commented(&self, idx: usize) -> bool {
        let n = &self.nodes[idx];
        n.comments
            .iter()
            .map(|&c| &self.comments[c])
            .rfind(|c| c.line <= n.first_line)
            .is_some_and(|c| n.first_line - c.line <= 1 && c.comment_line)
    }

    /// The Parser node a Prism node is, as (begin, end, is `begin` type), or
    /// `None` for a Prism-only wrapper (or one the walk adds itself).
    fn parser_node(node: &Node<'_>) -> Option<(usize, usize, bool)> {
        let skip = node.as_program_node().is_some()
            || node.as_statements_node().is_some()
            || node.as_arguments_node().is_some()
            || node.as_block_node().is_some()
            || node.as_else_node().is_some()
            || node.as_ensure_node().is_some()
            || node.as_rescue_node().is_some()
            || node.as_implicit_rest_node().is_some()
            || node.as_implicit_node().is_some()
            || node.as_numbered_parameters_node().is_some()
            || node.as_it_parameters_node().is_some()
            || node.as_parameters_node().is_some()
            || node.as_embedded_variable_node().is_some()
            || node
                .as_begin_node()
                .is_some_and(|b| b.begin_keyword_loc().is_none());
        if skip {
            return None;
        }
        let is_begin =
            node.as_parentheses_node().is_some() || node.as_embedded_statements_node().is_some();
        let l = node.location();
        Some((l.start() as usize, l.end() as usize, is_begin))
    }

    /// A body: its statements directly (`transparent`: in parentheses,
    /// interpolation or a plain `begin ... end`), else one statement as is
    /// and two or more in an implicit `begin`.
    fn stmts(&mut self, node: &StatementsNode<'_>, transparent: bool) {
        if !transparent && node.body().iter().nth(1).is_some() {
            let l = node.location();
            self.around(l.start() as usize, l.end() as usize, true, |w| {
                for s in &node.body() {
                    w.visit(&s);
                }
            });
        } else {
            for s in &node.body() {
                self.visit(&s);
            }
        }
    }

    fn visit_sorted(&mut self, mut children: Vec<Node<'_>>) {
        children.sort_by_key(|n| n.location().start());
        for c in &children {
            self.visit(c);
        }
    }

    fn opt(&mut self, n: Option<Node<'_>>) {
        if let Some(n) = n {
            self.visit(&n);
        }
    }

    /// The `resbody` nodes of a rescue chain.
    fn resbodies(&mut self, mut node: Option<RescueNode<'_>>) {
        while let Some(r) = node {
            let kw = r.keyword_loc();
            self.around(kw.start() as usize, resbody_end(&r), false, |w| {
                for e in &r.exceptions() {
                    w.visit(&e);
                }
                w.opt(r.reference());
                if let Some(s) = r.statements() {
                    w.stmts(&s, false);
                }
            });
            node = r.subsequent();
        }
    }

    /// A body with `rescue`/`else`: Parser's `rescue` node around the
    /// statements, `resbody`s and `else` body; or just the statements.
    fn rescued_body(&mut self, node: &BeginNode<'_>, transparent: bool) {
        let body = node.statements();
        let Some(rescue) = node.rescue_clause() else {
            if let Some(s) = body {
                self.stmts(&s, transparent);
            }
            return;
        };
        let (begin, end) = rescue_range(node, &rescue);
        self.around(begin, end, false, |w| {
            if let Some(s) = &body {
                w.stmts(s, false);
            }
            w.resbodies(Some(rescue));
            if let Some(s) = node.else_clause().and_then(|e| e.statements()) {
                w.stmts(&s, false);
            }
        });
    }
}

/// The end of a `resbody`: its body, else its variable, exception list or
/// keyword.
fn resbody_end(r: &RescueNode<'_>) -> usize {
    let mut end = r.keyword_loc().end();
    if let Some(e) = r.exceptions().iter().last() {
        end = end.max(e.location().end());
    }
    if let Some(v) = r.reference() {
        end = end.max(v.location().end());
    }
    if let Some(s) = r.statements() {
        end = end.max(s.location().end());
    }
    end as usize
}

/// Parser's `rescue` node range: from the body (or the first `rescue`) to
/// the `else` body (or `else`) or the last `resbody`.
fn rescue_range(node: &BeginNode<'_>, rescue: &RescueNode<'_>) -> (usize, usize) {
    let begin = node
        .statements()
        .map_or(rescue.keyword_loc().start(), |s| s.location().start()) as usize;
    let end = match node.else_clause() {
        Some(e) => e
            .statements()
            .map_or(e.else_keyword_loc().end() as usize, |s| {
                s.location().end() as usize
            }),
        None => {
            let mut end = resbody_end(rescue);
            let mut next = rescue.subsequent();
            while let Some(r) = next {
                end = resbody_end(&r);
                next = r.subsequent();
            }
            end
        }
    };
    (begin, end)
}

impl<'pr> Visit<'pr> for Walk<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let p = Self::parser_node(&node).map(|(b, e, is_begin)| self.pre(b, e, is_begin));
        self.stack.push(p);
    }

    fn visit_branch_node_leave(&mut self) {
        if let Some(Some(idx)) = self.stack.pop() {
            self.post(idx);
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.visit_branch_node_enter(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.visit_branch_node_leave();
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        self.stmts(node, false);
    }

    fn visit_parentheses_node(&mut self, node: &ParenthesesNode<'pr>) {
        if let Some(body) = node.body() {
            match body.as_statements_node() {
                Some(s) => self.stmts(&s, true),
                None => self.visit(&body),
            }
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'pr>) {
        if let Some(s) = node.statements() {
            self.stmts(&s, true);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let kw = node.begin_keyword_loc().is_some();
        let transparent = kw && node.rescue_clause().is_none() && node.ensure_clause().is_none();
        let Some(ensure) = node.ensure_clause() else {
            self.rescued_body(node, transparent);
            return;
        };
        let begin = match (node.rescue_clause(), node.statements()) {
            (Some(r), _) => rescue_range(node, &r).0,
            (None, Some(s)) => s.location().start() as usize,
            (None, None) => ensure.ensure_keyword_loc().start() as usize,
        };
        let end = ensure
            .statements()
            .map_or(ensure.ensure_keyword_loc().end(), |s| s.location().end())
            as usize;
        self.around(begin, end, false, |w| {
            w.rescued_body(node, false);
            if let Some(s) = ensure.statements() {
                w.stmts(&s, false);
            }
        });
    }

    fn visit_rescue_modifier_node(&mut self, node: &RescueModifierNode<'pr>) {
        self.visit(&node.expression());
        let rescue = node.rescue_expression();
        let begin = node.keyword_loc().start() as usize;
        self.around(begin, rescue.location().end() as usize, false, |w| {
            w.visit(&rescue);
        });
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // The Parser `send`: added here for a call with a literal block (the
        // call's own node is the `block`), else the call's own node.
        let send = if let Some(block) = literal_block(node) {
            let (s, e) = send_range(node);
            let idx = self.around(s, e, false, |w| {
                w.opt(node.receiver());
                if let Some(a) = node.arguments() {
                    w.visit_arguments_node(&a);
                }
            });
            self.visit(&block.as_node());
            Some(idx)
        } else {
            ruby_prism::visit_call_node(self, node);
            self.stack.last().copied().flatten()
        };
        if let Some(send) = send
            && is_gem_declaration(node)
        {
            let raised = match self.cfg.wants(node, self.path) {
                Ok(false) => return,
                Ok(true) => false,
                Err(()) => true,
            };
            let (begin, end) = send_range(node);
            self.gems.push((send, begin, end, raised));
        }
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        match node.block().filter(|b| b.as_block_node().is_some()) {
            Some(block) => {
                let mut end = node.keyword_loc().end();
                if let Some(a) = node.arguments() {
                    end = end.max(a.location().end());
                }
                if let Some(r) = node.rparen_loc() {
                    end = end.max(r.end());
                }
                let begin = node.keyword_loc().start() as usize;
                self.around(begin, end as usize, false, |w| {
                    if let Some(a) = node.arguments() {
                        w.visit_arguments_node(&a);
                    }
                });
                self.visit(&block);
            }
            None => ruby_prism::visit_super_node(self, node),
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(block) = node.block() {
            let kw = node.keyword_loc();
            self.around(kw.start() as usize, kw.end() as usize, false, |_| {});
            self.visit(&block.as_node());
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let op = node.operator_loc();
        self.around(op.start() as usize, op.end() as usize, false, |_| {});
        self.opt(node.parameters());
        self.opt(node.body());
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.opt(node.receiver());
        let args = match (node.lparen_loc(), node.rparen_loc(), node.parameters()) {
            (Some(l), Some(r), _) => Some((l.start() as usize, r.end() as usize)),
            (_, _, Some(p)) => Some((p.location().start() as usize, p.location().end() as usize)),
            _ => None,
        };
        if let Some((b, e)) = args {
            self.around(b, e, false, |w| {
                if let Some(p) = node.parameters() {
                    w.visit_parameters_node(&p);
                }
            });
        }
        self.opt(node.body());
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        c.extend(node.subsequent());
        self.visit_sorted(c);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        c.extend(node.else_clause().map(|s| s.as_node()));
        self.visit_sorted(c);
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        self.visit_sorted(c);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        let mut c = vec![node.predicate()];
        c.extend(node.statements().map(|s| s.as_node()));
        self.visit_sorted(c);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comment_line_regex() {
        assert!(comment_line(b"# foo"));
        assert!(!comment_line(b"=begin\nfoo\n=end\n"));
        assert!(comment_line(b"=begin\n  # foo\n=end\n"));
    }

    #[test]
    fn restrictive_pattern() {
        assert!(restrictive(b"~> 1.0"));
        assert!(restrictive(b" < 2"));
        assert!(restrictive(b"1.0"));
        assert!(restrictive(b"= 1.0"));
        assert!(!restrictive(b">= 1.0"));
        assert!(!restrictive(b"!= 1.0"));
        assert!(!restrictive(b""));
    }
}
