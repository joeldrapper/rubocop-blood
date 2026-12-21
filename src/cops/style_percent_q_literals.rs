//! `Style/PercentQLiterals`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has only `on_str`, so it sees a `%Q`/`%q`
//! literal only where Parser makes it a `str` with `loc.begin`; the
//! [`percent_literal`] mixin (from `Style/PercentLiteralDelimiters`) works
//! out which Prism `StringNode`s those are. A literal split into lines, an
//! empty one (`%Q()`) or an interpolated one is a `dstr` and never checked;
//! the first part of an implicit concatenation (`%Q(a) "b"`) is a `str` of
//! its own and is.
//!
//! The cop swaps the case of the `q`, parses the result alone and reports
//! only if that gives a `str` with the same value (`node.children ==
//! ast.children`). The same is done here with Prism on both texts: the
//! original's source and the swapped one, as upstream's `node.source`
//! gives them (UTF-8; in a binary source, non-ASCII never matches).
//!
//! The offense is at `loc.begin` (`%Q(`); the correction replaces the whole
//! node with the swapped source.

use super::style_percent_literal_delimiters::percent_literal::{Kind, percent_literal};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;

pub const COP_NAME: &str = "Style/PercentQLiterals";

const LOWER_CASE_Q_MSG: &str = "Do not use `%Q` unless interpolation is needed. Use `%q`.";
const UPPER_CASE_Q_MSG: &str = "Use `%Q` instead of `%q`.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcedStyle {
    LowerCaseQ,
    UpperCaseQ,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PercentQLiterals),
    notes: "verified 2026-12-05: 0 diffs on copdiff (spec corpus + default/* + src/*, 115 offenses), repo difftest (113), spec-suite difftest (38), -a/-A on repos and mini corpus, and 162 adversarial runs (both styles + invalid, every delimiter, escapes, `#{}` in %q, multi-line, heredocs, interpolation, CRLF, Shift_JIS, binary, Ruby 2.7/3.4, Prism; offenses and -a/-A output); an unknown EnforcedStyle goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct PercentQLiterals;

impl super::NativeCop for PercentQLiterals {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles` (or a missing key); the bridge reproduces that.
        let style = cop_config.str("EnforcedStyle").unwrap_or_default();
        let supported = cop_config.get("SupportedStyles").is_some()
            && cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == style);
        let style = match style {
            "lower_case_q" if supported => EnforcedStyle::LowerCaseQ,
            "upper_case_q" if supported => EnforcedStyle::UpperCaseQ,
            _ => return Err(format!("unsupported EnforcedStyle {style:?}")),
        };
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings {
            style,
            ruby27: config.target_ruby_version() >= 2.7,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// The resolved configuration.
#[derive(Debug, Clone, Copy)]
pub struct Settings {
    pub style: EnforcedStyle,
    /// Target Ruby 2.7 or later: Parser lexes `#@1` in an interpolating
    /// literal as text, where older versions reject it.
    pub ruby27: bool,
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), *self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: Settings,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        offenses: vec![],
    };
    for (_, node) in nodes.of(super::nodes::Kind::StringNode) {
        v.on_str(node);
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: Settings,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// The `str` value `parse(text).ast` has, or `None` when the parse is
    /// anything else (or fails).
    fn str_value(&self, text: &[u8]) -> Option<Vec<u8>> {
        if !self.cfg.ruby27 && text[1] == b'Q' && digit_var(&text[3..]) {
            return None;
        }
        let result = ruby_prism::parse(text);
        if result.errors().next().is_some() {
            return None;
        }
        let program = result.node();
        let program = program.as_program_node()?;
        let mut body = program.statements().body().iter();
        let first = body.next()?;
        if body.next().is_some() {
            return None;
        }
        let s = first.as_string_node()?;
        let lit = percent_literal(&first, text)?;
        (lit.kind == Kind::Str).then(|| s.unescaped().to_vec())
    }

    fn on_str(&mut self, node: &Node<'_>) {
        let src = &self.source.raw;
        let Some(lit) = percent_literal(node, src) else {
            return;
        };
        if lit.kind != Kind::Str {
            return;
        }
        let ty = lit.percent_type(src);
        let correct = match ty {
            b"%q" => self.cfg.style == EnforcedStyle::LowerCaseQ,
            b"%Q" => self.cfg.style == EnforcedStyle::UpperCaseQ,
            _ => return,
        };
        if correct {
            return;
        }
        let (begin, end) = (lit.expression.start, lit.expression.end);
        // `parse` forces UTF-8 on `node.source`. A binary source's text
        // keeps its bytes, so non-ASCII there either fails `Buffer#source=`
        // (`ast` is `nil`) or gives a UTF-8 value never `==` to the binary
        // original.
        if self.source.encoding().is_binary() && !src[begin..end].is_ascii() {
            return;
        }
        // `node.source`: UTF-8, CRLF as LF.
        let source = self.source.text(begin, end).into_owned().into_bytes();
        // `src.sub(src[1], src[1].swapcase)`: `src[1]` is the `q`.
        let mut corrected = source.clone();
        corrected[1] ^= 0x20;
        let original = self.str_value(&source);
        if original.is_none() || original != self.str_value(&corrected) {
            return;
        }
        let message = match self.cfg.style {
            EnforcedStyle::LowerCaseQ => LOWER_CASE_Q_MSG,
            EnforcedStyle::UpperCaseQ => UPPER_CASE_Q_MSG,
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: lit.begin.start,
            end: lit.begin.end,
            correctable: true,
            edits: vec![Edit {
                begin: lit.expression.start,
                end: lit.expression.end,
                replacement: corrected,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// Whether an interpolating literal's body has an unescaped `#@` or `#@@`
/// followed by a digit, which Parser's lexer before Ruby 2.7 reports as an
/// error (`extend_interp_digit_var`), so `parse` gives no `str`.
fn digit_var(body: &[u8]) -> bool {
    let mut i = 0;
    while i < body.len() {
        match body[i] {
            b'\\' => i += 1,
            b'#' => {
                let rest = &body[i + 1..];
                let at = rest.iter().take(2).take_while(|b| **b == b'@').count();
                if at > 0 && rest.get(at).is_some_and(u8::is_ascii_digit) {
                    return true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const LOWER: Settings = Settings {
        style: EnforcedStyle::LowerCaseQ,
        ruby27: true,
    };
    const UPPER: Settings = Settings {
        style: EnforcedStyle::UpperCaseQ,
        ruby27: true,
    };

    /// (offense source, message) of each offense, and the corrected source.
    fn run(src: &str, cfg: Settings) -> (Vec<(String, String)>, String) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let root = result.node();
        let nodes = crate::cops::nodes::NodeIndex::build(&root);
        let mut offs = check(&file, &nodes, cfg);
        offs.sort_by_key(|o| o.begin);
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = offs.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        let offs = offs
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        (offs, out)
    }

    #[test]
    fn lower_case_q() {
        let (offs, out) = run(
            "%Q(a)\n%Q(#{x})\n%Q(\\t)\n%Q(a\\(b)\n%q(a)\n%Q(a) \"b\"\n%Q(a\nb)\n%Q()\n",
            LOWER,
        );
        let m = LOWER_CASE_Q_MSG.to_string();
        assert_eq!(
            offs,
            vec![
                ("%Q(".into(), m.clone()),
                ("%Q(".into(), m.clone()),
                ("%Q(".into(), m)
            ]
        );
        assert_eq!(
            out,
            "%q(a)\n%Q(#{x})\n%Q(\\t)\n%q(a\\(b)\n%q(a)\n%q(a) \"b\"\n%Q(a\nb)\n%Q()\n"
        );
    }

    #[test]
    fn upper_case_q() {
        let (offs, out) = run(
            "%q[a]\n%q(#{x})\n%q(#@x)\n%q(\\n)\n%q(a\\\\b)\n%Q(a)\n",
            UPPER,
        );
        assert_eq!(
            offs,
            vec![
                ("%q[".into(), UPPER_CASE_Q_MSG.into()),
                ("%q(".into(), UPPER_CASE_Q_MSG.into())
            ]
        );
        assert_eq!(
            out,
            "%Q[a]\n%q(#{x})\n%q(#@x)\n%q(\\n)\n%Q(a\\\\b)\n%Q(a)\n"
        );
    }

    #[test]
    fn digit_vars_before_ruby_27() {
        let src = "%q(#@1)\n%q(#@@1)\n%q(\\#@1)\n%q(#@ 1)\n%q(##@1)\n";
        let old = Settings {
            ruby27: false,
            ..UPPER
        };
        let starts = |cfg| -> Vec<usize> {
            let (offs, out) = run(src, cfg);
            assert_eq!(offs.len(), out.matches("%Q").count());
            out.lines()
                .enumerate()
                .filter(|(_, l)| l.starts_with("%Q"))
                .map(|(i, _)| i)
                .collect()
        };
        // `\#` is no escape in `%q` but is one in `%Q`: line 2 never matches.
        assert_eq!(starts(UPPER), vec![0, 1, 3, 4]);
        assert_eq!(starts(old), vec![3]);
    }
}
