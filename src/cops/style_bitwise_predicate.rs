//! `Style/BitwisePredicate`, matched on Prism's AST.
//!
//! Upstream's `on_send` (restricted to `!= == > >= positive? zero?`, no
//! `on_csend`) looks at a `send` whose receiver is a bit operation: a
//! `(send _ :& _)`, bare or as the only child of a parenthesized `begin`.
//! In Prism that is a non-safe-navigation `CallNode` named `&` with
//! exactly one Parser argument (a `&blk` counts) and no literal block (a
//! call with a literal block is a `block` node in Parser), optionally
//! wrapped in a `ParenthesesNode` holding exactly one statement. The outer
//! call must not use `&.` either.
//!
//! The predicates are tried in upstream's order (`anybits?`, `allbits?`,
//! `nobits?`):
//!
//! - `anybits?`: `.positive?` (no arguments), `> 0`, `>= 1`, `!= 0`;
//! - `allbits?`: `(x & f) == f` or `(f & x) == f`, parenthesized only, with
//!   node equality as Parser's `==` (`util::parser_eq`);
//! - `nobits?`: `.zero?`, `== 0`.
//!
//! `(int N)` is an `IntegerNode` of that value, or, under
//! parser_whitequark, a `- 0`/`+ 1` sign call Parser folds into the
//! literal. So `(x & 0) == 0` is an `allbits?` offense, as upstream's.
//!
//! The offense is the Parser `send` (without a literal block); the
//! correction replaces it with the preferred call built from the operands'
//! sources (`Range#source`: UTF-8, CRLF as LF; a binary source's bytes
//! kept, and its message a binary string as upstream's `format`).

use super::util::send_range;
use super::util::{ParserEq, parser_args, signed_numeric};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/BitwisePredicate";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BitwisePredicate),
    notes: "zero diffs: copdiff spec+default+src (27), difftest repos and rubocop specs, -a/-A repos+mini; -c runs at 2.4/2.7/3.3/3.4 x parser_whitequark/parser_prism, Safe/SafeAutoCorrect/AutoCorrect false; edge files (signed literals, &., numblock/itblock, CRLF, iso-8859-1, binary); binary source keeps bytes, message binary as upstream",
};

pub struct BitwisePredicate;

struct Configured {
    safe: bool,
}

impl super::NativeCop for BitwisePredicate {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters of its own. `Offense#correction_safe` is
        // `safe_autocorrect?` (`Safe: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let eq = ParserEq {
            src: &file.source.raw,
            file_path: Some(file.path.as_os_str().as_bytes()),
            fold_signed_numeric: whitequark,
            legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
            it_blocks: crate::cops::util::parser_it_blocks(file.config),
            stale_heredoc_hash: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
        };
        let mut offenses = check(file.source, &file.parse.node(), &eq, whitequark);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

pub fn check(
    source: &SourceFile,
    root: &Node<'_>,
    eq: &ParserEq<'_>,
    whitequark: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        eq,
        whitequark,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    eq: &'a ParserEq<'a>,
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// The `(send _ :& _)` of a bit operation, and whether it was in a `begin`.
fn bit_operation<'pr>(node: &Node<'pr>) -> Option<(CallNode<'pr>, bool)> {
    if let Some(p) = node.as_parentheses_node() {
        let body = p.body()?;
        let inner = match body.as_statements_node() {
            Some(st) => {
                let mut it = st.body().iter();
                let first = it.next()?;
                if it.next().is_some() {
                    return None;
                }
                first
            }
            None => body,
        };
        return and_send(&inner).map(|c| (c, true));
    }
    and_send(node).map(|c| (c, false))
}

/// `(send _ :& _)`.
fn and_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    if c.name().as_slice() != b"&" || c.is_safe_navigation() || c.receiver().is_none() {
        return None;
    }
    if c.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    (parser_args(c.arguments(), c.block()).len() == 1).then_some(c)
}

impl Checker<'_> {
    /// Whether `node` is Parser's `(int value)`.
    fn int(&self, node: &Node<'_>, value: u32) -> bool {
        // Parser reads `__LINE__` as `(int line)`.
        if node.as_source_line_node().is_some() {
            let start = node.location().start() as usize;
            let line = 1 + self.eq.src[..start].iter().filter(|&&b| b == b'\n').count();
            return line == value as usize;
        }
        let lit = if let Some(i) = node.as_integer_node() {
            Some(i)
        } else if self.whitequark {
            node.as_call_node()
                .and_then(|c| signed_numeric(&c))
                .and_then(|n| n.as_integer_node())
        } else {
            None
        };
        lit.is_some_and(|i| {
            let value_ = i.value();
            let (_, digits) = value_.to_u32_digits();
            let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
            match value {
                0 => len == 0,
                v => len == 1 && digits[0] == v && !self.negative(node, &i),
            }
        })
    }

    /// Whether the integer literal (possibly through a folded sign) is
    /// negative.
    fn negative(&self, node: &Node<'_>, i: &ruby_prism::IntegerNode<'_>) -> bool {
        let value = i.value();
        let (neg, _) = value.to_u32_digits();
        let sign_neg = node
            .as_call_node()
            .is_some_and(|c| c.name().as_slice() == b"-@");
        neg != sign_neg
    }

    /// The node's source as upstream's `Range#source` (UTF-8, CRLF as LF);
    /// a binary source's non-ASCII bytes are spelled, to come back as bytes
    /// through `text_bytes`.
    fn src(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.source
            .exact_text(loc.start() as usize, loc.end() as usize)
    }

    fn check_call(&mut self, node: &CallNode<'_>) {
        let name = node.name();
        let name = name.as_slice();
        if !matches!(name, b"!=" | b"==" | b">" | b">=" | b"positive?" | b"zero?")
            || node.is_safe_navigation()
        {
            return;
        }
        let Some(recv) = node.receiver() else {
            return;
        };
        let Some((op, in_begin)) = bit_operation(&recv) else {
            return;
        };
        let args = parser_args(node.arguments(), node.block());
        let one_int = |v: u32| args.len() == 1 && self.int(&args[0], v);
        let lhs = op.receiver().unwrap();
        let rhs = parser_args(op.arguments(), op.block()).remove(0);
        let method = match name {
            b"positive?" if args.is_empty() => Some("anybits?"),
            b">" if one_int(0) => Some("anybits?"),
            b">=" if one_int(1) => Some("anybits?"),
            b"!=" if one_int(0) => Some("anybits?"),
            _ => None,
        }
        .or_else(|| {
            (name == b"==" && in_begin && args.len() == 1 && {
                // Parser node `==`, not `eql?`: `1i == 1.0i`.
                self.eq.equal(&rhs, &args[0]) || self.eq.equal(&lhs, &args[0])
            })
            .then_some("allbits?")
        })
        .or(match name {
            b"zero?" if args.is_empty() => Some("nobits?"),
            b"==" if one_int(0) => Some("nobits?"),
            _ => None,
        });
        let Some(method) = method else {
            return;
        };
        let (l, r) = (self.src(&lhs), self.src(&rhs));
        let preferred = if method == "allbits?" && l == self.src(&args[0]) {
            format!("{r}.allbits?({l})")
        } else {
            format!("{l}.{method}({r})")
        };
        let (begin, end) = send_range(node);
        let message = format!("Replace with `{preferred}` for comparison with bit flags.");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message_state: self.source.formatted_state(&message),
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: self.source.text_bytes(&preferred),
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String, String)> {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let eq = ParserEq {
            src: src.as_bytes(),
            file_path: None,
            fold_signed_numeric: true,
            legacy_static_regexp: false,
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
        };
        let mut offs: Vec<_> = check(&source, &result.node(), &eq, true)
            .into_iter()
            .map(|o| {
                let r = String::from_utf8(o.edits[0].replacement.clone()).unwrap();
                (o.begin, o.end, o.message, r)
            })
            .collect();
        offs.sort();
        offs
    }

    fn repl(src: &str) -> Vec<String> {
        run(src).into_iter().map(|o| o.3).collect()
    }

    #[test]
    fn predicates() {
        assert_eq!(repl("(a & b).positive?"), vec!["a.anybits?(b)"]);
        assert_eq!(repl("(a & b) > 0"), vec!["a.anybits?(b)"]);
        assert_eq!(repl("a & b >= 1"), vec!["a.anybits?(b)"]);
        assert_eq!(repl("(a & b) != 0"), vec!["a.anybits?(b)"]);
        assert_eq!(repl("(a & b) == b"), vec!["a.allbits?(b)"]);
        assert_eq!(repl("(b & a) == b"), vec!["a.allbits?(b)"]);
        assert_eq!(repl("(a & b).zero?"), vec!["a.nobits?(b)"]);
        assert_eq!(repl("a & b == 0"), vec!["a.nobits?(b)"]);
        assert_eq!(repl("(a & 0) == 0"), vec!["a.allbits?(0)"]);
        assert_eq!(repl("(a & b) > - 0"), vec!["a.anybits?(b)"]);
    }

    #[test]
    fn non_matches() {
        assert!(repl("a & b == b").is_empty());
        assert!(repl("(a & b)&.zero?").is_empty());
        assert!(repl("(a&.&(b)).zero?").is_empty());
        assert!(repl("((a & b)).zero?").is_empty());
        assert!(repl("(a & b) >= -1").is_empty());
        assert!(repl("(a & b) > 1").is_empty());
        assert!(repl("(a | b).zero?").is_empty());
        assert!(repl("(a.&(b) { }).zero?").is_empty());
    }

    #[test]
    fn range_excludes_block() {
        let o = run("(a & b).zero? { }");
        assert_eq!((o[0].0, o[0].1), (0, 13));
    }
}
