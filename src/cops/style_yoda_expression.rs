//! `Style/YodaExpression`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` (no `on_csend`),
//! restricted to `* + & | ^` and further to the configured
//! `SupportedOperators` (`Array(cop_config['SupportedOperators'])`, compared
//! with `method_name.to_s`, so only string entries count). The send needs
//! arguments in Parser's sense (a `&blk` counts); its receiver must be a
//! `numeric` (`int`, `float`, `rational`, `complex`: Prism's integer, float,
//! rational and imaginary nodes, and `__LINE__`, which Parser builds as an
//! `int`) or a `const` (`Foo`, `Foo::Bar`, `::Foo`, and `__ENCODING__`,
//! which Parser builds as `Encoding::UTF_8`), and its first argument must
//! be neither of those nor a hash without braces, a splat, a block pass or
//! a forwarded `...`/`*`/`**`.
//!
//! parser_whitequark (the default below Ruby 3.3) lexes a sign, whitespace
//! and an unsigned numeric literal as one literal: `- 1 + x` is
//! `(send (int -1) :+ ...)` there, an offense, while Prism (and
//! parser_prism) reads `-@(1)`, a `send`, and so no offense. `- 1.abs`
//! stays a `send` in both. See [`super::util::signed_numeric`].
//!
//! A send with an already offended `send` ancestor is skipped; upstream
//! walks the tree parent first, so this is "inside the receiver or the
//! arguments of an offended call". A literal block is not part of its
//! call's `send` in Parser, so its body does not count as inside it.
//!
//! The offense covers the `send` (without a literal block); the message
//! quotes the first argument's source; the correction is
//! `corrector.swap(lhs, rhs)`, with the buffer's text (UTF-8, CRLF as LF).

use super::util::signed_numeric;
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/YodaExpression";
pub const COP: super::Cop = super::Cop {
    native: Some(&YodaExpression),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos (src + default), SupportedOperators variants \
            (['+'], ['*','&','|'], [], '^', nil, ['-','/','+',':*']), Enabled: true at Ruby 2.7 \
            and 3.4, edge files (parser_whitequark `- 1`/`+ 1`/rationals/imaginaries vs Prism, \
            forwarded args, blocks, nested offenses, __ENCODING__/__LINE__) at Ruby 2.7/3.2/3.3/3.4, \
            ISO-8859-1/Shift_JIS LF/CRLF; autocorrect -a/-A on rails/mastodon/discourse, specs -A",
};

/// `RESTRICT_ON_SEND`.
const RESTRICT_ON_SEND: &[&[u8]] = &[b"*", b"+", b"&", b"|", b"^"];

/// The native-cop hook ([`super::NativeCop`]).
pub struct YodaExpression;

impl super::NativeCop for YodaExpression {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `Array(cop_config['SupportedOperators'])`: only strings can equal
        // `method_name.to_s`; anything else matches nothing.
        let operators: Vec<Vec<u8>> = match cop_config.get("SupportedOperators") {
            Some(Value::Array(a)) => a
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.as_bytes().to_vec()),
                    _ => None,
                })
                .collect(),
            Some(Value::Str(s)) => vec![s.as_bytes().to_vec()],
            _ => vec![],
        };
        let operators = operators
            .into_iter()
            .filter(|o| RESTRICT_ON_SEND.contains(&o.as_slice()))
            .collect();
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            operators,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    operators: Vec<Vec<u8>>,
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.operators.is_empty() {
            return vec![];
        }
        let mut v = Checker {
            source: file.source,
            operators: &self.operators,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offended_depth: 0,
            offenses: vec![],
        };
        // The old walk counted the offended sends a node was inside of,
        // leaving a send's literal block out (in Parser it wraps the send):
        // each offended send's subtree, less its `BlockNode`'s.
        let nodes = file.nodes();
        let mut offended: Vec<(super::nodes::Id, std::ops::Range<super::nodes::Id>)> = vec![];
        for (id, call) in nodes.calls() {
            offended.retain(|(end, _)| id < *end);
            v.offended_depth = offended
                .iter()
                .filter(|(_, block)| !block.contains(&id))
                .count();
            if v.on_send(&call) {
                let block = match call.block() {
                    Some(b) if b.as_block_node().is_some() => {
                        let start = b.location().start();
                        // The block is the call's last child.
                        let bid = nodes
                            .subtree(id)
                            .rev()
                            .find(|&d| {
                                nodes.parent(d) == Some(id)
                                    && nodes.kind(d) == super::nodes::Kind::BlockNode
                                    && nodes.node(d).location().start() == start
                            })
                            .expect("the call's block");
                        nodes.subtree(bid)
                    }
                    _ => 0..0,
                };
                offended.push((nodes.subtree(id).end, block));
            }
        }
        for o in &mut v.offenses {
            o.correction_safe = self.safe;
        }
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    operators: &'a [Vec<u8>],
    /// `- 1` is Parser's `(int -1)` (parser_whitequark, below Ruby 3.3).
    whitequark: bool,
    /// How many offended sends the current node is inside of.
    offended_depth: usize,
    offenses: Vec<Offense>,
}

/// `node.type?(:numeric, :const)`. Under parser_whitequark, a sign,
/// whitespace and an unsigned numeric literal (`- 1`, Prism's `-@` call) is
/// one numeric literal.
fn constant_portion(node: &Node<'_>, whitequark: bool) -> bool {
    if whitequark
        && node
            .as_call_node()
            .is_some_and(|c| signed_numeric(&c).is_some())
    {
        return true;
    }
    matches!(
        node,
        Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SourceLineNode { .. }
            | Node::ConstantReadNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::SourceEncodingNode { .. }
    )
}

/// `operand?`: not a brace-less hash, nor a splat, block pass or forwarded
/// argument.
fn operand(node: &Node<'_>) -> bool {
    !matches!(
        node,
        Node::KeywordHashNode { .. }
            | Node::SplatNode { .. }
            | Node::BlockArgumentNode { .. }
            | Node::ForwardingArgumentsNode { .. }
    )
}

impl Checker<'_> {
    fn text(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(begin, end, &mut out);
        out
    }

    /// `on_send`; whether it added an offense.
    fn on_send(&mut self, call: &CallNode<'_>) -> bool {
        if call.is_safe_navigation() {
            return false;
        }
        let name = call.name().as_slice();
        if !self.operators.iter().any(|o| o.as_slice() == name) {
            return false;
        }
        // `node.first_argument`: the first argument, else the block pass.
        let rhs = match call.arguments().and_then(|a| a.arguments().iter().next()) {
            Some(a) => a,
            None => match call.block() {
                Some(b) if b.as_block_argument_node().is_some() => b,
                _ => return false,
            },
        };
        let Some(lhs) = call.receiver() else {
            return false;
        };
        if !(constant_portion(&lhs, self.whitequark)
            && !constant_portion(&rhs, self.whitequark)
            && operand(&rhs))
        {
            return false;
        }
        if self.offended_depth > 0 {
            return false;
        }
        let (lb, le) = (
            lhs.location().start() as usize,
            lhs.location().end() as usize,
        );
        let (rb, re) = (
            rhs.location().start() as usize,
            rhs.location().end() as usize,
        );
        let (lt, rt) = (self.text(lb, le), self.text(rb, re));
        let message = format!(
            "Non-literal operand (`{}`) should be first.",
            String::from_utf8_lossy(&rt)
        );
        // `Corrector#swap(lhs, rhs)`.
        let mut c = Corrector::new(self.source.raw.len());
        let swapped = if le == rb {
            c.insert_before(lb, le, rt).and_then(|_| c.remove(rb, re))
        } else if re == lb {
            c.insert_before(rb, re, lt).and_then(|_| c.remove(lb, le))
        } else {
            c.replace(lb, le, rt).and_then(|_| c.replace(rb, re, lt))
        };
        let (begin, end) = super::util::send_range(call);
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            ..Default::default()
        };
        if swapped.is_ok() {
            offense.correctable = true;
            offense.edits = c
                .as_replacements()
                .into_iter()
                .map(|(begin, end, replacement)| Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                })
                .collect();
            offense.corrector = Some(c);
        }
        self.offenses.push(offense);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::constant_portion;

    #[test]
    fn style_yoda_expression_numeric_receivers() {
        let r = ruby_prism::parse(b"-1r * x");
        let stmts = r.node().as_program_node().unwrap().statements();
        let call = stmts.body().iter().next().unwrap();
        let recv = call.as_call_node().unwrap().receiver().unwrap();
        assert!(constant_portion(&recv, false));
    }

    #[test]
    fn style_yoda_expression_whitequark_signed_literal() {
        // `- 1` is `(int -1)` under parser_whitequark, a `send` otherwise.
        let r = ruby_prism::parse(b"- 1 + x");
        let stmts = r.node().as_program_node().unwrap().statements();
        let call = stmts.body().iter().next().unwrap();
        let recv = call.as_call_node().unwrap().receiver().unwrap();
        assert!(constant_portion(&recv, true));
        assert!(!constant_portion(&recv, false));
    }
}
