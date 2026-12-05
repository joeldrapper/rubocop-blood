//! `Style/CaseEquality`, matched on Prism's AST.
//!
//! Upstream matches `(send $#offending_receiver? :=== $_)`: a `===` call
//! (not `&.`) with exactly one Parser argument (a `&blk` counts), whose
//! receiver is not a constant under `AllowOnConstant` nor `self.class` under
//! `AllowOnSelfClass`. Regexp receivers and constants without a lowercase
//! letter in their short name (`FOO`, `Foo::BAR`, `__ENCODING__`, which
//! Parser builds as `Encoding::UTF_8`) are skipped; the short name is read
//! from Parser's UTF-8 buffer, so `FOé` in an ISO-8859-1 file has one. Under
//! parser_whitequark a constant whose short name starts with a non-ASCII
//! letter (`Ñandú`, `Foo::ÑA`) is a `send` (Prism and parser_prism: a
//! `const`), so it is flagged even under `AllowOnConstant`, without a
//! correction. The offense is on the selector; the correction replaces the
//! Parser `send` (without a literal block) for a parenthesized range
//! (`include?`/`cover?`), a constant or `self.class` (`is_a?`),
//! parenthesizing the argument when `requires_parentheses?` says so.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/CaseEquality";

const MSG: &str = "Avoid the use of the case equality operator `===`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CaseEquality),
    notes: "zero diffs: spec corpus and 5 repos (src + default config) under default, \
            AllowOnConstant, AllowOnSelfClass, both, truthy non-boolean values and \
            TargetRubyVersion 2.6; edge cases (comments, heredocs, CRLF, directives, nested \
            ===, ISO-8859-1, non-ASCII constants under parser_whitequark and parser_prism) \
            offenses and -a/-A output, incl. ClobberingError reports",
};

pub struct CaseEquality;

#[derive(Clone, Copy)]
struct Configured {
    allow_on_constant: bool,
    allow_on_self_class: bool,
    /// `target_ruby_version >= 2.7` (`cover_semantics?`).
    ruby27: bool,
    /// parser_whitequark lexes a constant whose name starts with a
    /// non-ASCII letter (`Ñandú`, `Foo::ÑA`) as a method call.
    whitequark: bool,
}

impl super::NativeCop for CaseEquality {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch(key, false)` is used for its truthiness.
        let flag = |key: &str| cop_config.get(key).is_some_and(|v| v.truthy());
        Ok(Box::new(Configured {
            allow_on_constant: flag("AllowOnConstant"),
            allow_on_self_class: flag("AllowOnSelfClass"),
            ruby27: config.target_ruby_version() >= 2.7,
            whitequark: config.parser_engine() != "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), *self)
    }
}

fn check(source: &SourceFile, root: &Node<'_>, cfg: Configured) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: Configured,
    offenses: Vec<Offense>,
}

/// The short name of a Prism constant read or path, as a location.
fn const_name_loc<'pr>(node: &Node<'pr>) -> Option<ruby_prism::Location<'pr>> {
    if let Some(c) = node.as_constant_read_node() {
        Some(c.location())
    } else {
        node.as_constant_path_node().map(|p| p.name_loc())
    }
}

/// A Parser `send` node: a call without a literal block, not `&.`.
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || super::util::literal_block(&call).is_some() {
        return None;
    }
    Some(call)
}

/// `(send (self) :class)`.
fn self_class(node: &Node<'_>) -> bool {
    as_send(node).is_some_and(|c| {
        c.name().as_slice() == b"class"
            && c.receiver().is_some_and(|r| r.as_self_node().is_some())
            && !super::util::has_parser_args(&c)
    })
}

/// The single Parser argument of a call, if it has exactly one.
fn single_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    if args.len() == 1 { args.pop() } else { None }
}

/// Parser's numeric literal types (`int`, `float`, `rational`, `complex`;
/// `__LINE__` is an `int`).
fn is_numeric(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some()
        || node.as_float_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
        || node.as_source_line_node().is_some()
}

/// `Node#assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn op_asgn
/// or_asgn and_asgn`.
fn is_assignment(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// `requires_parentheses?`.
fn requires_parentheses(node: &Node<'_>) -> bool {
    if matches!(
        node,
        Node::AndNode { .. } | Node::OrNode { .. } | Node::IfNode { .. } | Node::UnlessNode { .. }
    ) || node.as_range_node().is_some()
        || is_assignment(node)
    {
        return true;
    }
    let Some(call) = node.as_call_node() else {
        return false;
    };
    // `MethodDispatchNode#assignment?` (`setter_method?`: an operator loc,
    // `&.` included).
    if call.is_attribute_write() {
        return true;
    }
    // `unary_operation?` implies `operator_method?`.
    as_send(node).is_some_and(|c| super::util::operator_method(c.name().as_slice()))
}

impl Checker<'_> {
    /// A Parser `const` node. `__ENCODING__` is `Encoding::UTF_8`; under
    /// parser_whitequark a short name starting with a non-ASCII byte is a
    /// `send` (or `lvar`) instead.
    fn is_const(&self, node: &Node<'_>) -> bool {
        if node.as_source_encoding_node().is_some() {
            return true;
        }
        let Some(loc) = const_name_loc(node) else {
            return false;
        };
        !(self.cfg.whitequark && loc.as_slice().first().is_some_and(|b| !b.is_ascii()))
    }

    /// `ConstantNode#module_name?`: the short name (in Parser's UTF-8
    /// buffer) has a `[[:lower:]]`. `__ENCODING__` (`UTF_8`) has none.
    fn module_name(&self, node: &Node<'_>) -> bool {
        let Some(loc) = const_name_loc(node) else {
            return false;
        };
        let mut name = vec![];
        self.source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut name);
        String::from_utf8_lossy(&name)
            .chars()
            .any(crate::unicode::is_lower)
    }

    fn source_of(&self, node: &Node<'_>) -> Vec<u8> {
        let loc = node.location();
        let mut out = vec![];
        self.source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut out);
        out
    }

    fn offending_receiver(&self, node: &Node<'_>) -> bool {
        !(self.is_const(node) && self.cfg.allow_on_constant
            || self_class(node) && self.cfg.allow_on_self_class)
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"===" || node.is_safe_navigation() {
            return;
        }
        let Some(lhs) = node.receiver() else {
            return;
        };
        let Some(rhs) = single_argument(node) else {
            return;
        };
        if !self.offending_receiver(&lhs) {
            return;
        }
        let regexp = lhs.as_regular_expression_node().is_some()
            || lhs.as_interpolated_regular_expression_node().is_some();
        if regexp || self.is_const(&lhs) && !self.module_name(&lhs) {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let edits = self.replacement(&lhs, &rhs).map(|replacement| {
            let (begin, end) = super::util::send_range(node);
            vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]
        });
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            selector.start() as usize,
            selector.end() as usize,
            edits,
        );
        // A `ClobberingError` (nested `===` corrections) is reported at the
        // visited `send`, not at the selector.
        offense.visited_at = Some(node.location().start() as usize);
        self.offenses.push(offense);
    }

    fn replacement(&self, lhs: &Node<'_>, rhs: &Node<'_>) -> Option<Vec<u8>> {
        if let Some(paren) = lhs.as_parentheses_node() {
            return self.begin_replacement(lhs, paren.body(), rhs);
        }
        if self.is_const(lhs) || self_class(lhs) {
            let mut out = self.parenthesize_if_needed(rhs);
            out.extend_from_slice(b".is_a?(");
            out.extend(self.source_of(lhs));
            out.push(b')');
            return Some(out);
        }
        None
    }

    fn begin_replacement(
        &self,
        lhs: &Node<'_>,
        body: Option<Node<'_>>,
        rhs: &Node<'_>,
    ) -> Option<Vec<u8>> {
        let body = body?;
        let first = match body.as_statements_node() {
            Some(stmts) => stmts.body().iter().next()?,
            None => body,
        };
        let range = first.as_range_node()?;
        let all_numeric = [range.left(), range.right()]
            .into_iter()
            .flatten()
            .all(|n| is_numeric(&n));
        let method: &[u8] = if self.cfg.ruby27 && !all_numeric {
            b"cover?"
        } else {
            b"include?"
        };
        let mut out = self.source_of(lhs);
        out.push(b'.');
        out.extend_from_slice(method);
        out.push(b'(');
        out.extend(self.source_of(rhs));
        out.push(b')');
        Some(out)
    }

    fn parenthesize_if_needed(&self, node: &Node<'_>) -> Vec<u8> {
        let src = self.source_of(node);
        if !requires_parentheses(node) {
            return src;
        }
        let mut out = Vec::with_capacity(src.len() + 2);
        out.push(b'(');
        out.extend(src);
        out.push(b')');
        out
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run_with(src: &str, cfg: Configured) -> Vec<(String, Option<String>)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&source, &result.node(), cfg)
            .into_iter()
            .map(|o| {
                let fix = o.edits.first().map(|e| {
                    let mut s = src.as_bytes().to_vec();
                    s.splice(e.begin..e.end, e.replacement.iter().copied());
                    String::from_utf8(s).unwrap()
                });
                (src[o.begin..o.end].to_string(), fix)
            })
            .collect()
    }

    const DEFAULT: Configured = Configured {
        allow_on_constant: false,
        allow_on_self_class: false,
        ruby27: true,
        whitequark: true,
    };

    fn fix(src: &str) -> Option<String> {
        let mut r = run_with(src, DEFAULT);
        assert_eq!(r.len(), 1, "{src:?}");
        r.pop().unwrap().1
    }

    #[test]
    fn ranges() {
        assert_eq!(fix("(1..100) === 7").unwrap(), "(1..100).include?(7)");
        assert_eq!(fix("(1.0..) === 7").unwrap(), "(1.0..).include?(7)");
        assert_eq!(fix("(-1r..2i) === 7").unwrap(), "(-1r..2i).include?(7)");
        assert_eq!(
            fix("(__LINE__..2) === 7").unwrap(),
            "(__LINE__..2).include?(7)"
        );
        assert_eq!(fix("(- 1..2) === 7").unwrap(), "(- 1..2).cover?(7)");
        assert_eq!(fix("('a'..'z') === c").unwrap(), "('a'..'z').cover?(c)");
        assert_eq!(fix("(1..2; 3) === c").unwrap(), "(1..2; 3).include?(c)");
        let r = run_with(
            "('a'..'z') === c",
            Configured {
                ruby27: false,
                ..DEFAULT
            },
        );
        assert_eq!(r[0].1.as_deref(), Some("('a'..'z').include?(c)"));
        assert_eq!(fix("((1..2)) === c"), None);
        assert_eq!(fix("() === c"), None);
        assert_eq!(fix("x === c"), None);
    }

    #[test]
    fn constants() {
        assert_eq!(fix("Array === x").unwrap(), "x.is_a?(Array)");
        assert_eq!(fix("::Foo::Bar.===(x)").unwrap(), "x.is_a?(::Foo::Bar)");
        assert_eq!(fix("Array === a[1]").unwrap(), "(a[1]).is_a?(Array)");
        assert_eq!(fix("Array.===(a && b)").unwrap(), "(a && b).is_a?(Array)");
        assert_eq!(fix("Array.===(a ||= b)").unwrap(), "(a ||= b).is_a?(Array)");
        assert_eq!(
            fix("Array.===(a ? b : c)").unwrap(),
            "(a ? b : c).is_a?(Array)"
        );
        assert_eq!(fix("Array.===(1..2)").unwrap(), "(1..2).is_a?(Array)");
        assert_eq!(fix("Array === -x").unwrap(), "(-x).is_a?(Array)");
        assert_eq!(fix("Array === a&.+(b)").unwrap(), "a&.+(b).is_a?(Array)");
        assert_eq!(fix("Array.===(&b)").unwrap(), "&b.is_a?(Array)");
        assert_eq!(fix("Array.===(x) { }").unwrap(), "x.is_a?(Array) { }");
        assert_eq!(fix("Array.===(a.b = 1)").unwrap(), "(a.b = 1).is_a?(Array)");
        assert_eq!(
            fix("Array.===(a&.b = 1)").unwrap(),
            "(a&.b = 1).is_a?(Array)"
        );
        assert_eq!(
            fix("Array.===(/(?<n>x)/ =~ b)").unwrap(),
            "/(?<n>x)/ =~ b.is_a?(Array)"
        );
        assert_eq!(fix("Array === foo { }").unwrap(), "foo { }.is_a?(Array)");
        assert!(run_with("FOO === x", DEFAULT).is_empty());
        assert!(run_with("Foo::BAR === x", DEFAULT).is_empty());
        assert!(run_with("__ENCODING__ === x", DEFAULT).is_empty());
        assert!(run_with("/re/ === x", DEFAULT).is_empty());
        assert!(run_with("/#{re}/ === x", DEFAULT).is_empty());
        assert!(run_with("Array.===(a, b)", DEFAULT).is_empty());
        assert!(run_with("Array&.===(a)", DEFAULT).is_empty());
        let on_const = Configured {
            allow_on_constant: true,
            ..DEFAULT
        };
        assert!(run_with("Array === x", on_const).is_empty());
        // parser_whitequark lexes these as method calls.
        assert_eq!(fix("ÑANDÚ === x"), None);
        assert_eq!(fix("Foo::Ñandú === x"), None);
        assert_eq!(run_with("Foo::Ñandú === x", on_const).len(), 1);
        let prism = Configured {
            whitequark: false,
            ..DEFAULT
        };
        assert!(run_with("ÑANDÚ === x", prism).is_empty());
        assert_eq!(
            run_with("Foo::Ñandú === x", prism)[0].1.as_deref(),
            Some("x.is_a?(Foo::Ñandú)")
        );
    }

    #[test]
    fn self_class() {
        assert_eq!(fix("self.class === x").unwrap(), "x.is_a?(self.class)");
        assert_eq!(fix("self.class { } === x"), None);
        assert_eq!(fix("self&.class === x"), None);
        let allow = Configured {
            allow_on_self_class: true,
            ..DEFAULT
        };
        assert!(run_with("self.class === x", allow).is_empty());
        assert_eq!(run_with("self&.class === x", allow).len(), 1);
    }
}
