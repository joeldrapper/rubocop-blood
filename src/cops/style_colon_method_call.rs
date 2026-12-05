//! `Style/ColonMethodCall`, matched on Prism's AST.
//!
//! Upstream's `on_send` flags a Parser `send` with a receiver whose
//! `loc.dot` is `::`, unless the method name starts with an ASCII capital
//! (`Foo::Bar()`) or the call is Java interop. In Prism those sends are the
//! call nodes whose `call_operator_loc` is `::`: `CallNode` (`foo::()` is
//! `:call`, operators like `foo::+(1)` included), and the call parts of
//! `Foo::bar += 1` / `||=` / `&&=` and of `a::b, c = ...`, `for a::b in`,
//! `rescue => a::b` (`CallTargetNode`). `Foo::Bar` without arguments is a
//! constant, and `&.` never spells `::`.
//!
//! Java interop: upstream walks `receiver.receiver` while it is not nil and
//! checks the last node for `(const nil? :Java)`. `Node#receiver` is the
//! receiver of a `send`/`csend`, of the call of a block (any block type, so
//! the block attached to a Prism call is transparent), and of a `defs`
//! (`DefNode#receiver`); it is nil for everything else, including `super`,
//! `yield` and `defined?` (their `node_parts` start with nil), lambdas,
//! parentheses and constants (`Java::Foo::bar` is flagged).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode, Location,
    Node, Visit,
};

pub const COP_NAME: &str = "Style/ColonMethodCall";

const MSG: &str = "Do not use `::` for method calls.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ColonMethodCall),
    notes: "Verified: 0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture",
};

pub struct ColonMethodCall;

struct Configured;

impl super::NativeCop for ColonMethodCall {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node())
    }
}

pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.visit(root);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

/// Upstream's `Node#receiver` (or `DefNode#receiver`) of a Parser node,
/// seen from Prism.
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(call) = node.as_call_node() {
        call.receiver()
    } else if let Some(def) = node.as_def_node() {
        def.receiver()
    } else {
        None
    }
}

/// `(const nil? :Java)` at the end of the receiver chain.
fn java_interop(receiver: Node<'_>) -> bool {
    let mut node = receiver;
    while let Some(next) = parser_receiver(&node) {
        node = next;
    }
    node.as_constant_read_node()
        .is_some_and(|c| c.name().as_slice() == b"Java")
}

impl Checker {
    fn check(&mut self, receiver: Option<Node<'_>>, dot: Option<Location<'_>>, name: &[u8]) {
        let (Some(receiver), Some(dot)) = (receiver, dot) else {
            return;
        };
        if dot.as_slice() != b"::" {
            return;
        }
        if name.first().is_some_and(u8::is_ascii_uppercase) {
            return;
        }
        if java_interop(receiver) {
            return;
        }
        let (begin, end) = (dot.start() as usize, dot.end() as usize);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: b".".to_vec(),
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.name().as_slice(),
        );
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.read_name().as_slice(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.read_name().as_slice(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.check(
            node.receiver(),
            node.call_operator_loc(),
            node.read_name().as_slice(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        self.check(
            Some(node.receiver()),
            Some(node.call_operator_loc()),
            node.name().as_slice(),
        );
        ruby_prism::visit_call_target_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<usize> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs: Vec<usize> = check(&result.node()).into_iter().map(|o| o.begin).collect();
        offs.sort();
        offs
    }

    #[test]
    fn flags_double_colon_calls() {
        assert_eq!(run("FileUtils::rmdir(dir)"), vec![9]);
        assert_eq!(run("foo::()"), vec![3]);
        assert_eq!(run("foo::+(1)"), vec![3]);
        assert_eq!(run("Foo::bar = 1"), vec![3]);
        assert_eq!(run("Foo::bar += 1"), vec![3]);
        assert_eq!(run("Foo::bar ||= 1"), vec![3]);
        assert_eq!(run("Foo::bar &&= 1"), vec![3]);
        assert_eq!(run("a::b, c = 1, 2"), vec![1]);
        assert_eq!(run("for Foo::bar in x; end"), vec![7]);
        assert_eq!(run("Foo::Ébar()"), vec![3]);
        assert_eq!(run("Foo::foo::[](1)"), vec![3, 8]);
    }

    #[test]
    fn skips_camel_case_constants_and_dots() {
        assert!(run("Foo::Bar()").is_empty());
        assert!(run("Foo::Bar 1").is_empty());
        assert!(run("Foo::Bar").is_empty());
        assert!(run("Foo.bar&.baz").is_empty());
    }

    #[test]
    fn skips_java_interop() {
        assert!(run("Java::int").is_empty());
        assert!(run("Java::com::foo").is_empty());
        assert!(run("Java::foo { it }::bar").is_empty());
        assert!(run("Java::foo[1]::bar").is_empty());
        assert!(run("Java&.foo::bar").is_empty());
        assert!(run("def Java.foo; end::bar").is_empty());
        assert_eq!(run("Java::Foo::bar"), vec![9]);
        assert_eq!(run("::Java::int"), vec![6]);
        assert_eq!(run("(Java)::foo"), vec![6]);
        assert_eq!(run("super(Java)::foo"), vec![11]);
        assert_eq!(run("-> {}::foo"), vec![5]);
    }
}
