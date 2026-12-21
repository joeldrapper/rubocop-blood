//! `Style/RedundantArrayConstructor`, matched on Prism's AST.
//!
//! Upstream's `on_send` (no `on_csend`) matches three `send` shapes:
//!
//! - `(send (const {nil? cbase} :Array) :new $(array ...))`: `Array.new`
//!   (`Array::new` too) with exactly one Parser argument (a `&blk` counts)
//!   that is an array literal. The offense is receiver through selector; the
//!   correction keeps only the array.
//! - `(send (const {nil? cbase} :Array) :[] $...)`: any arguments. Parser
//!   (without `emit_index`) builds `Array[x]` as a `send` whose selector is
//!   the brackets, and the `send` inside `Array[x] += 1` (`||=`, `&&=`) is
//!   visited as well. The explicit `Array.[](x)` form has selector `[]`, so
//!   its correction leaves `[](x)`, as upstream's does. The offense is the
//!   receiver; the correction keeps selector start through the `send`'s end.
//! - `(send nil? :Array $(array ...))`: `Array([...])`. The offense is the
//!   selector; the correction keeps only the array.
//!
//! The correction is upstream's two `remove`s (the second can be an empty
//! range), on the Parser `send` range (without a literal block).

use super::nodes::{Kind, NodeIndex};
use super::util::{is_global_const, send_range};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/RedundantArrayConstructor";

const MSG: &str = "Remove the redundant `Array` constructor.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantArrayConstructor),
    notes: "verified 0 diffs: spec corpus (14), 5 default repos, enabled variant on 3 repos, edge files (Array.new/::Array/Array[]/Array(), blocks, &., comments, heredocs, `- 1`, CRLF, BOM, multibyte, tabs) at Ruby 2.7 and 3.4; acdiff -a/-A 0 diffs",
};

pub struct RedundantArrayConstructor;

struct Configured;

impl super::NativeCop for RedundantArrayConstructor {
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
        check(file.source.raw.len(), file.nodes())
    }
}

fn check(len: usize, nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker {
        len,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::IndexOperatorWriteNode,
        Kind::IndexOrWriteNode,
        Kind::IndexAndWriteNode,
    ]) {
        v.on_node(nodes.node(id));
    }
    v.offenses
}

struct Checker {
    len: usize,
    offenses: Vec<Offense>,
}

/// The single Parser argument of `call`, if it is an array literal.
fn single_array_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let mut args = call.arguments()?.arguments().iter();
    let arg = args.next()?;
    if args.next().is_some() || arg.as_array_node().is_none() {
        return None;
    }
    Some(arg)
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

impl Checker {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let selector = (selector.start() as usize, selector.end() as usize);
        let node = send_range(call);
        match call.name().as_slice() {
            b"new" => {
                let Some(recv) = call.receiver() else { return };
                if !is_global_const(&recv, &[b"Array"]) {
                    return;
                }
                let Some(array) = single_array_arg(call) else {
                    return;
                };
                let r = range(&recv);
                self.register((r.0, selector.1), node, range(&array));
            }
            b"Array" => {
                if call.receiver().is_some() {
                    return;
                }
                let Some(array) = single_array_arg(call) else {
                    return;
                };
                self.register(selector, node, range(&array));
            }
            b"[]" => {
                let Some(recv) = call.receiver() else { return };
                if !is_global_const(&recv, &[b"Array"]) {
                    return;
                }
                self.register(range(&recv), node, (selector.0, node.1));
            }
            _ => {}
        }
    }

    /// The `send` inside `Array[x] op= y` (Prism's index write nodes).
    fn on_index_write(
        &mut self,
        receiver: Option<Node<'_>>,
        safe_navigation: bool,
        opening: (usize, usize),
        closing: (usize, usize),
    ) {
        if safe_navigation {
            return;
        }
        let Some(recv) = receiver else { return };
        if !is_global_const(&recv, &[b"Array"]) {
            return;
        }
        let r = range(&recv);
        let node = (r.0, closing.1);
        self.register(r, node, (opening.0, node.1));
    }

    fn register(&mut self, offense: (usize, usize), node: (usize, usize), keep: (usize, usize)) {
        let mut c = Corrector::new(self.len);
        // Both ranges lie inside the source and do not overlap.
        let _ = c.remove(node.0, keep.0);
        let _ = c.remove(keep.1, node.1);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: offense.0,
            end: offense.1,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }
}

fn loc(l: ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

impl Checker {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_call_node() {
            self.on_send(&node);
        } else if let Some(node) = n.as_index_operator_write_node() {
            self.on_index_write(
                node.receiver(),
                node.is_safe_navigation(),
                loc(node.opening_loc()),
                loc(node.closing_loc()),
            );
        } else if let Some(node) = n.as_index_or_write_node() {
            self.on_index_write(
                node.receiver(),
                node.is_safe_navigation(),
                loc(node.opening_loc()),
                loc(node.closing_loc()),
            );
        } else if let Some(node) = n.as_index_and_write_node() {
            self.on_index_write(
                node.receiver(),
                node.is_safe_navigation(),
                loc(node.opening_loc()),
                loc(node.closing_loc()),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense text, corrected source)
    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut v: Vec<_> = check(src.len(), &NodeIndex::build(&result.node()))
            .into_iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect();
        v.sort();
        v
    }

    fn one(src: &str, text: &str, fixed: &str) {
        assert_eq!(
            run(src),
            vec![(text.to_string(), fixed.to_string())],
            "{src:?}"
        );
    }

    #[test]
    fn offenses() {
        one("Array.new([])", "Array.new", "[]");
        one("::Array.new([])", "::Array.new", "[]");
        one("Array::new([1])", "Array::new", "[1]");
        one("Array.new([1]) { }", "Array.new", "[1] { }");
        one("Array.new %w[a b]", "Array.new", "%w[a b]");
        one("Array[]", "Array", "[]");
        one("::Array[1, 2]", "::Array", "[1, 2]");
        one("x = Array[*a, &b]", "Array", "x = [*a, &b]");
        one("Array.[](1)", "Array", "[](1)");
        one("Array.[] 1", "Array", "[] 1");
        one("Array::[](2)", "Array", "[](2)");
        one("Array[1][2]", "Array", "[1][2]");
        one("Array([])", "Array", "[]");
        one("Array [1]", "Array", "[1]");
        one("Array[1] += 1", "Array", "[1] += 1");
        one("Array[1] ||= 2", "Array", "[1] ||= 2");
        one("Array[1] &&= 2", "Array", "[1] &&= 2");
    }

    #[test]
    fn no_offenses() {
        for src in [
            "[]",
            "Array.new(array)",
            "Array(array)",
            "Array.new(3, 'foo')",
            "Array.new(3) { 'foo' }",
            "Array.new([1], &b)",
            "Array([1], &b)",
            "Array&.new([1])",
            "Array&.[](1)",
            "Array[1], b = 1, 2",
            "Array[1] = 2",
            "Array.new([1] => 2)",
            "Foo::Array[1]",
            "Foo::Array.new([1])",
            "x.Array([1])",
            "Array ([1])",
            "Array.new(*a)",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
