//! `Style/ArrayFirstLast`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` for `[]`: a call with
//! exactly one argument, an `int` of value `0` or `-1`. It then walks
//! `node = node.receiver` while the receiver is a `send` (not `csend`) of
//! `[]` (`innermost_braces_node`), returns if that node's parent is a `send`
//! of `[]` or `[]=`, or if it is the target of an `op_asgn`/`or_asgn`/
//! `and_asgn`, and reports `Use `first`.`/`Use `last`.` (from the original
//! argument's value) at the innermost node's selector (`[0]`), or, when it
//! has a dot (`arr.[](0)`, `arr&.[] 0`), from the selector to the end of
//! the send. The correction replaces that range with `.first`/`.last`
//! (without the leading dot when the call has one). The cop has no options.
//!
//! Parser to Prism:
//!
//! * A Parser `send`/`csend` of `[]` is a `CallNode` named `[]`
//!   (`is_safe_navigation` for `csend`). A call with a literal block is a
//!   Parser `block` wrapping the send: as a receiver it is no `send`, so the
//!   walk stops there; as the reported call the send ends before the block
//!   (`util::send_range`).
//! * Parser's arguments include a block pass (`&blk`), which Prism keeps in
//!   `CallNode#block`.
//! * `int_type?` is Prism's `IntegerNode` (`-1` is one literal in both).
//!   Under parser_whitequark a sign, whitespace and an integer (`- 1`) is
//!   one `int` too (`util::signed_numeric`); under parser_prism it is a
//!   `-@` send. `__LINE__` is an `int` of its line, never `0` or `-1`.
//! * `node.parent`, for a node the walk did not move: the Parser parent is
//!   a `send` of `[]`/`[]=` when the node is the receiver or a direct
//!   argument of a non-safe-navigation `CallNode` named `[]` or `[]=`
//!   (`x[1] = arr[0]`: the value is the last argument), or of an
//!   `Index{Operator,Or,And}WriteNode` (whose Parser target is a `[]` send)
//!   or an `IndexTargetNode` (a `[]=` send in `mlhs`, `for`, `rescue =>`).
//!   When the walk moved, the parent is the call above in the chain: a
//!   `send` of `[]`, except when that call is the original `csend`.
//! * `arr[0] += 1` / `||=` / `&&=` targets are `Index*WriteNode`s, not
//!   `CallNode`s, so Prism never offers them (upstream skips them via
//!   `compound_assignment_target?`).
//!
//! Upstream quirk reproduced: `x[foo]&.[](0)` walks to `x[foo]`, whose
//! parent is a `csend`, and so reports and replaces `[foo]` (with the
//! original argument's `first`/`last`). Offenses at a range already
//! reported (outer call first, as the Commissioner visits) are dropped.

use super::util::{send_range, signed_numeric};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, Node,
    Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ArrayFirstLast";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayFirstLast),
    notes: "0 diffs: spec corpus, 5 repos own + default config, ~100 edge cases (CRLF, \
            csend chains, blocks, index assignments, signed/large ints) under both parser \
            engines; autocorrect native (-a/-A on rails/mastodon/discourse, -A on spec \
            corpus). No options.",
};

pub struct ArrayFirstLast;

struct Configured;

impl super::NativeCop for ArrayFirstLast {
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
        let mut v = Checker {
            fold: file.config.parser_engine() == "parser_whitequark",
            brace_children: HashSet::new(),
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker {
    /// parser_whitequark's folding of `- 1` into one literal.
    fold: bool,
    /// Ranges of nodes whose Parser parent is a `send` of `[]`/`[]=`.
    brace_children: HashSet<(usize, usize)>,
    /// Offense ranges already reported.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// A Parser `send` (not `csend`, not wrapped in a `block`) of `[]`.
fn is_index_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (call.name().as_slice() == b"[]"
        && !call.is_safe_navigation()
        && call
            .block()
            .is_none_or(|b| b.as_block_argument_node().is_some()))
    .then_some(call)
}

impl Checker {
    fn mark_children<'pr>(
        &mut self,
        receiver: Option<Node<'pr>>,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    ) {
        if let Some(r) = receiver {
            self.brace_children.insert(range(&r));
        }
        if let Some(a) = arguments {
            for arg in a.arguments().iter() {
                self.brace_children.insert(range(&arg));
            }
        }
    }

    /// `true` for `0`, `false` for `-1`, `None` otherwise or for a non-`int`.
    fn first_or_last(&self, node: &Node<'_>) -> Option<bool> {
        let (int, negate) = if let Some(i) = node.as_integer_node() {
            (i, false)
        } else if self.fold {
            let call = node.as_call_node()?;
            let lit = signed_numeric(&call)?;
            (lit.as_integer_node()?, call.name().as_slice() == b"-@")
        } else {
            return None;
        };
        let value = int.value();
        let (neg, digits) = value.to_u32_digits();
        let neg = neg != negate;
        if digits.iter().all(|&d| d == 0) {
            return Some(true);
        }
        let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
        (neg && len == 1 && digits[0] == 1).then_some(false)
    }

    fn on_send<'pr>(&mut self, call: &CallNode<'pr>) {
        if call.name().as_slice() != b"[]" {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(first) = self.first_or_last(&args.iter().next().unwrap()) else {
            return;
        };

        // innermost_braces_node
        let mut depth = 0usize;
        let mut innermost: Option<CallNode<'pr>> = None;
        loop {
            let receiver = innermost.as_ref().unwrap_or(call).receiver();
            match receiver.as_ref().and_then(is_index_send) {
                Some(inner) => {
                    innermost = Some(inner);
                    depth += 1;
                }
                None => break,
            }
        }
        let node = innermost.as_ref().unwrap_or(call);
        let skip = match depth {
            // A call with a literal block is the child of its Parser `block`.
            0 => {
                let l = node.location();
                node.block()
                    .is_none_or(|b| b.as_block_argument_node().is_some())
                    && self
                        .brace_children
                        .contains(&(l.start() as usize, l.end() as usize))
            }
            1 => !call.is_safe_navigation(),
            _ => true,
        };
        if skip {
            return;
        }

        let Some(selector) = node.message_loc() else {
            return;
        };
        let preferred = if first { "first" } else { "last" };
        let has_dot = node.call_operator_loc().is_some();
        let begin = selector.start() as usize;
        let end = if has_dot {
            send_range(node).1
        } else {
            selector.end() as usize
        };
        if !self.seen.insert((begin, end)) {
            return;
        }
        let replacement = if has_dot {
            preferred.to_string()
        } else {
            format!(".{preferred}")
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use `{preferred}`."),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if matches!(node.name().as_slice(), b"[]" | b"[]=") && !node.is_safe_navigation() {
            self.mark_children(node.receiver(), node.arguments());
        }
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.mark_children(node.receiver(), node.arguments());
        }
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.mark_children(node.receiver(), node.arguments());
        }
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.mark_children(node.receiver(), node.arguments());
        }
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.mark_children(Some(node.receiver()), node.arguments());
        ruby_prism::visit_index_target_node(self, node);
    }
}
