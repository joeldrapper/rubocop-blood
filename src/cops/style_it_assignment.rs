//! `Style/ItAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports `loc.name` of every Parser `lvasgn`,
//! `arg`, `optarg`, `restarg`, `blockarg`, `kwarg`, `kwoptarg` and
//! `kwrestarg` node named `it`. No options, no autocorrection.
//! Parser-vs-Prism mapping:
//!
//! * `lvasgn` = LocalVariableWriteNode, the target of the
//!   LocalVariable{Operator,Or,And}WriteNodes (`it += 1`, `it ||= 1`), and
//!   LocalVariableTargetNode outside patterns (multiple assignment,
//!   `for it in`, `rescue => it`), all reported at their name.
//! * Not `lvasgn`: pattern captures (`in it`, `=> it`, `{it:}`, `*it`,
//!   `**it`; Parser's `match_var`) and regexp named captures
//!   (MatchWriteNode targets; Parser's `match_with_lvasgn` has no
//!   `lvasgn` child). Pinned expressions and guards inside a pattern are
//!   ordinary code again.
//! * `arg`/`optarg`/`restarg`/`blockarg`/`kwarg`/`kwoptarg`/`kwrestarg` =
//!   Required/Optional/Rest/Block/RequiredKeyword/OptionalKeyword/
//!   KeywordRest ParameterNodes (method, block and lambda parameters,
//!   destructured ones included). A keyword's `name_loc` includes the
//!   colon, Parser's `loc.name` does not. Block-local variables
//!   (`|x; it|`, Parser's `shadowarg`) are not reported.

use super::nodes::{Id, Kind, NodeIndex, kind};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Style/ItAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ItAssignment),
    notes: "0 diffs: spec corpus (g01-g03), 10 corpus variants (copdiff + difftest --only), fixtures at TargetRubyVersion 2.6/2.7/3.0/3.3/3.4/3.5 (emacs output incl. errors): lvasgn incl. op/or/and-assign, masgn (nested, splat, trailing comma), for, rescue =>, interpolation/heredoc/xstr/%W, BEGIN, while/if modifiers, def/defs/endless params of all kinds, block/lambda/numblock/it-block params (procarg0, destructured, shadowargs), patterns (match_var, pin, guards, =>/in), named captures, self./@/$/const/::Const/index/attr assignment, csend, disable directives, CRLF, binary/invalid UTF-8/multibyte, syntax errors; no options, no autocorrect",
};

const MSG: &str = "`it` is the default block parameter; consider another name.";

pub struct ItAssignment;

struct Cfg;

impl super::NativeCop for ItAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker { offenses: vec![] };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::LocalVariableWriteNode,
            Kind::LocalVariableOperatorWriteNode,
            Kind::LocalVariableOrWriteNode,
            Kind::LocalVariableAndWriteNode,
            Kind::LocalVariableTargetNode,
            Kind::RequiredParameterNode,
            Kind::OptionalParameterNode,
            Kind::RestParameterNode,
            Kind::BlockParameterNode,
            Kind::RequiredKeywordParameterNode,
            Kind::OptionalKeywordParameterNode,
            Kind::KeywordRestParameterNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_local_variable_write_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_local_variable_operator_write_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_local_variable_or_write_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_local_variable_and_write_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_local_variable_target_node() {
                if n.name().as_slice() == b"it" && !in_pattern(nodes, id) {
                    w.check(n.name().as_slice(), n.location());
                }
            } else if let Some(n) = node.as_required_parameter_node() {
                w.check(n.name().as_slice(), n.location());
            } else if let Some(n) = node.as_optional_parameter_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_rest_parameter_node() {
                if let (Some(name), Some(loc)) = (n.name(), n.name_loc()) {
                    w.check(name.as_slice(), loc);
                }
            } else if let Some(n) = node.as_block_parameter_node() {
                if let (Some(name), Some(loc)) = (n.name(), n.name_loc()) {
                    w.check(name.as_slice(), loc);
                }
            } else if let Some(n) = node.as_required_keyword_parameter_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_optional_keyword_parameter_node() {
                w.check(n.name().as_slice(), n.name_loc());
            } else if let Some(n) = node.as_keyword_rest_parameter_node()
                && let (Some(name), Some(loc)) = (n.name(), n.name_loc())
            {
                w.check(name.as_slice(), loc);
            }
        }
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

/// Whether the LocalVariableTargetNode `id` is a pattern capture (Parser's
/// `match_var`, not `lvasgn`) or a regexp named capture (a MatchWriteNode
/// target, not a Parser node at all): the nearest enclosing pattern (an
/// `in`, `=>` or `in` predicate's pattern) is not cut off by code in
/// between (a pinned expression, a guard's condition, an assigned value).
fn in_pattern(nodes: &NodeIndex<'_>, id: Id) -> bool {
    let mut child = id;
    for p in nodes.ancestors(id) {
        let parent = nodes.node(p);
        // Whether `child` is the field `n` of `parent`.
        let is = |n: Node<'_>| {
            let (c, l) = (nodes.node(child).location(), n.location());
            (c.start(), c.end()) == (l.start(), l.end()) && nodes.kind(child) == kind(&n)
        };
        match nodes.kind(p) {
            Kind::MatchWriteNode => {
                // The named captures' targets; the call is ordinary code.
                if !is(parent.as_match_write_node().unwrap().call().as_node()) {
                    return true;
                }
            }
            Kind::InNode => {
                if is(parent.as_in_node().unwrap().pattern()) {
                    return true;
                }
            }
            Kind::MatchPredicateNode => {
                if is(parent.as_match_predicate_node().unwrap().pattern()) {
                    return true;
                }
            }
            Kind::MatchRequiredNode => {
                if is(parent.as_match_required_node().unwrap().pattern()) {
                    return true;
                }
            }
            Kind::IfNode => {
                // A guard's condition is code again (outside a pattern, the
                // predicate is code anyway).
                if is(parent.as_if_node().unwrap().predicate()) {
                    return false;
                }
            }
            Kind::UnlessNode => {
                if is(parent.as_unless_node().unwrap().predicate()) {
                    return false;
                }
            }
            Kind::LocalVariableWriteNode
            | Kind::LocalVariableOperatorWriteNode
            | Kind::LocalVariableOrWriteNode
            | Kind::LocalVariableAndWriteNode
            | Kind::OptionalParameterNode
            | Kind::OptionalKeywordParameterNode
            | Kind::PinnedExpressionNode => return false,
            _ => {}
        }
        child = p;
    }
    false
}

impl Walker {
    /// Reports the name `it` starting at `loc` (`it` alone, or `it:`).
    fn check(&mut self, name: &[u8], loc: Location<'_>) {
        if name != b"it" {
            return;
        }
        let begin = loc.start() as usize;
        let end = begin + 2;
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }
}
