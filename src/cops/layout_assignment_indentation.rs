//! `Layout/AssignmentIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, `CheckAssignment` + `Alignment`) checks every
//! `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn`/`masgn`/`op_asgn`/`or_asgn`/
//! `and_asgn` with a right-hand side, and every `send` (not `csend`) whose
//! map has an operator, i.e. a setter call (`a.b = x`, `a[i] = x`; the
//! right-hand side is its last argument). When the right-hand side starts on
//! a later line than the operator and begins its line, it must be indented
//! `IndentationWidth` past the display column of the assignment, or of its
//! parent when that is an assignment starting on the same line.
//!
//! In Prism these are the `*WriteNode`s (`=`), `*OperatorWriteNode`s,
//! `*OrWriteNode`s and `*AndWriteNode`s (all with a `value`), and a
//! `CallNode` with an `equal_loc` and no `&.`.
//!
//! The parent counts when it is `assignment?`: an assignment of the list
//! above, or a setter `send`/`csend` (`setter_method?`), whatever child of
//! it the node is (`a[b =\n  c] = d` takes `a`'s column).
//!
//! Upstream bug reproduced: `leftmost_multiple_assignment` discards its
//! recursive call, so in `a = b = c =\n  d` the base is `b`, not `a`.
//!
//! An offense whose range lies inside one this cop already reported in the
//! file is reported without a correction (`Alignment#check_alignment`).

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, display_column, line0};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, ParseResult, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/AssignmentIndentation";

const MSG: &str = "Indent the first line of the right-hand-side of a multi-line assignment.";

pub struct AssignmentIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&AssignmentIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g05, 5 offenses) and all 10 corpus variants (6 offenses) plain and native -a/-A; edge cases (setter/op/masgn chains, heredocs, =begin, tabs, Width 0/4/7, CRLF, BOM, wide chars) match at default target and Ruby 3.4",
};

#[derive(Debug)]
struct Config {
    /// `Alignment#configured_indentation_width`.
    width: i64,
    /// `Layout/IndentationStyle: EnforcedStyle: tabs`: the corrector makes
    /// no edits (tab correction is off for this cop).
    using_tabs: bool,
}

impl super::NativeCop for AssignmentIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(crate::config::Value::Int(i)) => *i,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.get("EnforcedStyle"))
            .is_some_and(|v| matches!(v, crate::config::Value::Str(s) if s == "tabs"));
        Ok(Box::new(Config { width, using_tabs }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check_file(self, file.source, file.parse)
    }
}

fn check_file(cfg: &Config, source: &SourceFile, parse: &ParseResult<'_>) -> Vec<Offense> {
    let mut c = Checker {
        cfg,
        source,
        parse,
        strings: None,
        parents: HashMap::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    c.visit(&parse.node());
    c.offenses
}

/// A node upstream's `CheckAssignment` checks: its operator, its
/// right-hand side, and whether it is `Node#assignment?` (a setter is
/// `assignment?` too, through `setter_method?`, but as a parent of all its
/// children, which the visitor records).
struct Assignment<'pr> {
    operator: Location<'pr>,
    rhs: Node<'pr>,
    assignment: bool,
}

fn assignment<'pr>(node: &Node<'pr>) -> Option<Assignment<'pr>> {
    macro_rules! asgn {
        ($n:expr, $op:ident) => {
            Some(Assignment {
                operator: $n.$op(),
                rhs: $n.value(),
                assignment: true,
            })
        };
    }
    match node {
        Node::LocalVariableWriteNode { .. } => {
            asgn!(node.as_local_variable_write_node()?, operator_loc)
        }
        Node::InstanceVariableWriteNode { .. } => {
            asgn!(node.as_instance_variable_write_node()?, operator_loc)
        }
        Node::ClassVariableWriteNode { .. } => {
            asgn!(node.as_class_variable_write_node()?, operator_loc)
        }
        Node::GlobalVariableWriteNode { .. } => {
            asgn!(node.as_global_variable_write_node()?, operator_loc)
        }
        Node::ConstantWriteNode { .. } => asgn!(node.as_constant_write_node()?, operator_loc),
        Node::ConstantPathWriteNode { .. } => {
            asgn!(node.as_constant_path_write_node()?, operator_loc)
        }
        Node::MultiWriteNode { .. } => asgn!(node.as_multi_write_node()?, operator_loc),
        Node::LocalVariableOperatorWriteNode { .. } => asgn!(
            node.as_local_variable_operator_write_node()?,
            binary_operator_loc
        ),
        Node::InstanceVariableOperatorWriteNode { .. } => asgn!(
            node.as_instance_variable_operator_write_node()?,
            binary_operator_loc
        ),
        Node::ClassVariableOperatorWriteNode { .. } => asgn!(
            node.as_class_variable_operator_write_node()?,
            binary_operator_loc
        ),
        Node::GlobalVariableOperatorWriteNode { .. } => asgn!(
            node.as_global_variable_operator_write_node()?,
            binary_operator_loc
        ),
        Node::ConstantOperatorWriteNode { .. } => {
            asgn!(node.as_constant_operator_write_node()?, binary_operator_loc)
        }
        Node::ConstantPathOperatorWriteNode { .. } => asgn!(
            node.as_constant_path_operator_write_node()?,
            binary_operator_loc
        ),
        Node::CallOperatorWriteNode { .. } => {
            asgn!(node.as_call_operator_write_node()?, binary_operator_loc)
        }
        Node::IndexOperatorWriteNode { .. } => {
            asgn!(node.as_index_operator_write_node()?, binary_operator_loc)
        }
        Node::LocalVariableOrWriteNode { .. } => {
            asgn!(node.as_local_variable_or_write_node()?, operator_loc)
        }
        Node::InstanceVariableOrWriteNode { .. } => {
            asgn!(node.as_instance_variable_or_write_node()?, operator_loc)
        }
        Node::ClassVariableOrWriteNode { .. } => {
            asgn!(node.as_class_variable_or_write_node()?, operator_loc)
        }
        Node::GlobalVariableOrWriteNode { .. } => {
            asgn!(node.as_global_variable_or_write_node()?, operator_loc)
        }
        Node::ConstantOrWriteNode { .. } => asgn!(node.as_constant_or_write_node()?, operator_loc),
        Node::ConstantPathOrWriteNode { .. } => {
            asgn!(node.as_constant_path_or_write_node()?, operator_loc)
        }
        Node::CallOrWriteNode { .. } => asgn!(node.as_call_or_write_node()?, operator_loc),
        Node::IndexOrWriteNode { .. } => asgn!(node.as_index_or_write_node()?, operator_loc),
        Node::LocalVariableAndWriteNode { .. } => {
            asgn!(node.as_local_variable_and_write_node()?, operator_loc)
        }
        Node::InstanceVariableAndWriteNode { .. } => {
            asgn!(node.as_instance_variable_and_write_node()?, operator_loc)
        }
        Node::ClassVariableAndWriteNode { .. } => {
            asgn!(node.as_class_variable_and_write_node()?, operator_loc)
        }
        Node::GlobalVariableAndWriteNode { .. } => {
            asgn!(node.as_global_variable_and_write_node()?, operator_loc)
        }
        Node::ConstantAndWriteNode { .. } => {
            asgn!(node.as_constant_and_write_node()?, operator_loc)
        }
        Node::ConstantPathAndWriteNode { .. } => {
            asgn!(node.as_constant_path_and_write_node()?, operator_loc)
        }
        Node::CallAndWriteNode { .. } => asgn!(node.as_call_and_write_node()?, operator_loc),
        Node::IndexAndWriteNode { .. } => asgn!(node.as_index_and_write_node()?, operator_loc),
        Node::CallNode { .. } => {
            // `on_send` (no `on_csend`): a setter's map has the operator.
            let call = node.as_call_node()?;
            if call.is_safe_navigation() {
                return None;
            }
            let operator = call.equal_loc()?;
            let rhs = call.arguments()?.arguments().iter().last()?;
            Some(Assignment {
                operator,
                rhs,
                assignment: false,
            })
        }
        _ => None,
    }
}

struct Checker<'a, 'p> {
    cfg: &'a Config,
    source: &'a SourceFile,
    parse: &'a ParseResult<'p>,
    /// The file's string ranges, built on the first correction.
    strings: Option<StringRanges>,
    /// `node.parent` when it is `assignment?`: a right-hand side's range
    /// mapped to its assignment's start.
    parents: HashMap<(usize, usize), usize>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn check(&mut self, node: &Node<'_>, a: &Assignment<'_>) {
        let src = self.source;
        let (start, end) = alignment_corrector::node_range(node);
        let (rb, re) = alignment_corrector::node_range(&a.rhs);
        if a.assignment {
            self.parents.insert((rb, re), start);
        }
        // `return if same_line?(node.loc.operator, rhs)`.
        if line0(src, a.operator.start() as usize) == line0(src, rb) {
            return;
        }
        // `leftmost_multiple_assignment(node)`: the parent when it is an
        // assignment on the same first line (one level only, as upstream).
        let leftmost = match self.parents.get(&(start, end)) {
            Some(&p) if line0(src, p) == line0(src, start) => p,
            _ => start,
        };
        let base = display_column(src, leftmost) as i64;
        // `check_alignment([rhs], base + configured_indentation_width)`.
        if !begins_its_line(src, rb) {
            return;
        }
        let delta = base + self.cfg.width - display_column(src, rb) as i64;
        if delta == 0 {
            return;
        }
        if !self.seen.insert((rb, re)) {
            return;
        }
        let nested = self.offenses.iter().any(|o| rb >= o.begin && re <= o.end);
        let (edits, corrector) = if nested {
            (vec![], None)
        } else {
            let strings = self
                .strings
                .get_or_insert_with(|| StringRanges::new(&src.raw, self.parse));
            let ind = Indentation {
                using_tabs: self.cfg.using_tabs,
                width: 2,
            };
            let raw = &src.raw;
            let edits = alignment_corrector::correct(raw, strings, rb, re, delta, false, ind);
            let corrector = alignment_corrector::corrector(raw, |c| {
                alignment_corrector::correct_into(c, raw, strings, rb, re, delta, false, ind)
            });
            (edits, corrector)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: rb,
            end: re,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        // A setter `send`/`csend` is `assignment?` (`setter_method?`) as a
        // parent of its receiver and arguments.
        if let Some(call) = node.as_call_node()
            && call.equal_loc().is_some()
        {
            let start = node.location().start() as usize;
            let children = call.receiver().into_iter().chain(
                call.arguments()
                    .into_iter()
                    .flat_map(|a| a.arguments().iter()),
            );
            for child in children {
                self.parents
                    .insert(alignment_corrector::node_range(&child), start);
            }
        }
        if let Some(a) = assignment(&node) {
            self.check(&node, &a);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    type Found = (usize, usize, Vec<(usize, usize, Vec<u8>)>);

    fn run(src: &str) -> Vec<Found> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Config {
            width: 2,
            using_tabs: false,
        };
        let mut v: Vec<Found> = check_file(&cfg, &file, &parse)
            .into_iter()
            .map(|o| {
                assert_eq!(o.message, MSG);
                assert_eq!(o.correctable, !o.edits.is_empty());
                (
                    o.begin,
                    o.end,
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, e.replacement))
                        .collect(),
                )
            })
            .collect();
        v.sort_by_key(|o| o.0);
        v
    }

    #[test]
    fn indents_rhs() {
        let src = "value =\nif foo\n  'bar'\nend\n";
        assert_eq!(
            run(src),
            vec![(
                8,
                26,
                vec![
                    (8, 8, b"  ".to_vec()),
                    (15, 15, b"  ".to_vec()),
                    (23, 23, b"  ".to_vec())
                ]
            )]
        );
        assert!(run("value =\n  if foo\n    'bar'\n  end\n").is_empty());
        assert!(run("value = if foo\n  'bar'\nend\n").is_empty());
    }

    #[test]
    fn setters_and_chains() {
        // A setter call; `&.` is not checked.
        assert_eq!(run("a.b =\n    c\n"), vec![(10, 11, vec![(8, 10, vec![])])]);
        assert!(run("a&.b =\n    c\n").is_empty());
        // The base is the parent assignment on the same line, one level up.
        assert!(run("a = b =\n  c\n").is_empty());
        // (upstream would want column 2 from `x`; it takes `a`.)
        assert!(run("x = a = b =\n      c\n").is_empty());
        assert_eq!(run("x = a = b =\n  c\n").len(), 1);
        // A nested offense gets no correction.
        let r = run("a =\nb =\nc\n");
        assert_eq!(r.len(), 2);
        assert!(!r[0].2.is_empty());
        assert!(r[1].2.is_empty());
    }
}
