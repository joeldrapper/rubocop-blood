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
//!
//! `display_column` reads `processed_source.lines`, which a heredoc opened
//! on the last line of code can cut at a body line `__END__`
//! ([`super::util::processed_lines_len`]). A multi-line assignment in an
//! interpolation measured below that line (its leftmost assignment, or a
//! right-hand side that begins its line) raises `NoMethodError` (`nil[]`);
//! the cop reproduces the error ([`super::FileContext::cop_error`]) at the
//! assignment, keeping the offenses it added before.

use super::mixins::alignment::{checked_display_column, raise_display_column_error};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, line0, processed_lines_len};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, ParseResult};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/AssignmentIndentation";

const MSG: &str = "Indent the first line of the right-hand-side of a multi-line assignment.";

pub struct AssignmentIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AssignmentIndentation),
    notes: "0 offense or edit diffs against RuboCop 1.92.3 in plain, -a and -A runs across all 10 corpus variants and option tests. 10 spec examples, 12 corpus offenses, 12 edge configs covering chained assignments, heredocs, tabs and widths 0/4/7. Reproduces upstream's `display_column` NoMethodError on assignments in interpolations after a heredoc `__END__` line.",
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
        let (offenses, raised) = check_file(
            self,
            file.source,
            file.parse,
            file.nodes(),
            processed_lines_len(file),
        );
        for at in raised {
            raise_display_column_error(file, COP_NAME, at);
        }
        offenses
    }
}

/// The file's offenses, and the start of each assignment whose callback
/// raised (see the module docs), with `processed_source.lines` holding
/// `lines_len` lines.
fn check_file(
    cfg: &Config,
    source: &SourceFile,
    parse: &ParseResult<'_>,
    nodes: &super::nodes::NodeIndex<'_>,
    lines_len: usize,
) -> (Vec<Offense>, Vec<usize>) {
    let mut c = Checker {
        cfg,
        source,
        parse,
        lines_len,
        strings: None,
        parents: HashMap::new(),
        seen: HashSet::new(),
        offenses: vec![],
        raised: vec![],
    };
    // `visit_branch_node_enter`: every node the visitor's enter hooks see
    // (a leaf is neither a call nor an assignment).
    for (id, node) in nodes.iter() {
        if nodes.entered(id) {
            c.enter(node);
        }
    }
    (c.offenses, c.raised)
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
    /// `processed_source.lines.size` (see [`processed_lines_len`]).
    lines_len: usize,
    /// The file's string ranges, built on the first correction.
    strings: Option<StringRanges>,
    /// `node.parent` when it is `assignment?`: a right-hand side's range
    /// mapped to its assignment's start.
    parents: HashMap<(usize, usize), usize>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
    /// Starts of the assignments whose `display_column` raised.
    raised: Vec<usize>,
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
        let Ok(base) = checked_display_column(src, self.lines_len, leftmost) else {
            self.raised.push(start);
            return;
        };
        // `check_alignment([rhs], base + configured_indentation_width)`.
        if !begins_its_line(src, rb) {
            return;
        }
        let Ok(rhs_column) = checked_display_column(src, self.lines_len, rb) else {
            self.raised.push(start);
            return;
        };
        let delta = base as i64 + self.cfg.width - rhs_column as i64;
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

impl Checker<'_, '_> {
    fn enter(&mut self, node: &Node<'_>) {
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
        if let Some(a) = assignment(node) {
            self.check(node, &a);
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
        let (offenses, raised) = check_file(
            &cfg,
            &file,
            &parse,
            &crate::cops::nodes::NodeIndex::build(&parse.node()),
            usize::MAX,
        );
        assert!(raised.is_empty());
        let mut v: Vec<Found> = offenses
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

    /// The (1-based line, 0-based column) of each offense and each error.
    type Run = (Vec<(usize, usize)>, Vec<(u64, u64)>);

    /// [`Run`] through a real `FileContext`.
    fn run_file(src: &str) -> Run {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::{FileContext, NativeCop};
        use std::sync::atomic::{AtomicUsize, Ordering};
        static N: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-assignment-indentation-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = AssignmentIndentation
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let idx = source.line_index();
        let offenses = offenses.iter().map(|o| idx.line_col(o.begin)).collect();
        let errors = file
            .errors
            .borrow()
            .iter()
            .map(|e| {
                assert_eq!(e.cop, COP_NAME);
                assert_eq!(e.class, "NoMethodError");
                assert_eq!(e.message, "undefined method `[]' for nil");
                (e.line.unwrap(), e.column.unwrap())
            })
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        (offenses, errors)
    }

    // Expectations taken from upstream RuboCop 1.92.3.
    #[test]
    fn heredoc_data_marker_line_raises() {
        // Whether or not the right-hand side is indented.
        let src = "foo(<<~X)\n__END__\n#{a =\n  1}\n#{b =\n1}\nX\n";
        assert_eq!(run_file(src), (vec![], vec![(3, 2), (5, 2)]));
        // One line: never measured.
        assert_eq!(
            run_file("foo(<<~X)\n__END__\n#{a = 1}\nX\n"),
            (vec![], vec![])
        );
        // A base above the cut and a right-hand side below it.
        let src = "foo(<<~X)\n#{y = x[\"\n__END__\n\"] =\n  1}\nX\n";
        assert_eq!(run_file(src), (vec![], vec![(2, 6)]));
        // `&.` setters are not checked; chains raise at the inner assignment.
        let src = "foo(<<~X)\n__END__\n#{m&.n =\n9}\n#{a = b =\n  1}\nX\n";
        assert_eq!(run_file(src), (vec![], vec![(5, 6)]));
    }

    #[test]
    fn heredoc_data_marker_line_keeps_earlier_offenses() {
        let src = "foo(<<~X)\n#{a =\n1}\n__END__\n#{b =\n1}\nX\n";
        assert_eq!(run_file(src), (vec![(3, 0)], vec![(5, 2)]));
    }

    #[test]
    fn heredoc_data_marker_line_without_cut() {
        // Code after the heredoc: the last token is past `__END__`.
        let src = "foo(<<~X)\n__END__\n#{a =\n1}\nX\nbar\n";
        assert_eq!(run_file(src), (vec![(4, 0)], vec![]));
        // Not exactly `__END__`.
        let src = "foo(<<~X)\n__END__ \n#{a =\n1}\nX\n";
        assert_eq!(run_file(src), (vec![(4, 0)], vec![]));
    }
}
