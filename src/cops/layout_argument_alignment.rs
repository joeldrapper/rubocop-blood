//! `Layout/ArgumentAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `send`/`csend`. In Prism terms those are:
//!
//! * a `CallNode`, whose Parser arguments are its arguments plus a `&blk`
//!   block argument (a literal block is not an argument);
//! * the `(send recv :[] args...)` inside `a[i, j] += x` (and `||=`, `&&=`),
//!   whose selector is the brackets.
//!
//! `a[i, j] = x` (and its `masgn`/`for`/`rescue` targets) is `[]=`, which
//! the cop skips; `a.b += x` and friends wrap a send without arguments. A
//! keyword hash is a `hash` without braces (no `kwargs` in RuboCop's
//! builder) and its `pairs` leave out `**splat`s.
//!
//! The cop keeps the file's offenses: an argument inside an earlier offense
//! is reported without a correction, so sends are inspected in Parser's
//! pre-order (a send before its receiver and arguments).

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, display_column, is_space, line0};
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ArgumentAlignment";

const ALIGN_PARAMS_MSG: &str =
    "Align the arguments of a method call if they span more than one line.";
const FIXED_INDENT_MSG: &str = "Use one level of indentation for arguments following the first line of a multi-line method call.";

/// `RuboCop::Cop::Layout::HashAlignment::SEPARATOR_ALIGNMENT_STYLES`.
const SEPARATOR_ALIGNMENT_STYLES: [&str; 2] = ["EnforcedColonStyle", "EnforcedHashRocketStyle"];

pub struct ArgumentAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&ArgumentAlignment),
    notes: "0 diffs incl. edits: spec corpus (g01-g12) and all 10 corpus variants (1,091 offenses); also 5 repos x {with_fixed_indentation, + HashAlignment separator, + Width 4, tabs} (~139k offenses)",
};

#[derive(Debug)]
pub struct Settings {
    /// `EnforcedStyle: with_fixed_indentation`.
    fixed: bool,
    /// `with_first_argument_style? && enforce_hash_argument_with_separator?`:
    /// the cop checks nothing.
    incompatible: bool,
    /// `enforce_hash_argument_with_separator?`.
    separator: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

/// `enforce_hash_argument_with_separator?`: either style of an enabled
/// `Layout/HashAlignment` `include?('separator')` (a substring for a
/// string, an element for an array).
fn enforce_hash_argument_with_separator(config: &crate::config::Config) -> Result<bool, String> {
    let Some(ha) = config
        .for_cop("Layout/HashAlignment")
        .filter(|c| c.get("Enabled").is_some_and(|v| v.truthy()))
    else {
        return Ok(false);
    };
    for style in SEPARATOR_ALIGNMENT_STYLES {
        let hit = match ha.get(style) {
            None | Some(Value::Nil) => false,
            Some(Value::Str(s)) => s.contains("separator"),
            Some(Value::Array(a)) => a.iter().any(|v| v.ruby_eq(&Value::Str("separator".into()))),
            Some(other) => {
                return Err(format!(
                    "unsupported Layout/HashAlignment {style} {}",
                    other.to_s()
                ));
            }
        };
        if hit {
            return Ok(true);
        }
    }
    Ok(false)
}

impl super::NativeCop for ArgumentAlignment {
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
        let (fixed, first) = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "with_first_argument" => (false, true),
            Some(Value::Str(s)) if s == "with_fixed_indentation" => (true, false),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let separator = enforce_hash_argument_with_separator(config)?;
        let width = configured_indentation_width(cop_config, config)?;
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            fixed,
            incompatible: first && separator,
            separator,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.incompatible {
            return vec![];
        }
        let mut v = Checker {
            cfg: self,
            file,
            strings: StringRanges::new(&file.source.raw, file.parse),
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A Parser `send`/`csend`, as far as the cop looks at it.
struct Send<'pr> {
    name: &'pr [u8],
    /// Parser's arguments (a `&blk` last).
    args: Vec<Node<'pr>>,
    /// The start of `loc.selector` (`nil` for `l.(1)`).
    selector: Option<usize>,
    /// The start of `loc.begin` (the `(` of `l.(1)`).
    opening: Option<usize>,
    /// `loc.dot`.
    dot: bool,
    /// The start of `loc.expression`.
    start: usize,
}

/// `OPERATOR_METHODS` of rubocop-ast.
const OPERATOR_METHODS: [&[u8]; 29] = [
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~",
];

fn is_keyword_hash(node: &Node<'_>) -> bool {
    node.as_keyword_hash_node().is_some()
}

/// `hash_type?`: braced or not.
fn is_hash(node: &Node<'_>) -> bool {
    node.as_keyword_hash_node().is_some() || node.as_hash_node().is_some()
}

/// `HashNode#pairs`: the `pair` children (no `kwsplat`).
fn pairs<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let elements = if let Some(h) = node.as_keyword_hash_node() {
        h.elements()
    } else if let Some(h) = node.as_hash_node() {
        h.elements()
    } else {
        return vec![];
    };
    elements
        .iter()
        .filter(|e| e.as_assoc_node().is_some())
        .collect()
}

fn args_of<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
        args.push(b);
    }
    args
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

impl<'pr> Checker<'_, '_> {
    /// `on_send`.
    fn on_send(&mut self, send: &Send<'pr>) {
        if !multiple_arguments(&send.args) || send.name == b"[]=" || binary_operator_call(send) {
            return;
        }
        let items = self.flattened_arguments(&send.args);
        let Some(first) = items.first() else {
            return;
        };
        let base = self.base_column(send, first.0);
        self.check_alignment(&items, base);
    }

    /// `flattened_arguments`, as ranges.
    fn flattened_arguments(&self, args: &[Node<'pr>]) -> Vec<(usize, usize)> {
        let range = alignment_corrector::node_range;
        if self.cfg.fixed {
            // `arguments_with_last_arg_pairs`.
            let (last, rest) = args.split_last().expect("multiple_arguments");
            let mut items: Vec<(usize, usize)> = rest.iter().map(range).collect();
            if is_keyword_hash(last) {
                if self.cfg.separator {
                    return items;
                }
                items.extend(pairs(last).iter().map(range));
            } else {
                items.push(range(last));
            }
            items
        } else {
            // `arguments_or_first_arg_pairs`.
            let first = &args[0];
            if is_keyword_hash(first) {
                pairs(first).iter().map(range).collect()
            } else {
                args.iter().map(range).collect()
            }
        }
    }

    fn base_column(&self, send: &Send<'pr>, first: usize) -> i64 {
        let src = self.file.source;
        if self.cfg.fixed {
            // `target_method_lineno`, then the indentation of that line.
            let anchor = send.selector.or(send.opening).unwrap_or(send.start);
            let raw = &src.raw;
            let start = super::util::line_start_of(src, anchor);
            let indentation = raw[start..].iter().take_while(|&&b| is_space(b)).count();
            indentation as i64 + self.cfg.width
        } else {
            display_column(src, first) as i64
        }
    }

    /// `check_alignment` with `each_bad_alignment`.
    fn check_alignment(&mut self, items: &[(usize, usize)], base: i64) {
        let src = self.file.source;
        let mut prev_line: i64 = -1;
        for &(begin, end) in items {
            let line = line0(src, begin) as i64;
            if line > prev_line && begins_its_line(src, begin) {
                let delta = base - display_column(src, begin) as i64;
                if delta != 0 {
                    self.register(begin, end, delta);
                }
            }
            prev_line = line;
        }
    }

    fn register(&mut self, begin: usize, end: usize, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| begin >= o.begin && end <= o.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let (edits, corrector) = if within_earlier {
            (vec![], None)
        } else {
            let src = &self.file.source.raw;
            let edits = alignment_corrector::correct(
                src,
                &self.strings,
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(src, |c| {
                alignment_corrector::correct_into(
                    c,
                    src,
                    &self.strings,
                    begin,
                    end,
                    delta,
                    false,
                    self.cfg.indentation,
                )
            });
            (edits, corrector)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if self.cfg.fixed {
                FIXED_INDENT_MSG
            } else {
                ALIGN_PARAMS_MSG
            }
            .to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

/// `multiple_arguments?`.
fn multiple_arguments(args: &[Node<'_>]) -> bool {
    if args.len() >= 2 {
        return true;
    }
    args.first()
        .is_some_and(|a| is_hash(a) && pairs(a).len() >= 2)
}

/// `binary_operator_call?`: `binary_operation? && !method?(:[]) && !loc.dot`.
fn binary_operator_call(send: &Send<'_>) -> bool {
    let Some(selector) = send.selector else {
        return false;
    };
    OPERATOR_METHODS.contains(&send.name)
        && selector != send.start
        && send.name != b"[]"
        && !send.dot
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.on_send(&Send {
            name: node.name().as_slice(),
            args: args_of(node.arguments(), node.block()),
            selector: node.message_loc().map(|l| l.start() as usize),
            opening: node.opening_loc().map(|l| l.start() as usize),
            dot: node.call_operator_loc().is_some(),
            start: node.location().start() as usize,
        });
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.on_send(&index_send(
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.block(),
            node.location().start() as usize,
        ));
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.on_send(&index_send(
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.block(),
            node.location().start() as usize,
        ));
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.on_send(&index_send(
            node.call_operator_loc(),
            node.opening_loc(),
            node.arguments(),
            node.block(),
            node.location().start() as usize,
        ));
        ruby_prism::visit_index_and_write_node(self, node);
    }
}

/// The `(send recv :[] args...)` of an index operator-assignment.
fn index_send<'pr>(
    dot: Option<Location<'pr>>,
    opening: Location<'pr>,
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
    start: usize,
) -> Send<'pr> {
    Send {
        name: b"[]",
        args: args_of(arguments, block.map(|b| b.as_node())),
        selector: Some(opening.start() as usize),
        opening: Some(opening.start() as usize),
        dot: dot.is_some(),
        start,
    }
}
