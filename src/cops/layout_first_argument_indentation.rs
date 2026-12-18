//! `Layout/FirstArgumentIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `send`, `csend` and `super` with arguments (a `&blk`
//! counts). In Prism terms those are `CallNode`s (except the `=~` inside a
//! `MatchWriteNode`, a `match_with_lvasgn` in Parser) and `SuperNode`s;
//! the index sends of `a[i] += x` are bare operators the cop skips.
//!
//! The cop looks at a call's Parser parent (`special_inner_call_indentation?`,
//! `base_range`) and climbs receiver chains (`find_top_level_send`). Prism
//! wraps arguments in an `ArgumentsNode` and puts a call's literal block
//! inside the call, so each call records, for the calls among its receiver
//! and arguments, what their Parser parent is; a call with a literal block
//! has the `block` as its Parser parent. Only these parents matter:
//!
//! * a `send`/`csend` the call is an argument of (also the `[]` send of an
//!   index operator-assignment);
//! * a `send` the call is the receiver of, through a dot (the chain);
//! * a `splat`/`kwsplat`.
//!
//! Every other parent (receivers of op-assignments and `mlhs` targets
//! included) gives the same answers as no parent at all.
//!
//! Offenses are kept per file: a first argument inside an earlier offense is
//! reported as `Bad indentation of the first argument.` without a
//! correction, so calls are inspected in Parser's pre-order.

use super::util::ParserEq;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, display_column, line0, send_range};
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, SuperNode};
use std::collections::{HashMap, HashSet};
use std::os::unix::ffi::OsStrExt;

pub const COP_NAME: &str = "Layout/FirstArgumentIndentation";

const MSG: &str = "Indent the first argument one step more than ";
const BAD_MSG: &str = "Bad indentation of the first argument.";

/// `RuboCop::Cop::Layout::HashAlignment::SEPARATOR_ALIGNMENT_STYLES`.
const SEPARATOR_ALIGNMENT_STYLES: [&str; 2] = ["EnforcedColonStyle", "EnforcedHashRocketStyle"];

/// `OPERATOR_METHODS` of rubocop-ast.
const OPERATOR_METHODS: [&[u8]; 30] = [
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

pub struct FirstArgumentIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstArgumentIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g26, 91 offenses), spec corpus also at Ruby 3.4 (Prism), 20 style/config edge variants x Ruby 2.7/3.3/3.4/3.4+parser_whitequark incl. `it`-block `==` climbs, plain/-a/-A, and all 10 corpus variants (334 offenses), plain/-a/-A; `find_top_level_send` `==` via util::ParserEq",
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Consistent,
    ConsistentRelativeToReceiver,
    SpecialForInnerMethodCall,
    SpecialForInnerMethodCallInParentheses,
}

#[derive(Debug)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `enforce_first_argument_with_fixed_indentation?`.
    fixed: bool,
    /// `enable_layout_first_method_argument_line_break?`.
    line_break: bool,
    /// `enforce_hash_argument_with_separator?` (only read when `fixed`).
    separator: bool,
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
/// `Layout/HashAlignment` `include?('separator')`.
fn enforce_hash_argument_with_separator(config: &crate::config::Config) -> Result<bool, String> {
    if !config.cop_enabled_in_config("Layout/HashAlignment") {
        return Ok(false);
    }
    let ha = config.for_cop_owned("Layout/HashAlignment");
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

impl super::NativeCop for FirstArgumentIndentation {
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
        let style = match cop_config.str("EnforcedStyle") {
            Some("consistent") => Style::Consistent,
            Some("consistent_relative_to_receiver") => Style::ConsistentRelativeToReceiver,
            Some("special_for_inner_method_call") => Style::SpecialForInnerMethodCall,
            Some("special_for_inner_method_call_in_parentheses") => {
                Style::SpecialForInnerMethodCallInParentheses
            }
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // `config.for_enabled_cop('Layout/ArgumentAlignment')['EnforcedStyle']`.
        let fixed = config.cop_enabled_in_config("Layout/ArgumentAlignment")
            && config
                .for_cop_owned("Layout/ArgumentAlignment")
                .str("EnforcedStyle")
                == Some("with_fixed_indentation");
        let line_break = config.cop_enabled_in_config("Layout/FirstMethodArgumentLineBreak");
        let separator = if fixed && line_break {
            enforce_hash_argument_with_separator(config)?
        } else {
            false
        };
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            style,
            width,
            fixed,
            line_break,
            separator,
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
        // `on_send` returns early for every node.
        if self.fixed && !self.line_break {
            return vec![];
        }
        let src = file.source;
        let enc = src.encoding();
        // `comment_lines`: comments that begin their line, by line.
        let comment_lines = file
            .parse
            .comments()
            .filter_map(|c| {
                let b = c.location().start() as usize;
                begins_its_line(src, b).then(|| line0(src, b))
            })
            .collect();
        let mut v = Checker {
            cfg: self,
            file,
            strings: StringRanges::new(&src.raw, file.parse),
            comment_lines,
            parents: HashMap::new(),
            offenses: vec![],
            seen: HashSet::new(),
            eq: ParserEq {
                src: &src.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
                legacy_static_regexp: file.config.parser_engine() == "parser_whitequark"
                    && file.config.target_ruby_version() < 3.3,
                it_blocks: super::util::parser_it_blocks(file.config),
                // Only `eql?`/`hash` see the stale heredoc hash; this is `==`.
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: file.config.target_ruby_version() >= 2.7,
            },
        };
        use super::nodes::Kind;
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::SplatNode,
            Kind::AssocSplatNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
        ]) {
            // `match_with_lvasgn`: its `=~` is not a send (its receiver and
            // arguments still are visited).
            if nodes.kind(id) == Kind::CallNode
                && nodes
                    .parent(id)
                    .is_some_and(|p| nodes.kind(p) == Kind::MatchWriteNode)
            {
                continue;
            }
            v.on_node(nodes.node(id));
        }
        v.offenses
    }
}

/// A call's Parser parent, as far as the cop asks about it.
#[derive(Clone, Copy, Debug)]
enum Parent {
    Other,
    /// A `send` (`send_type`) or `csend`.
    Send {
        send_type: bool,
        /// `method?(:[]=)`.
        aset: bool,
        /// `parenthesized?`.
        parenthesized: bool,
        start: usize,
    },
    /// A `splat` or `kwsplat`, starting at `start`.
    Splat {
        start: usize,
    },
}

/// `find_top_level_send`'s result.
#[derive(Clone, Copy, Debug)]
struct Top {
    /// Whether it is the send itself.
    is_self: bool,
    /// `inner_call?(top_level_send)`.
    inner: bool,
    /// `begins_its_line?(top_level_send.loc.end)` (false without one).
    closing_begins_line: bool,
    /// The send's Parser range.
    begin: usize,
    end: usize,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    parent: Parent,
    /// The receiver of a `send` with a dot: that send's top-level send.
    climb: Option<Top>,
}

/// A Parser `send`/`csend`/`super` the cop checks.
struct Dispatch<'pr> {
    start: usize,
    /// Parser's arguments (a `&blk` last).
    args: Vec<Node<'pr>>,
    /// `None` for `super`.
    call: Option<CallFacts<'pr>>,
    parent: Parent,
    top: Top,
}

struct CallFacts<'pr> {
    name: &'pr [u8],
    /// `dot?`: the call operator is `.`.
    dot: bool,
    /// `setter_method?`.
    setter: bool,
    /// `loc.selector`, else `loc.begin`.
    selector_or_begin: usize,
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    comment_lines: HashSet<usize>,
    /// Parser parents of calls not visited yet, by their Prism range.
    parents: HashMap<(usize, usize), Entry>,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// Parser's structural node `==`.
    eq: ParserEq<'a>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    alignment_corrector::node_range(node)
}

/// Whether the node is one a call's Parser parent is recorded for.
fn is_dispatch(node: &Node<'_>) -> bool {
    node.as_call_node().is_some() || node.as_super_node().is_some()
}

/// Ruby's `String#strip`: whitespace and NUL at both ends.
fn ruby_strip(s: &str) -> &str {
    s.trim_matches(|c: char| matches!(c, '\0' | ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
}

/// RuboCop's `String#blank?`: `empty? || lstrip.empty?`.
fn blank(s: &str) -> bool {
    s.chars()
        .all(|c| matches!(c, '\0' | ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
}

/// `line =~ /\S/`.
fn first_non_space(s: &str) -> usize {
    s.chars()
        .take_while(|c| matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
        .count()
}

fn closing_paren(loc: Option<ruby_prism::Location<'_>>) -> Option<usize> {
    loc.filter(|l| l.as_slice() == b")")
        .map(|l| l.start() as usize)
}

impl<'pr> Checker<'_, '_> {
    /// The recorded Parser parent of a call; a call with a literal block
    /// has the `block` as its parent.
    fn take_entry(&mut self, start: usize, end: usize, has_block: bool) -> Entry {
        let e = self.parents.remove(&(start, end));
        match e {
            Some(e) if !has_block => e,
            _ => Entry {
                parent: Parent::Other,
                climb: None,
            },
        }
    }

    fn own_top(&self, parent: Parent, begin: usize, end: usize, closing: Option<usize>) -> Top {
        Top {
            is_self: true,
            inner: matches!(
                parent,
                Parent::Send {
                    send_type: true,
                    parenthesized: true,
                    ..
                }
            ),
            closing_begins_line: closing.is_some_and(|c| begins_its_line(self.file.source, c)),
            begin,
            end,
        }
    }

    /// `on_send`.
    fn on_send(&mut self, d: &Dispatch<'pr>) {
        let src = self.file.source;
        // `should_check?`
        if d.args.is_empty() {
            return;
        }
        if let Some(c) = &d.call
            && ((OPERATOR_METHODS.contains(&c.name) && !c.dot) || c.setter)
        {
            return;
        }
        let first = &d.args[0];
        let (fb, fe) = range(first);
        if line0(src, d.start) == line0(src, fb) {
            return;
        }
        if self.cfg.fixed && (!self.cfg.line_break || self.conflicts_with_fixed_indentation(d)) {
            return;
        }
        let indent = self.base_indentation(d) as i64 + self.cfg.width;
        // `check_alignment([node.first_argument], indent)`.
        if !begins_its_line(src, fb) {
            return;
        }
        let delta = indent - display_column(src, fb) as i64;
        if delta == 0 {
            return;
        }
        if !self.seen.insert((fb, fe)) {
            return;
        }
        let within_earlier = self.offenses.iter().any(|o| fb >= o.begin && fe <= o.end);
        let (message, (edits, corrector)) = if within_earlier {
            (BAD_MSG.to_string(), (vec![], None))
        } else {
            (self.message(d), self.autocorrect(d, delta))
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: fb,
            end: fe,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }

    /// `autocorrect`: the edits and, for native correction, the corrector.
    fn autocorrect(
        &self,
        d: &Dispatch<'pr>,
        delta: i64,
    ) -> (
        Vec<crate::offense::Edit>,
        Option<crate::corrector::Corrector>,
    ) {
        let (b, e) = if self.should_correct_entire_chain(d, delta) {
            (d.top.begin, d.top.end)
        } else if self.hash_elements_aligned_by_argument_alignment(d) {
            let h = d.args[0].as_keyword_hash_node().expect("unbraced hash");
            range(&h.elements().iter().next().expect("hash element"))
        } else {
            range(&d.args[0])
        };
        let src = &self.file.source.raw;
        let ind = self.cfg.indentation;
        let edits = alignment_corrector::correct(src, &self.strings, b, e, delta, false, ind);
        let corrector = alignment_corrector::corrector(src, |c| {
            alignment_corrector::correct_into(c, src, &self.strings, b, e, delta, false, ind)
        });
        (edits, corrector)
    }

    fn should_correct_entire_chain(&self, d: &Dispatch<'pr>, delta: i64) -> bool {
        if self.cfg.style != Style::SpecialForInnerMethodCallInParentheses {
            return false;
        }
        if !d.top.inner {
            return false;
        }
        if display_column(self.file.source, d.start) as i64 >= delta.abs() {
            return false;
        }
        if delta > 0 {
            return false;
        }
        if !d.top.is_self {
            return true;
        }
        d.top.closing_begins_line
    }

    /// `hash_elements_aligned_by_argument_alignment?(node.first_argument)`.
    fn hash_elements_aligned_by_argument_alignment(&self, d: &Dispatch<'pr>) -> bool {
        if d.args[0].as_keyword_hash_node().is_none() {
            return false;
        }
        if !self.cfg.fixed {
            return false;
        }
        argument_alignment_applies(d) && !self.cfg.separator
    }

    fn message(&self, d: &Dispatch<'pr>) -> String {
        let src = self.file.source;
        let (b, e) = self.base_range(d);
        let source = src.text(b, e);
        let text = ruby_strip(&source);
        let base = if !text.contains('\n') && self.special_inner_call_indentation(d) {
            format!("`{text}`")
        } else if comment_line(text.rsplit('\n').next().unwrap_or("")) {
            "the start of the previous line (not counting the comment)".to_string()
        } else {
            "the start of the previous line".to_string()
        };
        format!("{MSG}{base}.")
    }

    fn base_indentation(&self, d: &Dispatch<'pr>) -> usize {
        if self.special_inner_call_indentation(d) {
            let (b, e) = self.base_range(d);
            self.column_of(b, e)
        } else {
            let first = range(&d.args[0]).0;
            let l = line0(self.file.source, first);
            self.previous_code_line_indentation(l)
        }
    }

    fn special_inner_call_indentation(&self, d: &Dispatch<'pr>) -> bool {
        match self.cfg.style {
            Style::Consistent => return false,
            Style::ConsistentRelativeToReceiver => return true,
            _ => {}
        }
        let Parent::Send {
            send_type: true,
            aset: false,
            parenthesized,
            start,
        } = d.parent
        else {
            return false;
        };
        if !parenthesized && self.cfg.style == Style::SpecialForInnerMethodCallInParentheses {
            return false;
        }
        d.start > start
    }

    fn base_range(&self, d: &Dispatch<'pr>) -> (usize, usize) {
        let start = match d.parent {
            Parent::Splat { start } => start,
            _ => d.start,
        };
        (start, range(&d.args[0]).0)
    }

    /// `column_of(range)`.
    fn column_of(&self, b: usize, e: usize) -> usize {
        let src = self.file.source;
        let source = src.text(b, e);
        let text = ruby_strip(&source);
        if text.contains('\n') {
            let n = text.matches('\n').count();
            self.code_line_indentation_at_or_before(line0(src, b) + n)
        } else {
            display_column(src, b)
        }
    }

    /// `previous_code_line(l + 1) =~ /\S/` for the 0-based line `l`.
    fn previous_code_line_indentation(&self, l: usize) -> usize {
        self.code_line_indentation_at_or_before(l - 1)
    }

    /// The `/\S/` index of the first line at or before the 0-based `l` that
    /// is neither blank nor begins with a comment.
    fn code_line_indentation_at_or_before(&self, mut l: usize) -> usize {
        let src = self.file.source;
        loop {
            let line = src.line_text(l);
            if !blank(&line) && !self.comment_lines.contains(&l) {
                return first_non_space(&line);
            }
            l -= 1;
        }
    }

    fn conflicts_with_fixed_indentation(&self, d: &Dispatch<'pr>) -> bool {
        if !self.special_inner_call_indentation(d) {
            return false;
        }
        if !argument_alignment_applies(d) {
            return false;
        }
        let c = d.call.as_ref().expect("a call");
        let src = self.file.source;
        let method_line = first_non_space(&src.line_text(line0(src, c.selector_or_begin)));
        self.base_indentation(d) != method_line
    }

    /// Records `parent` as the Parser parent of the calls among `arguments`.
    fn record_arguments(
        &mut self,
        parent: Parent,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    ) {
        if let Some(args) = arguments {
            for a in args.arguments().iter().filter(is_dispatch) {
                self.parents.insert(
                    range(&a),
                    Entry {
                        parent,
                        climb: None,
                    },
                );
            }
        }
    }

    fn index_write_args(
        &mut self,
        start: usize,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    ) {
        let parent = Parent::Send {
            send_type: true,
            aset: false,
            parenthesized: false,
            start,
        };
        self.record_arguments(parent, arguments);
    }
}

/// `comment_line?(line)`: `/^\s*#/`.
fn comment_line(line: &str) -> bool {
    line.trim_start_matches([' ', '\t', '\n', '\x0b', '\x0c', '\r'])
        .starts_with('#')
}

/// `argument_alignment_applies?(node)`.
fn argument_alignment_applies(d: &Dispatch<'_>) -> bool {
    let Some(c) = &d.call else {
        return false;
    };
    if c.name == b"[]=" {
        return false;
    }
    if d.args.len() >= 2 {
        return true;
    }
    let elements = if let Some(h) = d.args[0].as_keyword_hash_node() {
        h.elements()
    } else if let Some(h) = d.args[0].as_hash_node() {
        h.elements()
    } else {
        return false;
    };
    elements
        .iter()
        .filter(|e| e.as_assoc_node().is_some())
        .count()
        >= 2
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

/// `setter_method?`: an attribute or index assignment (`a.b = 1`,
/// `a[1] = 2`), which has an `=` operator in Parser; `a.[]=(1, 2)` has none.
fn setter(node: &CallNode<'_>) -> bool {
    let name = node.name().as_slice();
    if !name.ends_with(b"=") || matches!(name, b"==" | b"!=" | b"===" | b"<=" | b">=") {
        return false;
    }
    node.message_loc().is_none_or(|m| m.as_slice() != name)
}

/// Parser's range of a `super` (without its literal block).
fn super_range(node: &SuperNode<'_>) -> (usize, usize) {
    let start = node.location().start() as usize;
    let mut end = node.keyword_loc().end() as usize;
    if let Some(a) = node.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(b) = node
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        end = end.max(b.location().end() as usize);
    }
    if let Some(r) = node.rparen_loc() {
        end = end.max(r.end() as usize);
    }
    (start, end)
}

impl Checker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            let (start, end) = range(&node.as_node());
            let has_block = node.block().is_some_and(|b| b.as_block_node().is_some());
            let entry = self.take_entry(start, end, has_block);
            let (sb, se) = send_range(node);
            let closing = closing_paren(node.closing_loc());
            let top = entry
                .climb
                .map(|t| Top {
                    is_self: false,
                    ..t
                })
                .unwrap_or_else(|| self.own_top(entry.parent, sb, se, closing));
            let call_operator = node.call_operator_loc();
            let name = node.name().as_slice();
            let d = Dispatch {
                start,
                args: args_of(node.arguments(), node.block()),
                call: Some(CallFacts {
                    name,
                    dot: call_operator.as_ref().is_some_and(|l| l.as_slice() == b"."),
                    setter: setter(node),
                    selector_or_begin: node
                        .message_loc()
                        .or(node.opening_loc())
                        .map_or(start, |l| l.start() as usize),
                }),
                parent: entry.parent,
                top,
            };
            self.on_send(&d);
            let send_type = !node.is_safe_navigation();
            let parent = Parent::Send {
                send_type,
                aset: name == b"[]=",
                parenthesized: closing.is_some(),
                start,
            };
            let climb = (send_type && call_operator.is_some()).then_some(top);
            if let Some(r) = node.receiver().filter(is_dispatch) {
                self.parents.insert(range(&r), Entry { parent, climb });
            }
            self.record_arguments(parent, node.arguments());
            // `find_top_level_send` tests `parent.receiver == top_level_send`,
            // Parser's structural `==`: an argument equal to the receiver climbs
            // too.
            if let (Some(_), Some(r), Some(args)) = (climb, node.receiver(), node.arguments()) {
                let mut receiver_sexp = None;
                for a in args.arguments().iter().filter(is_dispatch) {
                    let rs = receiver_sexp.get_or_insert_with(|| self.eq.sexp(&r));
                    if self.eq.sexp(&a) == *rs {
                        self.parents.insert(range(&a), Entry { parent, climb });
                    }
                }
            }
        } else if let Some(node) = node.as_super_node() {
            let node = &node;
            let (start, end) = range(&node.as_node());
            let has_block = node.block().is_some_and(|b| b.as_block_node().is_some());
            let entry = self.take_entry(start, end, has_block);
            let (sb, se) = super_range(node);
            let closing = closing_paren(node.rparen_loc());
            let top = entry
                .climb
                .map(|t| Top {
                    is_self: false,
                    ..t
                })
                .unwrap_or_else(|| self.own_top(entry.parent, sb, se, closing));
            let d = Dispatch {
                start,
                args: args_of(node.arguments(), node.block()),
                call: None,
                parent: entry.parent,
                top,
            };
            self.on_send(&d);
        } else if let Some(node) = node.as_splat_node() {
            let node = &node;
            if let Some(e) = node.expression().filter(is_dispatch) {
                let start = node.location().start() as usize;
                self.parents.insert(
                    range(&e),
                    Entry {
                        parent: Parent::Splat { start },
                        climb: None,
                    },
                );
            }
        } else if let Some(node) = node.as_assoc_splat_node() {
            let node = &node;
            if let Some(e) = node.value().filter(is_dispatch) {
                let start = node.location().start() as usize;
                self.parents.insert(
                    range(&e),
                    Entry {
                        parent: Parent::Splat { start },
                        climb: None,
                    },
                );
            }
        } else if let Some(node) = node.as_index_operator_write_node() {
            let node = &node;
            self.index_write_args(node.location().start() as usize, node.arguments());
        } else if let Some(node) = node.as_index_or_write_node() {
            let node = &node;
            self.index_write_args(node.location().start() as usize, node.arguments());
        } else if let Some(node) = node.as_index_and_write_node() {
            let node = &node;
            self.index_write_args(node.location().start() as usize, node.arguments());
        }
    }
}
