//! `Layout/FirstHashElementIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineElementIndentation`,
//! `Alignment`, `HashAlignmentStyles::SeparatorAlignment`,
//! `AlignmentCorrector`) checks the first pair and the closing brace of
//! every braced hash whose first pair is not on the brace's line:
//!
//! * `on_send`/`on_csend`, unless an enabled `Layout/ArgumentAlignment` is
//!   `with_fixed_indentation`: every braced hash among the call's Parser
//!   arguments and their descendants (not looking inside a Parser `send`)
//!   whose `{` is on the line of the call's `(` is checked against that
//!   parenthesis, then ignored;
//! * `on_hash`: every other braced hash, without a parenthesis.
//!
//! Only Prism `CallNode`s opened by `(` have a Parser `loc.begin` and
//! arguments (`a[i]` is an index `send` without one). The pair correction
//! moves the pair's lines, leaving strings inside the pair alone; the right
//! brace and a pair's first line alone (when its value starts on a later
//! line) are ranges, for which upstream leaves alone anything inside *any*
//! string of the file (`source_string_ranges`).
//!
//! The `MultilineElementIndentation` section below is self-contained, for
//! `Layout/FirstArrayElementIndentation` to share once it moves to
//! `src/cops/util/`.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, column, is_space, line0, line_end_of, line_start_of};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, HashNode, Location, Node, ParseResult, Visit};
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/FirstHashElementIndentation";

pub struct FirstHashElementIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Porting,
    native: Some(&FirstHashElementIndentation),
    notes: "",
};

// ===========================================================================
// MultilineElementIndentation (upstream mixin), self-contained
// ===========================================================================

/// `EnforcedStyle`, with `brace_alignment_style` (`align_braces` here,
/// `align_brackets` for arrays) as `AlignBrackets`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    SpecialInsideParentheses,
    Consistent,
    AlignBrackets,
}

/// The literal kind a cop checks (`each_argument_node(node, type)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Literal {
    Hash,
    Array,
}

impl Literal {
    fn matches(self, node: &Node<'_>) -> bool {
        match self {
            Literal::Hash => node.as_hash_node().is_some(),
            Literal::Array => node.as_array_node().is_some(),
        }
    }
}

/// What the expected column is measured from (`indent_base`'s type).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndentBase {
    LeftBraceOrBracket,
    FirstColumnAfterLeftParenthesis,
    ParentHashKey,
    StartOfLine,
}

/// The `pair` a literal is the key or value of, as `indent_base` reads it.
#[derive(Clone, Copy, Debug)]
pub struct ParentPair {
    /// `pair.loc.column`.
    column: i64,
    /// `key_and_value_begin_on_same_line?(pair)`.
    key_and_value_same_line: bool,
    /// `right_sibling_begins_on_subsequent_line?(pair)`.
    right_sibling_on_later_line: bool,
}

/// Every literal of `kind` that is a pair's key or value, by its start,
/// with that pair (Prism `AssocNode`s live only in hash elements).
pub fn parent_pairs(src: &SourceFile, parse: &ParseResult<'_>, kind: Literal) -> HashMap<usize, ParentPair> {
    let mut v = ParentPairs {
        src,
        kind,
        map: HashMap::new(),
    };
    v.visit(&parse.node());
    v.map
}

struct ParentPairs<'s> {
    src: &'s SourceFile,
    kind: Literal,
    map: HashMap<usize, ParentPair>,
}

impl ParentPairs<'_> {
    fn elements(&mut self, elements: &ruby_prism::NodeList<'_>) {
        let elems: Vec<Node<'_>> = elements.iter().collect();
        for (i, e) in elems.iter().enumerate() {
            let Some(pair) = e.as_assoc_node() else {
                continue;
            };
            let (key, value) = (pair.key(), pair.value());
            let candidates = [&key, &value];
            if !candidates.iter().any(|n| self.kind.matches(n)) {
                continue;
            }
            let src = self.src;
            let loc = pair.location();
            let last_line = line0(src, loc.end() as usize);
            let info = ParentPair {
                column: column(src, loc.start() as usize) as i64,
                key_and_value_same_line: line0(src, key.location().start() as usize)
                    == line0(src, value.location().start() as usize),
                right_sibling_on_later_line: elems
                    .get(i + 1)
                    .is_some_and(|n| last_line < line0(src, n.location().start() as usize)),
            };
            for n in candidates {
                if self.kind.matches(n) {
                    self.map.insert(n.location().start() as usize, info);
                }
            }
        }
    }
}

impl<'pr> Visit<'pr> for ParentPairs<'_> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        self.elements(&node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.elements(&node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }
}

/// `each_argument_node(node, type)`: the `(` of a call with a Parser
/// `loc.begin`, and the literals of `kind` among its arguments and their
/// descendants (`on_node(type, arg, :send)`, in Parser pre-order) whose
/// opening is on the parenthesis's line. The caller checks each one unless
/// it is ignored, then ignores it.
pub fn each_argument_node<'pr>(
    src: &SourceFile,
    call: &CallNode<'pr>,
    kind: Literal,
) -> Option<(usize, Vec<Node<'pr>>)> {
    let open = call.opening_loc().filter(|l| l.as_slice() == b"(")?;
    let paren = open.start() as usize;
    let mut walker = ArgumentWalker {
        kind,
        found: vec![],
    };
    if let Some(args) = call.arguments() {
        for a in args.arguments().iter() {
            walker.visit(&a);
        }
    }
    if let Some(b) = call.block().filter(|b| b.as_block_argument_node().is_some()) {
        walker.visit(&b);
    }
    let paren_line = line0(src, paren);
    let found = walker
        .found
        .into_iter()
        .filter(|n| opening(n).is_some_and(|o| line0(src, o) == paren_line))
        .collect();
    Some((paren, found))
}

/// The start of a literal's `loc.begin`, if it has one.
fn opening(node: &Node<'_>) -> Option<usize> {
    if let Some(h) = node.as_hash_node() {
        return Some(h.opening_loc().start() as usize);
    }
    node.as_array_node()
        .and_then(|a| a.opening_loc())
        .map(|l| l.start() as usize)
}

/// `on_node(type, sexp, :send)` over Prism: a Parser `send` (a call
/// without `&.`, and the call inside `a.b += 1` and friends or a multiple
/// assignment target) is not looked into, but a literal block around it
/// is; `match_with_lvasgn` is not a `send`.
struct ArgumentWalker<'pr> {
    kind: Literal,
    found: Vec<Node<'pr>>,
}

impl<'pr> Visit<'pr> for ArgumentWalker<'pr> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        if self.kind == Literal::Hash {
            self.found.push(node.as_node());
        }
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        if self.kind == Literal::Array {
            self.found.push(node.as_node());
        }
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_node(self, node);
        }
        // `(block (send ...) args body)`: the block's parameters and body.
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.visit_block_node(&b);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_operator_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_and_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_call_or_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_operator_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_and_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if node.is_safe_navigation() {
            return ruby_prism::visit_index_or_write_node(self, node);
        }
        self.visit(&node.value());
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        if node.is_safe_navigation() {
            ruby_prism::visit_call_target_node(self, node);
        }
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        if node.is_safe_navigation() {
            ruby_prism::visit_index_target_node(self, node);
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `(match_with_lvasgn regexp value)`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            for n in a.arguments().iter() {
                self.visit(&n);
            }
        }
    }
}

/// `left_brace.source_line =~ /\S/`.
fn start_of_line_column(src: &SourceFile, byte: usize) -> i64 {
    let start = line_start_of(src, byte);
    src.raw[start..].iter().take_while(|&&b| is_space(b)).count() as i64
}

/// `indent_base(left_brace, first, left_parenthesis)`; `has_first` is
/// `!first.nil?` (the parent check then always finds the literal itself).
pub fn indent_base(
    src: &SourceFile,
    style: Style,
    left_brace: usize,
    has_first: bool,
    parent: Option<&ParentPair>,
    left_paren: Option<usize>,
) -> (i64, IndentBase) {
    if style == Style::AlignBrackets {
        return (column(src, left_brace) as i64, IndentBase::LeftBraceOrBracket);
    }
    if let Some(pair) = parent.filter(|_| has_first)
        && pair.key_and_value_same_line
        && pair.right_sibling_on_later_line
    {
        return (pair.column, IndentBase::ParentHashKey);
    }
    if let Some(p) = left_paren
        && style == Style::SpecialInsideParentheses
    {
        return (
            column(src, p) as i64 + 1,
            IndentBase::FirstColumnAfterLeftParenthesis,
        );
    }
    (start_of_line_column(src, left_brace), IndentBase::StartOfLine)
}

/// `check_first`: the column delta for the first element starting at
/// `first` (no offense when 0) and the base it was measured from.
#[allow(clippy::too_many_arguments)]
pub fn check_first(
    src: &SourceFile,
    style: Style,
    width: i64,
    first: usize,
    left_brace: usize,
    parent: Option<&ParentPair>,
    left_paren: Option<usize>,
    offset: i64,
) -> (i64, IndentBase) {
    let actual = column(src, first) as i64;
    let (base, ty) = indent_base(src, style, left_brace, true, parent, left_paren);
    (base + width + offset - actual, ty)
}

// ===========================================================================
// The cop
// ===========================================================================

#[derive(Debug)]
pub struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `enforce_first_argument_with_fixed_indentation?`.
    fixed_arguments: bool,
    /// `Layout/HashAlignment` `EnforcedColonStyle == 'separator'`.
    colon_separator: bool,
    /// `Layout/HashAlignment` `EnforcedHashRocketStyle == 'separator'`.
    rocket_separator: bool,
    indentation: Indentation,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(cop_config: &CopConfig, config: &Config) -> Result<i64, String> {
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

fn is_str(v: Option<&Value>, s: &str) -> bool {
    matches!(v, Some(Value::Str(x)) if x == s)
}

impl super::NativeCop for FirstHashElementIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "special_inside_parentheses" => {
                Style::SpecialInsideParentheses
            }
            Some(Value::Str(s)) if s == "consistent" => Style::Consistent,
            Some(Value::Str(s)) if s == "align_braces" => Style::AlignBrackets,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // `config.for_enabled_cop('Layout/ArgumentAlignment')['EnforcedStyle']`.
        let fixed_arguments = config.cop_enabled_in_config("Layout/ArgumentAlignment")
            && is_str(
                config
                    .for_cop("Layout/ArgumentAlignment")
                    .and_then(|c| c.get("EnforcedStyle")),
                "with_fixed_indentation",
            );
        let ha = config.for_cop("Layout/HashAlignment");
        let separator = |key: &str| is_str(ha.and_then(|c| c.get(key)), "separator");
        let using_tabs = is_str(
            config
                .for_cop("Layout/IndentationStyle")
                .and_then(|c| c.get("EnforcedStyle")),
            "tabs",
        );
        Ok(Box::new(Settings {
            style,
            width,
            fixed_arguments,
            colon_separator: separator("EnforcedColonStyle"),
            rocket_separator: separator("EnforcedHashRocketStyle"),
            // Tab correction is never asked for, so its width is unused.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            parents: parent_pairs(file.source, file.parse, Literal::Hash),
            strings: StringRanges::new(&file.source.raw, file.parse),
            all_strings: OnceCell::new(),
            ignored: HashSet::new(),
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    parents: HashMap<usize, ParentPair>,
    strings: StringRanges,
    /// `source_string_ranges`, for corrections of ranges.
    all_strings: OnceCell<Vec<(usize, usize)>>,
    /// `ignored_nodes` (hash starts).
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

/// One `pair` as the cop reads it.
struct Pair {
    begin: usize,
    end: usize,
    key_begin: usize,
    /// The key's Parser range end (a label's colon is not part of it).
    key_end: usize,
    value_begin: usize,
    /// `loc.operator.is?('=>')`.
    hash_rocket: bool,
}

fn pair_of(node: &Node<'_>) -> Option<Pair> {
    let a = node.as_assoc_node()?;
    let loc = a.location();
    let key = a.key().location();
    let hash_rocket = a.operator_loc().is_some_and(|o| o.as_slice() == b"=>");
    let mut key_end = key.end() as usize;
    // `a: 1` and `"a": 1`: Prism's key holds the colon, Parser's does not.
    if !hash_rocket && key_end > key.start() as usize {
        key_end -= 1;
    }
    Some(Pair {
        begin: loc.start() as usize,
        end: loc.end() as usize,
        key_begin: key.start() as usize,
        key_end,
        value_begin: a.value().location().start() as usize,
        hash_rocket,
    })
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

impl<'pr> Checker<'_, '_> {
    fn src(&self) -> &SourceFile {
        self.file.source
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.src(), byte)
    }

    /// `on_send`.
    fn on_send(&mut self, call: &CallNode<'pr>) {
        if self.cfg.fixed_arguments {
            return;
        }
        let Some((paren, hashes)) = each_argument_node(self.src(), call, Literal::Hash) else {
            return;
        };
        for h in hashes {
            let hash = h.as_hash_node().expect("a hash");
            self.check(&hash, Some(paren));
            self.ignored.insert(hash.location().start() as usize);
        }
    }

    fn check(&mut self, hash: &HashNode<'pr>, left_paren: Option<usize>) {
        let start = hash.location().start() as usize;
        if self.ignored.contains(&start) {
            return;
        }
        let left_brace = hash.opening_loc().start() as usize;
        let elements: Vec<Node<'pr>> = hash.elements().iter().collect();
        let first_pair = elements.iter().find_map(pair_of);
        if let Some(fp) = &first_pair {
            if self.line(fp.begin) == self.line(left_brace) {
                return;
            }
            self.check_first_pair(start, &elements, fp, left_brace, left_paren);
        }
        let right_brace = hash.closing_loc().start() as usize;
        self.check_right_brace(start, right_brace, first_pair.is_some(), left_brace, left_paren);
    }

    fn check_first_pair(
        &mut self,
        hash_start: usize,
        elements: &[Node<'pr>],
        first_pair: &Pair,
        left_brace: usize,
        left_paren: Option<usize>,
    ) {
        if !begins_its_line(self.src(), first_pair.begin) {
            return;
        }
        let offset = if self.separator_aligned(elements, first_pair) {
            self.longest_key_offset(elements)
        } else {
            0
        };
        let (delta, ty) = check_first(
            self.src(),
            self.cfg.style,
            self.cfg.width,
            first_pair.begin,
            left_brace,
            self.parents.get(&hash_start),
            left_paren,
            offset,
        );
        if delta == 0 {
            return;
        }
        let message = format!(
            "Use {} spaces for indentation in a hash, relative to {}.",
            self.cfg.width,
            base_description(ty)
        );
        let (begin, end) = (first_pair.begin, first_pair.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        // `autocorrect`: the whole pair, or only its first line when the
        // value starts on a later line than the key.
        let edits = if self.line(first_pair.value_begin) <= self.line(first_pair.key_begin) {
            alignment_corrector::correct(
                &self.src().raw,
                &self.strings,
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            )
        } else {
            let line_begin = line_start_of(self.src(), begin);
            let line_end = line_end_of(&self.src().raw, line_begin);
            self.correct_range(line_begin, line_end, delta)
        };
        self.push(begin, end, message, edits);
    }

    /// `separator_aligned?(hash_node, first_pair)`.
    fn separator_aligned(&self, elements: &[Node<'pr>], first_pair: &Pair) -> bool {
        let separator = if first_pair.hash_rocket {
            self.cfg.rocket_separator
        } else {
            self.cfg.colon_separator
        };
        separator && self.checkable_layout(elements)
    }

    /// `ValueAlignment#checkable_layout?`.
    fn checkable_layout(&self, elements: &[Node<'pr>]) -> bool {
        let src = self.src();
        let pairs: Vec<Pair> = elements.iter().filter_map(pair_of).collect();
        let first_line = |b: usize| line0(src, b);
        let last_line = |e: usize| line0(src, e);
        // `pairs_on_same_line?` (`HashElementNode#same_line?`).
        let same_line = pairs.windows(2).any(|w| {
            last_line(w[0].end) == first_line(w[1].begin)
                || first_line(w[0].begin) == last_line(w[1].end)
        });
        if same_line {
            return false;
        }
        // `mixed_delimiters?`.
        if pairs.iter().any(|p| p.hash_rocket) && pairs.iter().any(|p| !p.hash_rocket) {
            return false;
        }
        // `alignable_values?`.
        let first = &pairs[0];
        if src.raw[first.begin..first.end].last() == Some(&b':') {
            return false;
        }
        if pairs
            .iter()
            .any(|p| last_line(p.key_end) != first_line(p.value_begin))
        {
            return false;
        }
        // `pair_after_kwsplat_on_same_line?`.
        !elements.windows(2).any(|w| {
            let cur = w[1].location();
            w[1].as_assoc_node().is_some()
                && cur.start() as usize != first.begin
                && last_line(w[0].location().end() as usize) == first_line(cur.start() as usize)
        })
    }

    /// `check_based_on_longest_key`'s offset.
    fn longest_key_offset(&self, elements: &[Node<'pr>]) -> i64 {
        let src = self.src();
        let idx = src.line_index();
        let keys: Vec<(bool, i64)> = elements
            .iter()
            .filter_map(pair_of)
            .map(|p| {
                let single = line0(src, p.key_begin) == line0(src, p.key_end);
                let len = (idx.char_offset(p.key_end) - idx.char_offset(p.key_begin)) as i64;
                (single, len)
            })
            .collect();
        let (first_single, first_len) = keys[0];
        if !first_single {
            return 0;
        }
        let max = keys.iter().filter(|k| k.0).map(|k| k.1).max().unwrap_or(0);
        max - first_len
    }

    fn check_right_brace(
        &mut self,
        hash_start: usize,
        right_brace: usize,
        has_first: bool,
        left_brace: usize,
        left_paren: Option<usize>,
    ) {
        // A right brace on the line of the last value is accepted.
        let start = line_start_of(self.src(), right_brace);
        if self.src().raw[start..right_brace].iter().any(|&b| !is_space(b)) {
            return;
        }
        let (expected, ty) = indent_base(
            self.src(),
            self.cfg.style,
            left_brace,
            has_first,
            self.parents.get(&hash_start),
            left_paren,
        );
        let delta = expected - column(self.src(), right_brace) as i64;
        if delta == 0 {
            return;
        }
        let (begin, end) = (right_brace, right_brace + 1);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let edits = self.correct_range(begin, end, delta);
        self.push(begin, end, message_for_right_brace(ty).to_string(), edits);
    }

    /// `AlignmentCorrector.correct` for a single-line `Parser::Source::Range`:
    /// its taboo ranges are those of every string in the file.
    fn correct_range(&self, begin: usize, end: usize, delta: i64) -> Vec<Edit> {
        let mut edits = alignment_corrector::correct(
            &self.src().raw,
            &self.strings,
            begin,
            end,
            delta,
            false,
            self.cfg.indentation,
        );
        if edits.is_empty() {
            return edits;
        }
        let all = self
            .all_strings
            .get_or_init(|| string_interiors(&self.src().raw, self.file.parse));
        edits.retain(|e| !all.iter().any(|&(b, x)| e.begin >= b && e.end <= x));
        edits
    }

    fn push(&mut self, begin: usize, end: usize, message: String, edits: Vec<Edit>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }
}

/// `base_description(indent_base_type)`.
fn base_description(ty: IndentBase) -> &'static str {
    match ty {
        IndentBase::LeftBraceOrBracket => "the position of the opening brace",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "the first position after the preceding left parenthesis"
        }
        IndentBase::ParentHashKey => "the parent hash key",
        IndentBase::StartOfLine => "the start of the line where the left curly brace is",
    }
}

/// `message_for_right_brace(indent_base_type)`.
fn message_for_right_brace(ty: IndentBase) -> &'static str {
    match ty {
        IndentBase::LeftBraceOrBracket => "Indent the right brace the same as the left brace.",
        IndentBase::FirstColumnAfterLeftParenthesis => {
            "Indent the right brace the same as the first position after the preceding left parenthesis."
        }
        IndentBase::ParentHashKey => "Indent the right brace the same as the parent hash key.",
        IndentBase::StartOfLine => {
            "Indent the right brace the same as the start of the line where the left brace is."
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        // `on_hash`: a Prism hash always has its braces.
        self.check(node, None);
        ruby_prism::visit_hash_node(self, node);
    }
}

/// `AlignmentCorrector.source_string_ranges`: `inside_string_range` of
/// every `str`/`dstr`/`xstr` of the file, as `StringRanges` computes them
/// for one node (a heredoc's body through its terminator, or a delimited
/// literal's content).
fn string_interiors(src: &[u8], parse: &ParseResult<'_>) -> Vec<(usize, usize)> {
    let mut v = Strings { src, ranges: vec![] };
    v.visit(&parse.node());
    v.ranges
}

struct Strings<'s> {
    src: &'s [u8],
    ranges: Vec<(usize, usize)>,
}

impl Strings<'_> {
    fn add(
        &mut self,
        opening: Option<Location<'_>>,
        content_start: Option<usize>,
        closing: Option<Location<'_>>,
    ) {
        let (Some(open), Some(close)) = (opening, closing) else {
            return;
        };
        if open.as_slice().starts_with(b"<<") {
            let (_, mut end) = range(&close);
            if end > 0 && self.src[end - 1] == b'\n' {
                end -= 1;
                if end > 0 && self.src[end - 1] == b'\r' {
                    end -= 1;
                }
            }
            let first = content_start.unwrap_or(close.start() as usize);
            let begin = self.src[..first]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |p| p + 1);
            self.ranges.push((begin, end));
        } else {
            self.ranges.push((open.end() as usize, close.start() as usize));
        }
    }
}

impl<'pr> Visit<'pr> for Strings<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(
            node.opening_loc(),
            Some(node.content_loc().start() as usize),
            node.closing_loc(),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        let content = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(node.opening_loc(), content, node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(
            Some(node.opening_loc()),
            Some(node.content_loc().start() as usize),
            Some(node.closing_loc()),
        );
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let content = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(Some(node.opening_loc()), content, Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}
