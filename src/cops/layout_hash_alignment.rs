//! `Layout/HashAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop and `HashAlignmentStyles`) checks every
//! Parser `hash`: a Prism `HashNode` (braces) or `KeywordHashNode` (no
//! braces). Its children are `pair`s (`AssocNode`) and `kwsplat`s
//! (`AssocSplatNode`, including the anonymous `**`, which rubocop-ast also
//! makes a `KeywordSplatNode`). In Parser terms a label pair `foo: 1` has
//! the key `foo` and the operator `:` (Prism's key includes the colon), and
//! an omitted value (`foo:`) is located at the key.
//!
//! `on_send` (also `csend`, `super`, `yield`) ignores the last argument when
//! it is a hash and `EnforcedLastArgumentHashStyle` says so. Parser's
//! arguments include a `&blk`, and the `send`s inside `a[i] += x` and
//! `a[i], b = x` count; the call inside `/(?<n>.)/ =~ x` is a
//! `match_with_lvasgn`, which does not.
//!
//! Positions are character columns (`Range#column`), and the corrector
//! inserts before or removes before the key, separator and value, as
//! upstream's `adjust` does.
//!
//! `column_deltas` is a Ruby `Hash` keyed by the pair nodes, which compare
//! structurally (`AST::Node#eql?`/`#hash`): two equal pairs share one
//! entry. The port keys it by the pairs' Parser serialization
//! ([`super::util::ParserEq`]).

use super::nodes::Kind;
use super::util::{ParserEq, begins_its_line, byte_at_char, column, line0};
use crate::config::Value;
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Layout/HashAlignment";

const MSG_KEY: &str = "Align the keys of a hash literal if they span more than one line.";
const MSG_SEPARATOR: &str =
    "Align the separators of a hash literal if they span more than one line.";
const MSG_TABLE: &str =
    "Align the keys and values of a hash literal if they span more than one line.";
const MSG_KWSPLAT: &str =
    "Align keyword splats with the rest of the hash if it spans more than one line.";

pub struct HashAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashAlignment),
    notes: "0 offense or edit diffs against RuboCop 1.92.3 in plain, -a and -A runs across all 10 corpus variants and option tests. 157 spec examples, 4026 corpus offenses, 12 edge configs covering key, separator, table, multiple styles and all last-argument modes.",
};

/// The alignment classes of `HashAlignmentStyles`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Style {
    Key,
    Separator,
    Table,
    KeywordSplat,
}

impl Style {
    fn message(self) -> &'static str {
        match self {
            Style::Key => MSG_KEY,
            Style::Separator => MSG_SEPARATOR,
            Style::Table => MSG_TABLE,
            Style::KeywordSplat => MSG_KWSPLAT,
        }
    }
}

/// `EnforcedLastArgumentHashStyle` (anything else inspects, as the `case`
/// falls through to `nil`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LastArgument {
    Inspect,
    IgnoreAll,
    IgnoreExplicit,
    IgnoreImplicit,
}

#[derive(Debug)]
pub struct Settings {
    rockets: Vec<Style>,
    colons: Vec<Style>,
    last_argument: LastArgument,
    /// `enforce_first_argument_with_fixed_indentation?`.
    fixed_first_argument: bool,
}

/// `new_alignment(key)`: a string or a list of strings, deduplicated.
fn styles(cop_config: &crate::config::CopConfig, key: &str) -> Result<Vec<Style>, String> {
    let names: Vec<&Value> = match cop_config.get(key) {
        Some(v @ Value::Str(_)) => vec![v],
        Some(Value::Array(a)) => a.iter().collect(),
        other => return Err(format!("unsupported {key} {other:?}")),
    };
    let mut out = vec![];
    for v in names {
        let style = match v {
            Value::Str(s) if s == "key" => Style::Key,
            Value::Str(s) if s == "table" => Style::Table,
            Value::Str(s) if s == "separator" => Style::Separator,
            // Upstream raises `Unknown ...`; the bridge reproduces it.
            other => return Err(format!("unsupported {key} {other:?}")),
        };
        if !out.contains(&style) {
            out.push(style);
        }
    }
    Ok(out)
}

impl super::NativeCop for HashAlignment {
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
        let rockets = styles(cop_config, "EnforcedHashRocketStyle")?;
        let colons = styles(cop_config, "EnforcedColonStyle")?;
        let last_argument = match cop_config.get("EnforcedLastArgumentHashStyle") {
            Some(Value::Str(s)) if s == "always_ignore" => LastArgument::IgnoreAll,
            Some(Value::Str(s)) if s == "ignore_explicit" => LastArgument::IgnoreExplicit,
            Some(Value::Str(s)) if s == "ignore_implicit" => LastArgument::IgnoreImplicit,
            _ => LastArgument::Inspect,
        };
        // `config.for_enabled_cop('Layout/ArgumentAlignment')['EnforcedStyle']`.
        let aa = config.for_cop_owned("Layout/ArgumentAlignment");
        let fixed_first_argument = aa.enabled().truthy()
            && matches!(aa.get("EnforcedStyle"), Some(Value::Str(s)) if s == "with_fixed_indentation");
        Ok(Box::new(Settings {
            rockets,
            colons,
            last_argument,
            fixed_first_argument,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut v = Checker {
            cfg: self,
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: whitequark,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            ignored: HashSet::new(),
            parents: HashMap::new(),
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::YieldNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::HashNode,
            Kind::KeywordHashNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::CallNode => {
                    // A MatchWriteNode's call is a `match_with_lvasgn`, not
                    // a send (its receiver and arguments still are visited).
                    if nodes.parent(id).map(|p| nodes.kind(p)) != Some(Kind::MatchWriteNode) {
                        v.visit_call_node(&node.as_call_node().unwrap());
                    }
                }
                Kind::SuperNode => v.visit_super_node(&node.as_super_node().unwrap()),
                Kind::YieldNode => v.visit_yield_node(&node.as_yield_node().unwrap()),
                Kind::IndexOperatorWriteNode => {
                    v.visit_index_operator_write_node(&node.as_index_operator_write_node().unwrap())
                }
                Kind::IndexOrWriteNode => {
                    v.visit_index_or_write_node(&node.as_index_or_write_node().unwrap())
                }
                Kind::IndexAndWriteNode => {
                    v.visit_index_and_write_node(&node.as_index_and_write_node().unwrap())
                }
                Kind::IndexTargetNode => {
                    v.visit_index_target_node(&node.as_index_target_node().unwrap())
                }
                Kind::CallOperatorWriteNode => {
                    v.visit_call_operator_write_node(&node.as_call_operator_write_node().unwrap())
                }
                Kind::CallOrWriteNode => {
                    v.visit_call_or_write_node(&node.as_call_or_write_node().unwrap())
                }
                Kind::CallAndWriteNode => {
                    v.visit_call_and_write_node(&node.as_call_and_write_node().unwrap())
                }
                Kind::CallTargetNode => {
                    v.visit_call_target_node(&node.as_call_target_node().unwrap())
                }
                Kind::HashNode => v.visit_hash_node(&node.as_hash_node().unwrap()),
                Kind::KeywordHashNode => {
                    v.visit_keyword_hash_node(&node.as_keyword_hash_node().unwrap())
                }
                _ => {}
            }
        }
        v.offenses
    }
}

type Range = (usize, usize);

fn loc(l: &Location<'_>) -> Range {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> Range {
    loc(&n.location())
}

/// A `pair` or `kwsplat` child of a `hash`, in Parser's locations.
#[derive(Debug, Clone)]
struct Elem {
    range: Range,
    pair: bool,
    /// `key` (a `kwsplat` is its own key).
    key: Range,
    /// `loc.operator` (pairs).
    op: Range,
    /// `value` (pairs; an omitted value is located at the key).
    value: Range,
    /// `hash_rocket?`.
    rocket: bool,
    /// `value_omission?`: the pair's source ends with `:`.
    omission: bool,
    /// For a `kwsplat`, its child (`children.first`), if any.
    splat_child: Option<Range>,
    /// The `column_deltas` key (see the module docs).
    fingerprint: Vec<u8>,
}

/// What `autocorrect_incompatible_with_other_cops?` needs from a hash's
/// Parser parent when that is a `send`/`csend`.
#[derive(Debug, Clone, Copy)]
struct Parent {
    /// `left_sibling` when it is a node.
    left_sibling: Option<Range>,
    /// `parent.loc.selector || parent.loc.expression`.
    selector: Range,
}

#[derive(Debug, Default, Clone, Copy)]
struct Delta {
    key: Option<i64>,
    separator: Option<i64>,
    value: Option<i64>,
}

impl Delta {
    const EMPTY: Delta = Delta {
        key: None,
        separator: None,
        value: None,
    };

    fn good(&self) -> bool {
        [self.key, self.separator, self.value]
            .iter()
            .all(|v| v.is_none_or(|d| d == 0))
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    /// Parser node equality, for `column_deltas`.
    eq: ParserEq<'a>,
    /// `ignored_nodes`, by range.
    ignored: HashSet<Range>,
    /// Hashes whose Parser parent is a `send`/`csend`.
    parents: HashMap<Range, Parent>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<Range>,
}

/// Parser's arguments: Prism's plus a `&blk`.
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

fn is_hash(n: &Node<'_>) -> bool {
    n.as_hash_node().is_some() || n.as_keyword_hash_node().is_some()
}

impl<'pr> Checker<'_, '_> {
    fn col(&self, byte: usize) -> i64 {
        column(self.file.source, byte) as i64
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `on_send`: ignore the last argument when it is a hash to ignore.
    fn on_send(&mut self, args: &[Node<'pr>]) {
        let Some(last) = args.last() else {
            return;
        };
        let ignore = match self.cfg.last_argument {
            LastArgument::Inspect => false,
            LastArgument::IgnoreAll => true,
            LastArgument::IgnoreExplicit => last.as_hash_node().is_some(),
            LastArgument::IgnoreImplicit => last.as_keyword_hash_node().is_some(),
        };
        if is_hash(last) && ignore {
            self.ignored.insert(node_range(last));
        }
    }

    /// Records the Parser parent of the hashes among a send's receiver and
    /// arguments.
    fn send_children(&mut self, receiver: Option<Node<'pr>>, args: &[Node<'pr>], selector: Range) {
        if let Some(r) = receiver.filter(is_hash) {
            self.parents.insert(
                node_range(&r),
                Parent {
                    left_sibling: None,
                    selector,
                },
            );
        }
        for (i, a) in args.iter().enumerate() {
            if is_hash(a) {
                // The left sibling of the first argument is the method name.
                let left_sibling = (i > 0).then(|| node_range(&args[i - 1]));
                self.parents.insert(
                    node_range(a),
                    Parent {
                        left_sibling,
                        selector,
                    },
                );
            }
        }
    }

    fn elements(&self, list: ruby_prism::NodeList<'pr>) -> Vec<Elem> {
        let raw = &self.file.source.raw;
        list.iter()
            .map(|n| {
                let range = node_range(&n);
                if let Some(a) = n.as_assoc_node() {
                    let (key, op, rocket) = match a.operator_loc() {
                        Some(o) => (node_range(&a.key()), loc(&o), true),
                        None => {
                            let (b, e) = node_range(&a.key());
                            ((b, e - 1), (e - 1, e), false)
                        }
                    };
                    let v = a.value();
                    let value = if v.as_implicit_node().is_some() {
                        key
                    } else {
                        node_range(&v)
                    };
                    // An omitted value is the `send`/`lvar` it stands for.
                    let fingerprint = match v.as_implicit_node() {
                        Some(i) => {
                            let mut f = b"(pair ".to_vec();
                            f.extend(self.eq.sexp(&a.key()));
                            f.push(b' ');
                            f.extend(self.eq.sexp(&i.value()));
                            f.push(b')');
                            f
                        }
                        None => self.eq.sexp(&n),
                    };
                    Elem {
                        range,
                        pair: true,
                        key,
                        op,
                        value,
                        rocket,
                        omission: range.1 > range.0 && raw[range.1 - 1] == b':',
                        splat_child: None,
                        fingerprint,
                    }
                } else {
                    let splat_child = n
                        .as_assoc_splat_node()
                        .and_then(|s| s.value())
                        .map(|v| node_range(&v));
                    let fingerprint = self.eq.sexp(&n);
                    Elem {
                        range,
                        pair: false,
                        key: range,
                        op: range,
                        value: range,
                        rocket: false,
                        omission: false,
                        splat_child,
                        fingerprint,
                    }
                }
            })
            .collect()
    }

    /// `on_hash`.
    fn on_hash(&mut self, range: Range, list: ruby_prism::NodeList<'pr>) {
        let elems = self.elements(list);
        let pairs: Vec<usize> = (0..elems.len()).filter(|&i| elems[i].pair).collect();
        if self.incompatible_with_other_cops(range, &elems, &pairs)
            || self.ignored.contains(&range)
            || pairs.is_empty()
            || self.line(range.0) == self.line(range.1)
        {
            return;
        }
        let h = Hash {
            elems: &elems,
            pairs: &pairs,
        };
        let checkable = |s: &Style| self.checkable_layout(*s, &h);
        if !(self.cfg.rockets.iter().any(checkable) && self.cfg.colons.iter().any(checkable)) {
            return;
        }
        self.check_pairs(range, &h);
    }

    /// `autocorrect_incompatible_with_other_cops?`.
    fn incompatible_with_other_cops(&self, range: Range, elems: &[Elem], pairs: &[usize]) -> bool {
        if !self.cfg.fixed_first_argument || pairs.is_empty() {
            return false;
        }
        let Some(parent) = self.parents.get(&range) else {
            return false;
        };
        // `argument_before_hash`.
        let left = if !elems[0].pair {
            elems[0].splat_child
        } else {
            parent.left_sibling
        };
        let selector = left.unwrap_or(parent.selector);
        let first_line = self.line(elems[pairs[0]].range.0);
        self.line(selector.0) == first_line || self.line(selector.1) == first_line
    }

    fn alignment_for(&self, e: &Elem) -> &[Style] {
        if !e.pair {
            &[Style::KeywordSplat]
        } else if e.rocket {
            &self.cfg.rockets
        } else {
            &self.cfg.colons
        }
    }

    // ---- HashElementNode -------------------------------------------------

    /// `HashElementNode#same_line?`.
    fn same_line(&self, a: &Elem, b: &Elem) -> bool {
        self.line(a.range.1) == self.line(b.range.0) || self.line(a.range.0) == self.line(b.range.1)
    }

    /// `first.key_delta(second, alignment)`.
    fn key_delta(&self, first: &Elem, second: &Elem, right: bool) -> i64 {
        if self.same_line(first, second) {
            return 0;
        }
        if right && (!first.pair || !second.pair) {
            return 0;
        }
        if right {
            self.col(first.key.1) - self.col(second.key.1)
        } else {
            self.col(first.key.0) - self.col(second.key.0)
        }
    }

    /// `first.delimiter_delta(second)`.
    fn delimiter_delta(&self, first: &Elem, second: &Elem) -> i64 {
        if self.same_line(first, second) || first.rocket != second.rocket {
            return 0;
        }
        self.col(first.op.0) - self.col(second.op.0)
    }

    fn multiline(&self, r: Range) -> bool {
        self.line(r.0) != self.line(r.1)
    }

    // ---- alignment styles --------------------------------------------------

    /// `checkable_layout?`.
    fn checkable_layout(&self, style: Style, h: &Hash<'_>) -> bool {
        match style {
            Style::Key | Style::KeywordSplat => true,
            Style::Separator | Style::Table => {
                let pairs: Vec<&Elem> = h.pairs.iter().map(|&i| &h.elems[i]).collect();
                // `pairs_on_same_line?`.
                if pairs.windows(2).any(|w| self.same_line(w[0], w[1])) {
                    return false;
                }
                // `mixed_delimiters?`.
                if pairs.iter().any(|p| p.rocket != pairs[0].rocket) {
                    return false;
                }
                // `alignable_values?`.
                if pairs[0].omission
                    || pairs
                        .iter()
                        .any(|p| self.line(p.key.1) != self.line(p.value.0))
                {
                    return false;
                }
                // `pair_after_kwsplat_on_same_line?`.
                let first = h.pairs[0];
                !h.elems.windows(2).enumerate().any(|(i, w)| {
                    w[1].pair
                        && i + 1 != first
                        && self.line(w[0].range.1) == self.line(w[1].range.0)
                })
            }
        }
    }

    fn deltas_for_first_pair(&self, style: Style, h: &Hash<'_>, first: &Elem) -> Delta {
        match style {
            Style::Key => Delta {
                key: None,
                separator: Some(self.key_separator_delta(first)),
                value: Some(self.key_value_delta(first)),
            },
            Style::Table => {
                let sd = if first.rocket {
                    self.table_hash_rocket_delta(h, first, first)
                } else {
                    0
                };
                Delta {
                    key: None,
                    separator: Some(sd),
                    value: Some(self.table_value_delta(h, first, first) - sd),
                }
            }
            Style::Separator => Delta::EMPTY,
            Style::KeywordSplat => unreachable!("the first pair is a pair"),
        }
    }

    fn deltas(&self, style: Style, h: &Hash<'_>, fi: usize, ci: usize) -> Delta {
        let first = &h.elems[fi];
        let cur = &h.elems[ci];
        let begins = begins_its_line(self.file.source, cur.range.0);
        match style {
            Style::Key => {
                if !begins {
                    return Delta::EMPTY;
                }
                Delta {
                    key: Some(self.key_delta(first, cur, false)),
                    separator: Some(self.key_separator_delta(cur)),
                    value: Some(self.key_value_delta(cur)),
                }
            }
            Style::KeywordSplat => {
                if !begins {
                    return Delta::EMPTY;
                }
                Delta {
                    key: Some(self.key_delta(first, cur, false)),
                    ..Delta::EMPTY
                }
            }
            Style::Separator | Style::Table => {
                if style == Style::Separator
                    && (self.multiline(first.key) || self.multiline(cur.key))
                {
                    return Delta::EMPTY;
                }
                // `ValueAlignment#deltas`.
                if !(ci == fi || begins) {
                    return Delta::EMPTY;
                }
                let table = style == Style::Table;
                let kd = self.key_delta(first, cur, !table);
                let shift = if self.multiline(cur.key) { 0 } else { kd };
                let sd = if cur.rocket {
                    let rd = if table {
                        self.table_hash_rocket_delta(h, first, cur)
                    } else {
                        self.delimiter_delta(first, cur)
                    };
                    rd - shift
                } else {
                    0
                };
                let vd = if table {
                    self.table_value_delta(h, first, cur)
                } else if ci == fi || cur.omission {
                    0
                } else {
                    self.col(first.op.1) + 1 - self.col(cur.value.0)
                };
                Delta {
                    key: Some(kd),
                    separator: Some(sd),
                    value: Some(vd - shift - sd),
                }
            }
        }
    }

    /// `KeyAlignment#separator_delta`.
    fn key_separator_delta(&self, p: &Elem) -> i64 {
        if p.rocket {
            self.col(p.key.1) + 1 - self.col(p.op.0)
        } else {
            0
        }
    }

    /// `KeyAlignment#value_delta`.
    fn key_value_delta(&self, p: &Elem) -> i64 {
        if self.line(p.key.0) != self.line(p.value.0) || p.omission {
            return 0;
        }
        self.col(p.op.1) + 1 - self.col(p.value.0)
    }

    /// `TableAlignment#target_operator_column`.
    fn target_operator_column(&self, h: &Hash<'_>, first: &Elem) -> i64 {
        let mut candidates: Vec<i64> = vec![];
        let mut key_width = 0;
        for &i in h.pairs {
            let k = h.elems[i].key;
            if self.multiline(k) {
                candidates.push(self.col(k.1) + 1);
            } else {
                let w = self.file.source.line_index().char_len(k.0, k.1) as i64;
                key_width = key_width.max(w);
            }
        }
        if key_width > 0 {
            candidates.push(self.col(first.range.0) + key_width + 1);
        }
        candidates.into_iter().max().unwrap_or(0)
    }

    fn table_hash_rocket_delta(&self, h: &Hash<'_>, first: &Elem, cur: &Elem) -> i64 {
        self.target_operator_column(h, first) - self.col(cur.op.0)
    }

    fn table_value_delta(&self, h: &Hash<'_>, first: &Elem, cur: &Elem) -> i64 {
        if cur.omission {
            return 0;
        }
        let max_delimiter_width = h
            .pairs
            .iter()
            .map(|&i| if h.elems[i].rocket { 4 } else { 2 })
            .max()
            .unwrap_or(0);
        let correct = self.target_operator_column(h, first) + max_delimiter_width - 1;
        correct - self.col(cur.value.0)
    }

    // ---- the cop -------------------------------------------------------------

    fn check_pairs(&mut self, hash_range: Range, h: &Hash<'_>) {
        let mut st = State::default();
        let fi = h.pairs[0];
        let first = &h.elems[fi];
        for &style in self.alignment_for(first) {
            let d = self.deltas_for_first_pair(style, h, first);
            self.check_delta(&mut st, d, h, fi, style);
        }
        for ci in 0..h.elems.len() {
            for &style in self.alignment_for(&h.elems[ci]) {
                let d = self.deltas(style, h, fi, ci);
                self.check_delta(&mut st, d, h, ci, style);
            }
        }
        self.add_offenses(st, hash_range, h);
    }

    fn check_delta(&self, st: &mut State, d: Delta, h: &Hash<'_>, i: usize, style: Style) {
        let pos = match st.offenses_by.iter().position(|(s, _)| *s == style) {
            Some(p) => p,
            None => {
                st.offenses_by.push((style, vec![]));
                st.offenses_by.len() - 1
            }
        };
        if d.good() {
            return;
        }
        let e = &h.elems[i];
        if d.key.unwrap_or(0) < -self.col(e.range.0) {
            st.unalignable.push(style);
            return;
        }
        st.column_deltas.insert((style, e.fingerprint.clone()), d);
        st.offenses_by[pos].1.push(i);
    }

    fn add_offenses(&mut self, mut st: State, hash_range: Range, h: &Hash<'_>) {
        let kwsplat = st
            .offenses_by
            .iter()
            .position(|(s, _)| *s == Style::KeywordSplat)
            .map(|p| st.offenses_by.remove(p).1)
            .unwrap_or_default();
        if !self.register(&st, &kwsplat, Style::KeywordSplat, hash_range, h) {
            return;
        }
        let candidates: Vec<&(Style, Vec<usize>)> = {
            let c: Vec<_> = st
                .offenses_by
                .iter()
                .filter(|(s, _)| !st.unalignable.contains(s))
                .collect();
            if c.is_empty() {
                st.offenses_by.iter().collect()
            } else {
                c
            }
        };
        // `min_by`: the first of the shortest.
        let mut best: Option<&(Style, Vec<usize>)> = None;
        for c in candidates {
            if best.is_none_or(|b| c.1.len() < b.1.len()) {
                best = Some(c);
            }
        }
        if let Some((style, offenses)) = best {
            let offenses = offenses.clone();
            self.register(&st, &offenses, *style, hash_range, h);
        }
    }

    /// `register_offenses_with_format`; false when a corrector raised (the
    /// callback stops there).
    fn register(
        &mut self,
        st: &State,
        offenses: &[usize],
        format: Style,
        hash_range: Range,
        h: &Hash<'_>,
    ) -> bool {
        for &i in offenses {
            let e = &h.elems[i];
            if !self.seen.insert(e.range) {
                continue;
            }
            let mut offense = Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format.message().to_string(),
                begin: e.range.0,
                end: e.range.1,
                ..Default::default()
            };
            if self.file.enabled_lines(COP_NAME, e.range.0, e.range.1) {
                let first_style = self.alignment_for(e)[0];
                if let Some(d) = st.column_deltas.get(&(first_style, e.fingerprint.clone())) {
                    match self.correct_node(e, d) {
                        Ok(c) => {
                            if !c.is_empty() {
                                offense.correctable = true;
                                offense.corrector = Some(c);
                            }
                        }
                        Err(err) => {
                            self.corrector_error(hash_range, err);
                            return false;
                        }
                    }
                }
            }
            self.offenses.push(offense);
        }
        true
    }

    /// The exception a corrector call raises, rescued by `Commissioner` for
    /// the `on_hash` callback.
    fn corrector_error(&self, hash_range: Range, err: CorrectorError) {
        let (line, column) = self.file.source.line_index().line_col(hash_range.0);
        let (class, message) = match err {
            CorrectorError::Clobbering => (
                "Parser::ClobberingError",
                "Parser::Source::TreeRewriter detected clobbering".to_string(),
            ),
            CorrectorError::OutOfBounds => (
                "IndexError",
                "The range is outside the bounds of the source".to_string(),
            ),
        };
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: class.into(),
            message,
        });
    }

    /// `correct_node`.
    fn correct_node(&self, e: &Elem, d: &Delta) -> Result<Corrector, CorrectorError> {
        let mut c = Corrector::new(self.file.source.raw.len());
        if e.pair && !e.omission {
            self.adjust(&mut c, d.key.unwrap_or(0), e.key)?;
            self.adjust(&mut c, d.separator.unwrap_or(0), e.op)?;
            self.adjust(&mut c, d.value.unwrap_or(0), e.value)?;
        } else {
            self.adjust(&mut c, d.key.unwrap_or(0), e.range)?;
        }
        Ok(c)
    }

    /// `adjust`.
    fn adjust(&self, c: &mut Corrector, delta: i64, range: Range) -> Result<(), CorrectorError> {
        if delta > 0 {
            c.insert_before(range.0, range.1, vec![b' '; delta as usize])
        } else if delta < 0 {
            let at = self.file.source.line_index().char_offset(range.0);
            let Some(start) = at.checked_sub(delta.unsigned_abs() as usize) else {
                return Err(CorrectorError::OutOfBounds);
            };
            c.remove(byte_at_char(self.file.source, start), range.0)
        } else {
            Ok(())
        }
    }
}

/// A hash's children (`elems`) and which of them are pairs.
struct Hash<'e> {
    elems: &'e [Elem],
    pairs: &'e [usize],
}

#[derive(Default)]
struct State {
    /// `offenses_by`, in insertion order.
    offenses_by: Vec<(Style, Vec<usize>)>,
    /// `column_deltas`.
    column_deltas: HashMap<(Style, Vec<u8>), Delta>,
    /// `unalignable_styles`.
    unalignable: Vec<Style>,
}

impl<'pr> Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let args = args_of(node.arguments(), node.block());
        self.on_send(&args);
        let selector = node
            .message_loc()
            .map(|l| loc(&l))
            .unwrap_or_else(|| super::util::send_range(node));
        self.send_children(node.receiver(), &args, selector);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let args = args_of(node.arguments(), node.block());
        self.on_send(&args);
    }

    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        let args = args_of(node.arguments(), None);
        self.on_send(&args);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.index_send(
            node.receiver(),
            node.arguments(),
            node.block(),
            node.opening_loc(),
            node.closing_loc(),
        );
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.index_send(
            node.receiver(),
            node.arguments(),
            node.block(),
            node.opening_loc(),
            node.closing_loc(),
        );
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.index_send(
            node.receiver(),
            node.arguments(),
            node.block(),
            node.opening_loc(),
            node.closing_loc(),
        );
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.index_send(
            Some(node.receiver()),
            node.arguments(),
            node.block(),
            node.opening_loc(),
            node.closing_loc(),
        );
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.send_children(node.receiver(), &[], loc(&m));
        }
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.send_children(node.receiver(), &[], loc(&m));
        }
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if let Some(m) = node.message_loc() {
            self.send_children(node.receiver(), &[], loc(&m));
        }
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.send_children(Some(node.receiver()), &[], loc(&node.message_loc()));
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.on_hash(loc(&node.location()), node.elements());
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.on_hash(loc(&node.location()), node.elements());
    }
}

impl<'pr> Checker<'_, '_> {
    /// The `(send recv :[] args...)` of an index assignment or target.
    fn index_send(
        &mut self,
        receiver: Option<Node<'pr>>,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        opening: Location<'pr>,
        closing: Location<'pr>,
    ) {
        let args = args_of(arguments, block.map(|b| b.as_node()));
        self.on_send(&args);
        let selector = (opening.start() as usize, closing.end() as usize);
        self.send_children(receiver, &args, selector);
    }
}
