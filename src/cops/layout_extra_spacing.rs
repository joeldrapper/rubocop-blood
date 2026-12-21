//! `Layout/ExtraSpacing`, on the token stream (rubocop 1.92.3).
//!
//! A line-by-line port of upstream's cop over [`FileContext::tokens`], with
//! `PrecedingFollowingAlignment` in [`super::mixins::preceding_following_alignment`].
//! Upstream's memoization is kept where it changes results:
//! `alignment_lines` caches a group for every line in it, so a line's group
//! is the one computed for the first line of it the cop asked about.
//! The AST is only used for `ignored_ranges` (pairs of multi-line hashes,
//! keyword hashes and hash patterns), `remove_equals_in_def` and
//! `definition_boundary_lines`.
//!
//! Upstream runs a `ForceEqualSignAlignment` offense's corrector only when
//! the offense's line is not disabled by a directive (`enabled_line?`), so a
//! disabled offense does not mark its tokens as corrected (`@corrected`);
//! [`FileContext::enabled_line`] gives the same answer here.

use super::FileContext;
use super::mixins::preceding_following_alignment::{
    Alignment, EqualsAlignment, LineRange, Rng, assignment_or_comparison,
};
use super::nodes::Kind as NodeKind;
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::Kind;
use ruby_prism::{AssocNode, HashNode, HashPatternNode, KeywordHashNode, Node, NodeList};
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&ExtraSpacing),
    status: super::Status::Verified,
    notes: "Shares `PrecedingFollowingAlignment` (`src/cops/mixins`). 0 diffs incl. -a/-A: spec corpus (325), 5 repos src+default, rails+discourse x {AllowForAlignment: false, AllowBeforeTrailingComments, ForceEqualSignAlignment, all three, TargetRubyVersion 2.7 plain and forced}, -A with ForceEqualSignAlignment (rails+discourse), edge cases (patterns, multibyte, CRLF, tabs, directives, binary)",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/ExtraSpacing";
const MSG_UNNECESSARY: &str = "Unnecessary spacing detected.";
const MSG_UNALIGNED_ASGN: &str = "`=` is not aligned with the preceding assignment.";

/// The native-cop hook.
pub struct ExtraSpacing;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    pub allow_for_alignment: bool,
    pub allow_before_trailing_comments: bool,
    pub force_equal_sign_alignment: bool,
    /// `max_line_length` (`nil` when `Layout/LineLength` is disabled).
    pub max_line_length: Option<i64>,
    /// `tab_indentation_width`.
    pub tab_width: i64,
}

/// An integer setting read with Ruby's `a || b`: `nil`/`false` fall through.
fn int_or(v: Option<&Value>) -> Result<Option<i64>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(other) => Err(format!("unsupported integer setting {}", other.inspect())),
    }
}

impl super::NativeCop for ExtraSpacing {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        let mut cfg = Cfg {
            allow_for_alignment: truthy("AllowForAlignment"),
            allow_before_trailing_comments: truthy("AllowBeforeTrailingComments"),
            force_equal_sign_alignment: truthy("ForceEqualSignAlignment"),
            max_line_length: None,
            tab_width: 2,
        };
        if cfg.force_equal_sign_alignment {
            if config.cop_enabled_in_config("Layout/LineLength") {
                let ll = config.for_cop_owned("Layout/LineLength");
                cfg.max_line_length = Some(int_or(ll.get("Max"))?.unwrap_or(120));
            }
            let style = config.for_cop_owned("Layout/IndentationStyle");
            let width = config.for_cop_owned("Layout/IndentationWidth");
            cfg.tab_width = match int_or(style.get("IndentationWidth"))? {
                Some(w) => w,
                None => match int_or(cop_config.get("IndentationWidth"))? {
                    Some(w) => w,
                    None => int_or(width.get("Width"))?.unwrap_or(2),
                },
            };
        }
        Ok(Box::new(cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// `processed_source.blank?`: Parser has no AST (no statements).
fn blank(root: &Node<'_>) -> bool {
    root.as_program_node()
        .is_some_and(|p| p.statements().body().iter().next().is_none())
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    if blank(&file.parse.node()) {
        return vec![];
    }
    let a = Alignment::new(file);
    let mut c = Checker::new(file, &a, cfg);
    let n = a.toks.len();
    for i in 1..n {
        c.check_tokens(i - 1, i);
    }
    c.offenses
}

#[derive(Default)]
struct Profile {
    by_column: HashMap<usize, Vec<(usize, i64)>>,
    typed: HashMap<(usize, Kind), (Vec<usize>, Vec<i64>)>,
}

struct Checker<'a, 'f, 'c> {
    file: &'a FileContext<'c>,
    src: &'a crate::source::SourceFile,
    a: &'a Alignment<'f>,
    cfg: &'a Cfg,
    aligned_comments: HashSet<usize>,
    corrected: HashSet<usize>,
    group_profiles: HashMap<usize, Profile>,
    verdicts: HashMap<(usize, usize, Kind), bool>,
    tokens_by_line: Vec<Vec<usize>>,
    ignored_ranges: OnceCell<Vec<(usize, usize)>>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'a, 'f, 'c> Checker<'a, 'f, 'c> {
    fn new(file: &'a FileContext<'c>, a: &'a Alignment<'f>, cfg: &'a Cfg) -> Self {
        let src = file.source;
        // `aligned_locations(processed_source.comments.map(&:loc))`.
        let comments: Vec<usize> = a.comment_tokens().collect();
        let mut aligned_comments = HashSet::new();
        for w in comments.windows(2) {
            let (p1, p2) = (a.pos(w[0]), a.pos(w[1]));
            if p1.col == p2.col {
                aligned_comments.insert(p1.line);
                aligned_comments.insert(p2.line);
            }
        }
        // `processed_source.tokens.group_by(&:line)`.
        let n = a.toks.len();
        let max_line = (0..n).map(|i| a.pos(i).line).max().unwrap_or(0);
        let mut tokens_by_line = vec![Vec::new(); max_line + 1];
        for i in 0..n {
            tokens_by_line[a.pos(i).line].push(i);
        }
        Checker {
            file,
            src,
            a,
            cfg,
            aligned_comments,
            corrected: HashSet::new(),
            group_profiles: HashMap::new(),
            verdicts: HashMap::new(),
            tokens_by_line,
            ignored_ranges: OnceCell::new(),
            seen: HashSet::new(),
            offenses: vec![],
        }
    }

    fn rng(&self, i: usize) -> Rng {
        let t = &self.a.toks.as_slice()[i];
        Rng {
            begin: t.begin,
            end: t.end,
        }
    }

    /// Adds an offense whose correction is `edits` (each a
    /// `Corrector#replace`) or, when given, `corrector`.
    fn add(
        &mut self,
        begin: usize,
        end: usize,
        message: &str,
        edits: Vec<Edit>,
        corrector: Option<Corrector>,
    ) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        // An empty corrector is no correction (`Base#correct`).
        let corrector = corrector.filter(|c| !c.is_empty());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: !edits.is_empty() || corrector.is_some(),
            edits,
            corrector,
            ..Default::default()
        });
    }

    fn check_tokens(&mut self, t1: usize, t2: usize) {
        let tok2 = &self.a.toks.as_slice()[t2];
        if tok2.kind == Kind::tNL {
            return;
        }
        if self.cfg.force_equal_sign_alignment && self.a.is_assignment_token(t2) {
            self.check_assignment(t2);
        } else {
            self.check_other(t1, t2);
        }
    }

    fn check_assignment(&mut self, token: usize) {
        if self.a.aligned_with_preceding_equals_operator(token) != EqualsAlignment::No {
            return;
        }
        let line = self.a.pos(token).line;
        let (tokens, align_to) = self.equal_sign_alignment(line);
        if self.exceeds_max_line_length(&tokens, align_to) {
            return;
        }
        let r = self.rng(token);
        if self.seen.contains(&(r.begin, r.end)) {
            return;
        }
        // `add_offense` skips the corrector block on a disabled line.
        if !self.file.enabled_line(COP_NAME, line - 1) {
            self.add(r.begin, r.end, MSG_UNALIGNED_ASGN, vec![], None);
            return;
        }
        // `align_equal_sign` for each token, in order. Upstream's
        // `assignment_tokens` holds one token per line, so the calls never
        // clobber each other.
        let mut corrector = Corrector::new(self.src.raw.len());
        for &t in &tokens {
            if !self.corrected.insert(t) {
                continue;
            }
            let diff = align_to - self.a.pos(t).last_col as i64;
            let tok = &self.a.toks.as_slice()[t];
            let (tb, te) = (tok.begin, tok.end);
            let res = if diff > 0 {
                // `corrector.insert_before(token.pos, ' ' * diff)`.
                corrector.insert_before(tb, te, vec![b' '; diff as usize])
            } else if diff < 0 {
                // `corrector.remove_preceding(token.pos, -diff)`; the
                // preceding characters are spaces (see `align_column`).
                corrector.remove(tb - (-diff) as usize, tb)
            } else {
                Ok(())
            };
            debug_assert!(res.is_ok(), "{COP_NAME}: {res:?}");
        }
        self.add(r.begin, r.end, MSG_UNALIGNED_ASGN, vec![], Some(corrector));
    }

    fn equal_sign_alignment(&self, line: usize) -> (Vec<usize>, i64) {
        let last = self.a.lines_len();
        let mut lines = self.a.relevant_assignment_lines(LineRange::downto(line, 1));
        lines.extend(
            self.a
                .relevant_assignment_lines(LineRange::upto(line, last)),
        );
        let lines: HashSet<usize> = lines.into_iter().collect();
        let tokens: Vec<usize> = self
            .a
            .assignment_tokens()
            .iter()
            .copied()
            .filter(|&t| lines.contains(&self.a.pos(t).line))
            .collect();
        let align_to = tokens
            .iter()
            .map(|&t| self.align_column(t))
            .max()
            .unwrap_or(0);
        (tokens, align_to)
    }

    /// `align_column`: the token's last column once the spaces before it
    /// are gone, plus one.
    fn align_column(&self, t: usize) -> i64 {
        let p = self.a.pos(t);
        let spaces = self.a.line(p.line).map_or(0, |l| {
            let leading = l.slice(0, p.col).unwrap_or(&[]);
            leading.iter().rev().take_while(|&&b| b == b' ').count()
        });
        p.last_col as i64 - spaces as i64 + 1
    }

    fn exceeds_max_line_length(&self, tokens: &[usize], align_to: i64) -> bool {
        let Some(max) = self.cfg.max_line_length else {
            return false;
        };
        tokens.iter().any(|&t| {
            let p = self.a.pos(t);
            let padding = align_to - p.last_col as i64;
            padding > 0 && self.line_length(p.line) + padding > max
        })
    }

    /// `line_length(token.pos.source_line)`.
    fn line_length(&self, line: usize) -> i64 {
        let Some(l) = self.a.buffer_lines().get(line - 1) else {
            return 0;
        };
        let bytes = l.bytes();
        let index = if bytes.first().is_some_and(|&b| b != b'\t') {
            0
        } else {
            bytes.iter().position(|&b| b != b'\t').unwrap_or(0)
        };
        l.char_len() as i64 + index as i64 * (self.cfg.tab_width - 1)
    }

    fn check_other(&mut self, t1: usize, t2: usize) {
        let tok2 = &self.a.toks.as_slice()[t2];
        if self.cfg.allow_before_trailing_comments && self.a.toks.text(tok2).starts_with(b"#") {
            return;
        }
        let (p1, p2) = (*self.a.pos(t1), *self.a.pos(t2));
        // extra_space_range
        if p1.line != p2.line {
            return;
        }
        if (p2.begin_c as i64 - 1) <= p1.end_c as i64 {
            return;
        }
        if self.cfg.allow_for_alignment && self.aligned_tok(t1, t2) {
            return;
        }
        let begin = self.a.toks.as_slice()[t1].end;
        let b2 = tok2.begin;
        let end = if self.src.raw[b2 - 1] < 0x80 {
            b2 - 1
        } else {
            self.src.byte_at(p2.line - 1, p2.col - 1)
        };
        if self.ignored_range(begin) {
            return;
        }
        let edits = vec![Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        }];
        // `corrector.remove(range)`.
        self.add(begin, end, MSG_UNNECESSARY, edits, None);
    }

    fn aligned_tok(&mut self, prev: usize, token: usize) -> bool {
        let tok = &self.a.toks.as_slice()[token];
        if tok.comment() {
            return self.aligned_comments.contains(&self.a.pos(token).line);
        }
        let kind = tok.kind;
        self.a.aligned_with_something(self.rng(token))
            && (assignment_or_comparison(kind) || self.spacing_varies(prev, token))
    }

    fn group_profile(&mut self, line: usize) -> usize {
        let (gid, group) = self.a.alignment_lines(line);
        if !self.group_profiles.contains_key(&gid) {
            let mut p = Profile::default();
            for &l in group.iter() {
                if let Some(toks) = self.tokens_by_line.get(l) {
                    for w in toks.windows(2) {
                        let (pp, pt) = (self.a.pos(w[0]), self.a.pos(w[1]));
                        let spacing = pt.begin_c as i64 - pp.end_c as i64;
                        p.by_column.entry(pt.col).or_default().push((l, spacing));
                        let kind = self.a.toks.as_slice()[w[1]].kind;
                        let e = p.typed.entry((pt.col, kind)).or_default();
                        e.0.push(l);
                        e.1.push(spacing);
                    }
                }
            }
            self.group_profiles.insert(gid, p);
        }
        gid
    }

    fn spacing_varies(&mut self, prev: usize, token: usize) -> bool {
        let p = *self.a.pos(token);
        let kind = self.a.toks.as_slice()[token].kind;
        let gid = self.group_profile(p.line);
        let profile = &self.group_profiles[&gid];
        let col = p.col;
        let empty_typed = (Vec::new(), Vec::new());
        let (lines, spacings) = profile.typed.get(&(col, kind)).unwrap_or(&empty_typed);
        let empty: Vec<(usize, i64)> = Vec::new();
        let entries = profile.by_column.get(&col).unwrap_or(&empty);
        if lines.len() > 1 {
            let key = (gid, col, kind);
            if let Some(&v) = self.verdicts.get(&key) {
                return v;
            }
            let v = distinct(spacings.iter().copied()) > 1
                || distinct_positive(entries) > 1
                || aligned_on_other_column(profile, col, lines);
            self.verdicts.insert(key, v);
            v
        } else if entries.len() > 1 {
            distinct(entries.iter().map(|e| e.1)) > 1
        } else {
            self.nearest_spacing_varies(prev, token)
        }
    }

    fn nearest_spacing_varies(&self, prev: usize, token: usize) -> bool {
        let p = *self.a.pos(token);
        let spacing = p.begin_c as i64 - self.a.pos(prev).end_c as i64;
        let ranges = [
            LineRange::downto(p.line - 1, 1),
            LineRange::upto(p.line + 1, self.a.lines_len()),
        ];
        ranges
            .iter()
            .any(|r| self.nearest_spacing_differs(*r, p.col, spacing))
    }

    fn nearest_spacing_differs(&self, lines: LineRange, col: usize, spacing: i64) -> bool {
        let bounds = self.a.definition_boundary_lines();
        let comments = self.a.aligned_comment_lines();
        for line in lines.iter() {
            if bounds.contains(&line) {
                break;
            }
            if comments.contains(&line) {
                continue;
            }
            if let Some(other) = self.spacing_before_token_at(line, col) {
                return other != spacing;
            }
        }
        false
    }

    fn spacing_before_token_at(&self, line: usize, col: usize) -> Option<i64> {
        let toks = self.tokens_by_line.get(line)?;
        let index = toks.iter().position(|&t| self.a.pos(t).col == col)?;
        if index == 0 {
            return None;
        }
        Some(self.a.pos(toks[index]).begin_c as i64 - self.a.pos(toks[index - 1]).end_c as i64)
    }

    fn ignored_range(&self, start: usize) -> bool {
        self.ignored_ranges
            .get_or_init(|| {
                let mut v = Pairs {
                    idx: self.src.line_index(),
                    ranges: vec![],
                };
                let nodes = self.file.nodes();
                for id in nodes.ids_of_any(&[
                    NodeKind::HashNode,
                    NodeKind::KeywordHashNode,
                    NodeKind::HashPatternNode,
                ]) {
                    let node = nodes.node(id);
                    if let Some(n) = node.as_hash_node() {
                        v.visit_hash(&n);
                    } else if let Some(n) = node.as_keyword_hash_node() {
                        v.visit_keyword_hash(&n);
                    } else if let Some(n) = node.as_hash_pattern_node() {
                        v.visit_hash_pattern(&n);
                    }
                }
                v.ranges
            })
            .iter()
            .any(|&(b, e)| b <= start && start < e)
    }
}

fn distinct(it: impl Iterator<Item = i64>) -> usize {
    let s: HashSet<i64> = it.collect();
    s.len()
}

fn distinct_positive(entries: &[(usize, i64)]) -> usize {
    let s: HashSet<i64> = entries.iter().map(|e| e.1).filter(|&s| s > 0).collect();
    s.len()
}

/// `aligned_on_other_column?`.
fn aligned_on_other_column(profile: &Profile, col: usize, lines: &[usize]) -> bool {
    let set: HashSet<usize> = lines.iter().copied().collect();
    profile.by_column.iter().any(|(&c, entries)| {
        if c == col {
            return false;
        }
        distinct(entries.iter().filter(|(l, _)| set.contains(l)).map(|e| e.1)) > 1
    })
}

/// `ignored_ranges`: from each `pair`'s key to its value, in hashes (and
/// hash patterns) that span lines.
struct Pairs<'i> {
    idx: &'i crate::source::LineIndex,
    ranges: Vec<(usize, usize)>,
}

impl Pairs<'_> {
    /// Adds the pairs among `elements` when the parent's span
    /// (`begin...end`, byte offsets) is not on one line.
    fn add(&mut self, begin: usize, end: usize, elements: &NodeList<'_>) {
        if self.idx.line_of(begin) == self.idx.line_of(end) {
            return;
        }
        for e in elements.iter() {
            if let Some(pair) = e.as_assoc_node() {
                self.pair(&pair);
            }
        }
    }

    fn pair(&mut self, pair: &AssocNode<'_>) {
        let key_end = pair.key().location().end() as usize;
        let value_begin = pair.value().location().start() as usize;
        self.ranges.push((key_end, value_begin));
    }
}

impl Pairs<'_> {
    fn visit_hash(&mut self, node: &HashNode<'_>) {
        let loc = node.location();
        self.add(loc.start() as usize, loc.end() as usize, &node.elements());
    }

    fn visit_keyword_hash(&mut self, node: &KeywordHashNode<'_>) {
        let loc = node.location();
        self.add(loc.start() as usize, loc.end() as usize, &node.elements());
    }

    fn visit_hash_pattern(&mut self, node: &HashPatternNode<'_>) {
        let elements = node.elements();
        if node.constant().is_some() {
            // `Foo(a: 1)`: Parser's `hash_pattern` sits inside a
            // `const_pattern` and spans only its elements (and `**rest`),
            // not `Foo(...)`.
            let first = elements.iter().next().map(|e| e.location().start());
            let last = node
                .rest()
                .or_else(|| elements.iter().last())
                .map(|e| e.location().end());
            if let (Some(first), Some(last)) = (first, last) {
                self.add(first as usize, last as usize, &elements);
            }
        } else {
            let loc = node.location();
            self.add(loc.start() as usize, loc.end() as usize, &elements);
        }
    }
}

#[cfg(test)]
mod tests;
