//! `Style/RedundantLineContinuation`, on the source text, the token stream
//! and a reparse, as upstream.
//!
//! Upstream scans the root node's source range for `\` + newline, drops
//! the matches inside a comment, joining two string literals on adjacent
//! lines, overlapping a `tSTRING`/`tSTRING_CONTENT` token, or ending a line
//! that starts with `.`/`&.` before a blank line, and keeps those whose
//! correction (removing the `\`) reparses to the same AST
//! (`ReparsedEquivalence`, `oversized: :verify`; see
//! [`super::mixins::reparsed_equivalence`], here with `ignore_layout`: the
//! Parser AST records no whitespace). Then, separately, a `\` ending the
//! root node's last line, verified the same way.
//!
//! Upstream quirks reproduced:
//!
//! * The reparse scope of the trailing `\` is the root node itself when the
//!   root is a `def`/`class`/`module`/`sclass` (`reparse_scope` never checks
//!   that the root contains the range); its fragment, cut off by the
//!   correction's length delta, then fails to parse (no offense).
//! * The trailing range is the last character of the line as
//!   `Buffer#line_range` has it, which is a CR before the line's LF when the
//!   line ends in `\` + CR (`Buffer#source_lines` chomps the CR).

use super::nodes::{Kind as NodeKind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Kind, Token, Tokens};
use ruby_prism::Node;

use super::mixins::reparsed_equivalence as re;

pub const COP_NAME: &str = "Style/RedundantLineContinuation";

const MSG: &str = "Redundant line continuation.";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantLineContinuation),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A: spec corpus, default+src repos (96 offenses), rubocop spec suite (50), ~160 hand-written edge cases (operators, chains, heredocs, comments, `__END__`, CRLF, ISO-8859-1/Shift_JIS, whitespace lines before leading dots) at Ruby 2.7/3.0/3.1/3.3 (both engines)/3.4/4.0; ReparsedEquivalence emulated on Prism trees (mixins::reparsed_equivalence, ignore_layout, Parser's leading-dot lookahead under parser_whitequark)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantLineContinuation;

struct Configured {
    safe: bool,
    parser: re::Parser,
}

impl super::NativeCop for RedundantLineContinuation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            parser: re::Parser::for_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

const OPTIONS: re::Options = re::Options {
    oversized_verify: true,
    ignore_layout: true,
};

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let root = file.parse.node();
        let Some(program) = root.as_program_node() else {
            return vec![];
        };
        let body: Vec<Node<'_>> = program.statements().body().iter().collect();
        // `processed_source.ast` and its source range.
        let (Some(first), Some(last)) = (body.first(), body.last()) else {
            return vec![];
        };
        let ast_begin = first.location().start() as usize;
        let ast_end = last.location().end() as usize;
        // The Parser root, when it is a reparse scope itself.
        let root_scope = (body.len() == 1 && is_scope(first)).then(|| range_of(first));

        let source = file.source;
        let buffer = source.buffer_source();
        let (buf, map): (&[u8], Option<&[u32]>) = match &buffer {
            Some((b, m)) => (b, Some(m)),
            None => (&source.raw, None),
        };
        let to_raw = |p: usize| map.map_or(p, |m| m[p] as usize);
        let to_buf = |r: usize| map.map_or(r, |m| m.partition_point(|&x| (x as usize) < r));

        let comments: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| (c.location().start() as usize, c.location().end() as usize))
            .collect();
        let within_comment =
            |b: usize, e: usize| comments.iter().any(|&(cb, ce)| overlaps(cb, ce, b, e));

        let tokens = file.tokens();
        let index = source.line_index();
        let string_contents: Vec<(usize, usize)> = tokens
            .as_slice()
            .iter()
            .filter(|t| matches!(t.kind, Kind::tSTRING | Kind::tSTRING_CONTENT))
            .map(|t| (t.begin, t.end))
            .collect();

        // line_continuation_candidates
        let mut scopes = ScopeFinder {
            ranges: vec![],
            found: vec![],
        };
        let mut candidates = vec![];
        let (from, to) = (to_buf(ast_begin), to_buf(ast_end));
        let mut p = from;
        while p + 1 < to {
            if buf[p] == b'\\' && buf[p + 1] == b'\n' {
                let (b, e) = (to_raw(p), to_raw(p + 2));
                p += 2;
                if within_comment(b, e) || implicit_string_concatenation(tokens, index, b, e) {
                    continue;
                }
                if string_contents
                    .iter()
                    .any(|&(tb, te)| overlaps(tb, te, b, e))
                {
                    continue;
                }
                if leading_dot_method_chain_with_blank_line(source, index.line_of(b)) {
                    continue;
                }
                candidates.push((b, e));
            } else {
                p += 1;
            }
        }
        scopes.ranges = candidates.clone();
        scopes.found = vec![None; candidates.len()];
        if !candidates.is_empty() {
            scopes.run(file.nodes());
        }
        let items: Vec<re::Item> = candidates
            .iter()
            .zip(&scopes.found)
            .map(|(&(begin, _), found)| re::Item {
                // The correction: `remove_leading(range, 1)`.
                begin,
                end: begin + 1,
                scope: found.or(root_scope),
            })
            .collect();

        let mut offenses = vec![];
        for it in re::verified_by_reparse_with(source, self.parser, &items, OPTIONS) {
            let i = candidates.partition_point(|c| c.0 < it.begin);
            offenses.push(self.offense(it.begin, candidates[i].1));
        }

        // inspect_end_of_ruby_code_line_continuation
        let last_line0 = index.line_of(ast_end);
        let line_text = source.line_text(last_line0);
        if line_text.ends_with('\\') {
            // trailing_line_continuation_range: the last character before
            // the line's LF in the buffer (or the buffer's end).
            let line_end = buf[to_buf(index.line_start(last_line0))..]
                .iter()
                .position(|&c| c == b'\n')
                .map_or(buf.len(), |i| i + to_buf(index.line_start(last_line0)));
            if line_end > 0 {
                // An ASCII `\` or CR: the line's text ends in `\`.
                let cb = line_end - 1;
                let (b, e) = (to_raw(cb), to_raw(line_end));
                if !within_comment(b, e) {
                    let mut scope = ScopeFinder {
                        ranges: vec![(b, e)],
                        found: vec![None],
                    };
                    scope.run(file.nodes());
                    // `remove_trailing(range, 1)`: the whole one-character range.
                    let item = re::Item {
                        begin: b,
                        end: e,
                        scope: scope.found[0].or(root_scope),
                    };
                    if !re::verified_by_reparse_with(source, self.parser, &[item], OPTIONS)
                        .is_empty()
                    {
                        offenses.push(self.offense(b, e));
                    }
                }
            }
        }
        offenses
    }
}

impl Configured {
    /// The offense at `begin..end`, corrected by removing its first
    /// character (`remove_leading(range, 1)`; the trailing range is one
    /// character, so `remove_trailing(range, 1)` is the same edit).
    fn offense(&self, begin: usize, end: usize) -> Offense {
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end: begin + 1,
                replacement: vec![],
                replacement_json: None,
            }]),
        );
        o.correction_safe = self.safe;
        o
    }
}

/// `Parser::Source::Range#overlaps?` for a non-empty `b..e`.
fn overlaps(ab: usize, ae: usize, b: usize, e: usize) -> bool {
    ab < e && b < ae
}

fn is_scope(node: &Node<'_>) -> bool {
    node.as_def_node().is_some()
        || node.as_class_node().is_some()
        || node.as_module_node().is_some()
        || node.as_singleton_class_node().is_some()
}

fn range_of(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `reparse_scope` for each range: the innermost `def`/`defs`/`class`/
/// `module`/`sclass` containing it (the root's own case is the caller's).
struct ScopeFinder {
    ranges: Vec<(usize, usize)>,
    found: Vec<Option<(usize, usize)>>,
}

impl ScopeFinder {
    /// The scopes in walk order (those ruby-prism's visitor enters through
    /// `visit_branch_node_enter`, as the old walk saw them).
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[
            NodeKind::DefNode,
            NodeKind::ClassNode,
            NodeKind::ModuleNode,
            NodeKind::SingletonClassNode,
        ]) {
            if nodes.entered(id) {
                self.scope(nodes.node(id));
            }
        }
    }

    fn scope(&mut self, node: &Node<'_>) {
        let (s, e) = range_of(node);
        // Ranges are sorted: only those inside this node can change.
        let lo = self.ranges.partition_point(|r| r.0 < s);
        for i in lo..self.ranges.len() {
            let (b, re) = self.ranges[i];
            if b >= e {
                break;
            }
            if re <= e {
                self.found[i] = Some((s, e));
            }
        }
    }
}

/// Ruby's `bsearch_index` (find-minimum mode) over `0..len`.
fn bsearch(len: usize, pred: impl Fn(usize) -> bool) -> Option<usize> {
    let (mut low, mut high) = (0, len);
    let mut satisfied = false;
    while low < high {
        let mid = low + (high - low) / 2;
        if pred(mid) {
            satisfied = true;
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    satisfied.then_some(low)
}

/// `implicit_string_concatenation?`: a string literal ends on the line of
/// the `\` and another begins on the next line.
fn implicit_string_concatenation(
    tokens: &Tokens<'_>,
    index: &crate::source::LineIndex,
    begin: usize,
    end: usize,
) -> bool {
    let n = tokens.len();
    let line = index.line_of(begin);
    // last_token_before
    let before = bsearch(n, |i| tokens.sorted_at(i).end > begin)
        .filter(|&i| i > 0)
        .map(|i| tokens.sorted_at(i - 1));
    let ending = |t: &Token| {
        matches!(t.kind, Kind::tSTRING | Kind::tSTRING_END) && index.line_of(t.end) == line
    };
    if !before.is_some_and(ending) {
        return false;
    }
    // first_token_after
    let after = bsearch(n, |i| tokens.sorted_at(i).begin >= end).map(|i| tokens.sorted_at(i));
    after.is_some_and(|t| {
        matches!(t.kind, Kind::tSTRING | Kind::tSTRING_BEG) && index.line_of(t.begin) == line + 1
    })
}

/// Ruby's `String#strip`: ASCII whitespace and NUL.
fn strip(s: &str) -> &str {
    s.trim_matches(|c: char| matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | '\0'))
}

/// `leading_dot_method_chain_with_blank_line?` for a `\` on the 0-based
/// `line0`.
fn leading_dot_method_chain_with_blank_line(
    source: &crate::source::SourceFile,
    line0: usize,
) -> bool {
    let text = source.line_text(line0);
    let t = strip(&text);
    if !(t.starts_with('.') || t.starts_with("&.")) {
        return false;
    }
    strip(&source.line_text(line0 + 1)).is_empty()
}
