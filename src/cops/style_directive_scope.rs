//! `Style/DirectiveScope`: a `disable`/`enable` pair, an `enable`/`disable`
//! pair or a signed `push`/`pop` that wraps exactly one statement, which the
//! next-statement forms (`disable-next`, `enable-next`, `next`) say tighter.
//!
//! There is no AST work: upstream reads `processed_source.comment_config`
//! (the disabled line ranges, `comment_only_line?`, `statement_scope_after`),
//! which is the runner's [`CommentConfig`] here ([`FileContext::comment_config`]).
//! Ranges remember the directive that opened them, standing in for
//! upstream's `range.directive.comment.equal?(...)` identity checks.
//!
//! Upstream quirks reproduced:
//! - `processed_source.comment_at_line` is keyed by a comment's first line,
//!   and the closing directive is whatever comment starts on the closing
//!   line; an `enable-next` there counts as the `enable` of a pair.
//! - An `enable` whose names expand to no cop (`enable Lint/Syntax`) passes
//!   `closed_open_disables?` (`all?` of nothing).
//! - An `enable` line that both closes one pair and opens the next
//!   (`disable`/stmt/`enable`/stmt/`disable`) gives two offenses whose
//!   corrections clobber: under autocorrection upstream's `merge!` raises
//!   `ClobberingError` out of `on_new_investigation`, so the second offense
//!   and every later one in the file are lost, and the error is reported
//!   without a node location ([`clobber_abort`]).
//!
//! Not reproduced: the stderr "no department given" warning upstream's
//! `qualified_name` prints a second time (after `CommentConfig`'s) for a
//! bare cop name in an `enable`/`disable` pair; a native cop has no channel
//! for warnings. Offenses and corrections are unaffected.
//!
//! Upstream builds both replacements from `comment.text`, which comes from
//! Parser's buffer: re-encoded to UTF-8 for a magic-comment encoding such as
//! ISO-8859-1 or Shift_JIS, raw bytes for binary and UTF-8 sources. The
//! comments are read the same way here ([`SourceFile::buffer_bytes`]), so
//! the replacements match the unchanged source the corrector writes around
//! them.

use crate::config::{Config, CopConfig};
use crate::cops::{ConfiguredCop, CopError, FileContext, NativeCop, util};
use crate::corrector::Corrector;
use crate::directives::{self, CommentConfig, CopIndex, DirRef, DirectiveComment, Mode, POS_INF};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use regex::bytes::Regex;
use std::collections::HashMap;
use std::sync::LazyLock;

pub const COP_NAME: &str = "Style/DirectiveScope";

pub const COP: super::Cop = super::Cop {
    native: Some(&DirectiveScope),
    status: super::Status::Verified,
    notes: "Reads the runner's CommentConfig. 0 diffs: spec corpus (6), 5 repos own+default \
            config (76), Enabled: true and TargetRubyVersion 3.4 variants (118 incl. edge \
            fixtures: pairs, push/pop +/-, nesting, all, departments, unknown cops, \
            enable-next, =begin, CRLF, reasons), ISO-8859-1/Shift_JIS/UTF-8 LF+CRLF \
            fixtures (-A byte-identical); difftest -a/-A rails/mastodon/discourse and -A \
            rubocop specs (47) 0 diffs; upstream ClobberingError abort reproduced. Not \
            reproduced: the stderr 'no department given' warning upstream's \
            `qualified_name` prints again for a bare cop name in an `enable`/`disable` pair",
};

const MSG_ENABLE_PAIR: &str =
    "Use `enable-next` instead of an `enable`/`disable` pair around a single statement.";

static DISABLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\bdisable\b").expect("disable regex"));
static TODO_RE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\btodo\b").expect("todo regex"));
static ENABLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\benable\b").expect("enable regex"));

/// The native-cop hook ([`super::NativeCop`]).
pub struct DirectiveScope;

pub struct Cfg {
    index: CopIndex,
}

impl NativeCop for DirectiveScope {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            index: CopIndex::new(config.registry_names()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// One file's investigation.
struct Run<'a> {
    cfg: &'a Cfg,
    /// `processed_source.file_path`
    path: String,
    cc: &'a CommentConfig,
    source: &'a SourceFile,
    /// `processed_source.comment_index`: first line -> comment (last wins).
    comment_index: HashMap<i64, directives::Comment>,
    /// `statement_scope_after(line)` of each candidate directive's line.
    scopes: HashMap<i64, Option<(i64, i64)>>,
}

impl ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let Some(cc) = file.comment_config else {
            return vec![];
        };
        let dirs = cc.directives();
        let comment_only =
            |d: &DirectiveComment| d.line >= 1 && cc.comment_only_line0((d.line - 1) as usize);
        // `on_new_investigation`: the directives on comment-only lines that
        // one of the three checks looks at.
        let candidates: Vec<usize> = (0..dirs.len())
            .filter(|&i| {
                let d = &dirs[i];
                comment_only(d) && (plain_disable(d) || signed_push(d) || plain_enable(d))
            })
            .collect();
        if candidates.is_empty() {
            return vec![];
        }
        let lines = file.source.line_index();
        let mut comment_index = HashMap::new();
        for c in directives::comments(file.parse) {
            comment_index.insert(lines.line_of(c.begin) as i64 + 1, c);
        }
        let scope_lines: Vec<i64> = candidates.iter().map(|&i| dirs[i].line).collect();
        let scopes = scope_lines
            .iter()
            .copied()
            .zip(cc.statement_scopes_after(file.parse, &scope_lines))
            .collect();
        let run = Run {
            cfg: self,
            path: file.path.to_string_lossy().into_owned(),
            cc,
            source: file.source,
            comment_index,
            scopes,
        };
        let mut out = vec![];
        for i in candidates {
            let d = &dirs[i];
            let found = if plain_disable(d) {
                run.check_pair(i, d)
            } else if signed_push(d) {
                run.check_push_pop(d)
            } else {
                run.check_enable_pair(d)
            };
            out.extend(found);
        }
        if file.autocorrect {
            clobber_abort(file, &mut out);
        }
        out
    }
}

/// Upstream merges each offense's corrector into the cop's as it adds the
/// offense (`add_offense` -> `apply_correction` -> `merge!`), skipping
/// offenses a directive disables. A merge that clobbers (an `enable` both
/// closing one pair and opening the next) raises `ClobberingError` out of
/// `on_new_investigation`: that offense and every later one are lost, and
/// the Commissioner reports the error with no node location.
fn clobber_abort(file: &FileContext<'_>, out: &mut Vec<Offense>) {
    let len = file.source.raw.len();
    let mut merged = Corrector::new(len);
    for n in 0..out.len() {
        let o = &out[n];
        if !file.enabled_lines(COP_NAME, o.begin, o.end) {
            continue;
        }
        let mut c = Corrector::new(len);
        for e in &o.edits {
            // An offense's own edits never overlap.
            let _ = c.replace(e.begin, e.end, e.replacement.clone());
        }
        if merged.merge(&c).is_err() {
            file.cop_error(CopError {
                cop: COP_NAME,
                line: None,
                column: None,
                class: "Parser::ClobberingError".into(),
                message: "Parser::Source::TreeRewriter detected clobbering".into(),
            });
            out.truncate(n);
            return;
        }
    }
}

/// `plain_disable?`
fn plain_disable(d: &DirectiveComment) -> bool {
    d.disabled() && !d.disable_next()
}

/// `plain_enable?`
fn plain_enable(d: &DirectiveComment) -> bool {
    d.enabled() && !d.enable_next() && !d.all_cops()
}

/// `signed_push?`
fn signed_push(d: &DirectiveComment) -> bool {
    d.push() && !d.signed_args().is_empty()
}

fn sorted_raw_names(d: &DirectiveComment) -> Vec<String> {
    let mut names = d.raw_cop_names();
    names.sort();
    names
}

impl Run<'_> {
    fn comment_only_line(&self, line: i64) -> bool {
        line < 1 || self.cc.comment_only_line0((line - 1) as usize)
    }

    /// `comment.text`: the comment as Parser's buffer holds it.
    fn comment_text(&self, c: directives::Comment) -> Vec<u8> {
        let mut text = vec![];
        self.source.buffer_bytes(c.begin, c.end, &mut text);
        text
    }

    /// `DirectiveComment.new(comment)`, parsed from [`Self::comment_text`].
    fn buffer_directive(&self, c: directives::Comment, line: i64) -> DirectiveComment {
        DirectiveComment::new(Some(c), self.comment_text(c), line)
    }

    /// `processed_source.comment_at_line(line)` as a `DirectiveComment`.
    fn directive_at_line(&self, line: i64) -> Option<DirectiveComment> {
        let c = *self.comment_index.get(&line)?;
        Some(self.buffer_directive(c, line))
    }

    /// The index of `d`'s comment among the config's directives.
    fn dir_ref(&self, d: &DirectiveComment) -> Option<DirRef> {
        self.cc
            .directives()
            .iter()
            .position(|x| x.comment == d.comment)
            .map(DirRef::Comment)
    }

    fn offense(&self, d: &DirectiveComment, message: String, edits: Vec<Edit>) -> Offense {
        let c = d.comment.expect("a source directive");
        util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            c.begin,
            c.end,
            Some(edits),
        )
    }

    /// `corrector.replace(directive.comment, text.sub(re, with))`.
    fn sub_edit(&self, d: &DirectiveComment, re: &Regex, with: &[u8]) -> Edit {
        let c = d.comment.expect("a source directive");
        let mut text = self.comment_text(c);
        if let Some(m) = re.find(&text) {
            text.splice(m.start()..m.end(), with.iter().copied());
        }
        replace_edit(c, text)
    }

    /// `remove_line`
    fn remove_line(&self, d: &DirectiveComment) -> Edit {
        let c = d.comment.expect("a source directive");
        util::whole_lines_removal(&self.source.raw, c.begin, c.end)
    }

    /// `wraps_single_statement?`
    fn wraps_single_statement(&self, d: &DirectiveComment, closing_line: i64) -> bool {
        matches!(
            self.scopes.get(&d.line).copied().flatten(),
            Some((begin, end)) if begin == d.line + 1 && end + 1 == closing_line
        )
    }

    /// `check_pair`
    fn check_pair(&self, i: usize, d: &DirectiveComment) -> Option<Offense> {
        let enable = self.single_statement_closing_directive(i, d)?;
        if !enable.enabled() || sorted_raw_names(&enable) != sorted_raw_names(d) {
            return None;
        }
        let (mode, re): (&str, &Regex) = match d.mode {
            Some(Mode::Todo) => ("todo", &TODO_RE),
            _ => ("disable", &DISABLE_RE),
        };
        let message = format!(
            "Use `{mode}-next` instead of a `{mode}`/`enable` pair around a single statement."
        );
        let edits = vec![
            self.sub_edit(d, re, format!("{mode}-next").as_bytes()),
            self.remove_line(&enable),
        ];
        Some(self.offense(d, message, edits))
    }

    /// `single_statement_closing_directive`
    fn single_statement_closing_directive(
        &self,
        i: usize,
        d: &DirectiveComment,
    ) -> Option<DirectiveComment> {
        let closing_line = self.single_closing_line(i)?;
        let closing = self.directive_at_line(closing_line)?;
        self.wraps_single_statement(d, closing_line)
            .then_some(closing)
    }

    /// `single_closing_line`: the one finite line every range opened by
    /// directive `i` ends on.
    fn single_closing_line(&self, i: usize) -> Option<i64> {
        let mut ends: Vec<i64> = vec![];
        for (_, ranges) in self.cc.cop_disabled_line_ranges() {
            for r in ranges {
                if r.directive == DirRef::Comment(i) && !ends.contains(&r.end) {
                    ends.push(r.end);
                }
            }
        }
        match ends[..] {
            [end] if end != POS_INF => Some(end),
            _ => None,
        }
    }

    /// `check_push_pop`
    fn check_push_pop(&self, d: &DirectiveComment) -> Option<Offense> {
        let pop_line = self.balancing_pop_line(d)?;
        if !self.comment_only_line(pop_line) || !self.wraps_single_statement(d, pop_line) {
            return None;
        }
        let pop = self.directive_at_line(pop_line)?;
        let mode = replacement_mode(d);
        let c = d.comment.expect("a source directive");
        let edits = vec![
            replace_edit(c, self.push_replacement(c, d.line)),
            self.remove_line(&pop),
        ];
        let message = format!("Use `{mode}` instead of `push`/`pop` around a single statement.");
        Some(self.offense(d, message, edits))
    }

    /// `push_replacement`, from the push parsed off [`Self::comment_text`].
    /// The reason is spliced in as the buffer's bytes, which are not UTF-8
    /// in a binary source.
    fn push_replacement(&self, c: directives::Comment, line: i64) -> Vec<u8> {
        let d = self.buffer_directive(c, line);
        let mut text = match replacement_mode(&d) {
            "disable-next" => format!("# rubocop:disable-next {}", signed(&d, '-').join(", ")),
            "enable-next" => format!("# rubocop:enable-next {}", signed(&d, '+').join(", ")),
            _ => format!("# rubocop:next {}", d.cops.as_deref().unwrap_or("")),
        }
        .into_bytes();
        if let Some(reason) = reason_bytes(&d) {
            text.extend_from_slice(b" -- ");
            text.extend_from_slice(reason);
        }
        text
    }

    /// `balancing_pop_line`
    fn balancing_pop_line(&self, push: &DirectiveComment) -> Option<i64> {
        let mut depth = 0;
        for d in self.cc.directives() {
            if d.line <= push.line {
                continue;
            }
            if d.push() {
                depth += 1;
            } else if d.pop() {
                if depth == 0 {
                    return Some(d.line);
                }
                depth -= 1;
            }
        }
        None
    }

    /// `check_enable_pair`
    fn check_enable_pair(&self, d: &DirectiveComment) -> Option<Offense> {
        let closing = self.enable_pair_closing(d)?;
        let edits = vec![
            self.sub_edit(d, &ENABLE_RE, b"enable-next"),
            self.remove_line(&closing),
        ];
        Some(self.offense(d, MSG_ENABLE_PAIR.to_string(), edits))
    }

    /// `enable_pair_closing`
    fn enable_pair_closing(&self, d: &DirectiveComment) -> Option<DirectiveComment> {
        let (begin, end) = self.scopes.get(&d.line).copied().flatten()?;
        if begin != d.line + 1 {
            return None;
        }
        let closing = self.re_disable_below(d, end + 1)?;
        self.closed_open_disables(d, &closing).then_some(closing)
    }

    /// `re_disable_below`
    fn re_disable_below(&self, d: &DirectiveComment, line: i64) -> Option<DirectiveComment> {
        if !self.comment_only_line(line) {
            return None;
        }
        let closing = self.directive_at_line(line)?;
        if !closing.disabled() || closing.disable_next() {
            return None;
        }
        (sorted_raw_names(&closing) == sorted_raw_names(d)).then_some(closing)
    }

    /// `closed_open_disables?`
    fn closed_open_disables(&self, d: &DirectiveComment, closing: &DirectiveComment) -> bool {
        let closing_ref = self.dir_ref(closing);
        d.cop_names(&self.cfg.index).iter().all(|cop| {
            let mut warnings = vec![];
            let Ok(name) = directives::qualified_cop_name(
                &self.cfg.index,
                cop.trim(),
                &self.path,
                &mut warnings,
            ) else {
                return false;
            };
            let Some(ranges) = self.cc.disabled_ranges_for(&name) else {
                return false;
            };
            ranges.iter().any(|r| r.end == d.line)
                && ranges.iter().any(|r| Some(r.directive) == closing_ref)
        })
    }
}

/// `replacement_mode`
fn replacement_mode(d: &DirectiveComment) -> &'static str {
    let mut ops: Vec<char> = d.signed_args().into_iter().map(|(op, _)| op).collect();
    ops.sort();
    match ops[..] {
        ['-'] => "disable-next",
        ['+'] => "enable-next",
        _ => "next",
    }
}

/// `directive.signed_args[op]`
fn signed(d: &DirectiveComment, op: char) -> Vec<String> {
    d.signed_args()
        .into_iter()
        .find(|(o, _)| *o == op)
        .map(|(_, names)| names)
        .unwrap_or_default()
}

/// `directive.reason` as the bytes of `d.text` it was read from.
/// [`DirectiveComment::reason`] decodes them lossily; the text after the
/// directive is the reason with only ASCII (blanks and the `--` marker)
/// around it, and ASCII decodes to itself, so the reason's place in that
/// decoded tail gives its place in the bytes.
fn reason_bytes(d: &DirectiveComment) -> Option<&[u8]> {
    let reason = d.reason()?;
    let (_, end) = d.range()?;
    let tail = &d.text[end - d.comment?.begin..];
    let decoded = String::from_utf8_lossy(tail);
    let at = decoded.rfind(reason.as_str())?;
    let after = decoded.len() - at - reason.len();
    Some(&tail[at..tail.len() - after])
}

fn replace_edit(c: directives::Comment, replacement: Vec<u8>) -> Edit {
    Edit {
        begin: c.begin,
        end: c.end,
        replacement,
        replacement_json: None,
    }
}
