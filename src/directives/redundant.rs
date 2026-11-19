//! `Lint/RedundantCopDisableDirective`, run after all other cops on a file
//! (upstream `Runner#add_redundant_disables` and the cop in
//! `lib/rubocop/cop/lint/redundant_cop_disable_directive.rb`).
//!
//! Byte ranges are into the raw source. Corrections treat `\r\n` as one
//! newline, as upstream's CRLF-normalized buffer does.
//!
//! Upstream quirks reproduced:
//! - The previous line of a directive on line 1 is the file's last line
//!   (`source_line(0)` is `fetch(-1)`), so a first-line directive in a file
//!   ending with a newline keeps the newline after it on removal.
//! - Department matching is a plain prefix test (`Lint` matches `LintX/Y`).
//! - A multi-cop directive naming a cop in a form that its qualified name
//!   doesn't contain (`line_length` for `Layout/LineLength`) raises
//!   "Couldn't find ..." upstream; that aborts the pass for the file, keeping
//!   the offenses added before it (`RedundantResult::error`).

use super::comment_config::{CommentConfig, DirRef, DirectiveRange, NEG_INF, POS_INF};
use super::comments::Comment;
use super::directive::{DirectiveComment, LINT_REDUNDANT_DIRECTIVE_COP, is_space, strip};
use super::names::{Badge, similar_cop_name};
use super::registry::{CopRegistry, DirectiveConfig};
use crate::offense::{Edit, Offense, Severity};
use std::collections::HashSet;

const COP_NAME: &str = LINT_REDUNDANT_DIRECTIVE_COP;
const DEPARTMENT_MARKER: &str = "DEPARTMENT";
/// `Runner::REDUNDANT_COP_DISABLE_DIRECTIVE_RULES`
const RULES: [&str; 3] = [COP_NAME, "RedundantCopDisableDirective", "Lint"];

/// The run options the pass depends on.
#[derive(Debug, Clone, Default)]
pub struct RedundantOptions {
    /// `--only` was given (any cops).
    pub only: bool,
    /// `--except`, qualified as `Runner#qualify_option_cop_names` does;
    /// `None` when the option was not given.
    pub except: Option<Vec<String>>,
    /// `--ignore-disable-comments`: the pass's own offenses are never
    /// disabled.
    pub ignore_disable_comments: bool,
}

/// An offense of the pass, and whether a directive disables it (the runner
/// drops those unless it displays suppressed offenses).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectiveOffense {
    pub offense: Offense,
    pub disabled: bool,
}

#[derive(Debug, Clone, Default)]
pub struct RedundantResult {
    /// In the order upstream adds them (unsorted).
    pub offenses: Vec<DirectiveOffense>,
    /// The message of the error that cut the pass short, if any. Upstream
    /// reports it as "An error occurred while
    /// Lint/RedundantCopDisableDirective cop was inspecting <path>".
    pub error: Option<String>,
}

/// Whether upstream runs the pass on the file: `check_for_redundant_disables?`
/// (no `--except` of the cop or `Lint`, no `--only`, some disabled range or
/// detached `next` directive), then the team's roundup of the cop (not
/// excluded for the file, and opted in by a directive or enabled), and the
/// cop's `on_new_investigation` only runs on valid syntax.
pub fn redundant_check_runs(
    cc: &CommentConfig,
    cfg: &dyn DirectiveConfig,
    opts: &RedundantOptions,
    valid_syntax: bool,
) -> bool {
    if let Some(except) = &opts.except
        && except.iter().any(|e| RULES.contains(&e.as_str()))
    {
        return false;
    }
    if cc.cop_disabled_line_ranges().is_empty() && cc.detached_next_directives().is_empty() {
        return false;
    }
    if opts.only {
        return false;
    }
    if cfg.cop_excluded_for_file(COP_NAME) {
        return false;
    }
    if !(cc.cop_opted_in(COP_NAME) || cfg.cop_enabled(COP_NAME)) {
        return false;
    }
    valid_syntax
}

/// Runs the pass. `offenses` are every offense of the file from the other
/// cops, disabled ones included, minus those corrected in this run
/// (`offenses.reject(&:corrected?)`). Call it only when
/// `redundant_check_runs` says so.
pub fn redundant_disables(
    src: &[u8],
    cc: &CommentConfig,
    reg: &dyn CopRegistry,
    cfg: &dyn DirectiveConfig,
    opts: &RedundantOptions,
    offenses: &[Offense],
) -> RedundantResult {
    let checked = offenses
        .iter()
        .map(|o| CheckedOffense {
            cop: o.cop_name.as_str(),
            first: cc.lines.line_of(o.begin),
            last: cc.lines.line_of(o.end),
        })
        .collect();
    let mut pass = Pass {
        src,
        cc,
        reg,
        cfg,
        opts,
        offenses: checked,
        result: RedundantResult::default(),
        locations: HashSet::new(),
    };
    let redundant = pass.each_redundant_disable();
    if let Err(e) = pass.add_offenses(redundant) {
        pass.result.error = Some(e);
    }
    pass.result
}

struct CheckedOffense<'a> {
    cop: &'a str,
    first: i64,
    last: i64,
}

struct Pass<'a> {
    src: &'a [u8],
    cc: &'a CommentConfig,
    reg: &'a dyn CopRegistry,
    cfg: &'a dyn DirectiveConfig,
    opts: &'a RedundantOptions,
    offenses: Vec<CheckedOffense<'a>>,
    result: RedundantResult,
    locations: HashSet<(usize, usize)>,
}

/// directive index -> redundant names, both in insertion order.
type Redundant = Vec<(usize, Vec<String>)>;

fn add_redundant(map: &mut Redundant, d: usize, cop: String) {
    match map.iter_mut().find(|(k, _)| *k == d) {
        Some((_, set)) => {
            if !set.contains(&cop) {
                set.push(cop);
            }
        }
        None => map.push((d, vec![cop])),
    }
}

fn followed_ranges(range: &DirectiveRange, next: &DirectiveRange) -> bool {
    range.end == next.begin
}

impl<'a> Pass<'a> {
    fn directive(&self, i: usize) -> &'a DirectiveComment {
        &self.cc.directives()[i]
    }

    fn each_redundant_disable(&mut self) -> Redundant {
        let mut out: Redundant = Vec::new();
        for &i in self.cc.detached_next_directives() {
            let d = self.directive(i);
            let names: Vec<String> = if d.next() {
                d.signed_args().into_iter().flat_map(|(_, v)| v).collect()
            } else {
                d.raw_cop_names()
            };
            for cop in names {
                add_redundant(&mut out, i, cop);
            }
        }
        for (cop, ranges) in self.cc.cop_disabled_line_ranges() {
            if self.pending_cop_not_run(cop) || self.disabled_by_preview(cop) {
                continue;
            }
            if self.excluded_from_run(cop) {
                continue;
            }
            self.each_already_disabled(cop, ranges, &mut out);
            self.each_line_range(cop, ranges, &mut out);
        }
        out
    }

    fn pending_cop_not_run(&self, cop: &str) -> bool {
        self.reg.cop_exists(cop) && self.cfg.pending_not_enabled(cop)
    }

    fn disabled_by_preview(&self, cop: &str) -> bool {
        self.reg.cop_exists(cop) && self.cfg.disabled_by_preview(cop)
    }

    fn excluded_from_run(&self, cop: &str) -> bool {
        match &self.opts.except {
            Some(except) => Badge::parse(cop).match_name(except),
            None => false,
        }
    }

    fn department_partly_excluded_from_run(&self, department: &str) -> bool {
        let prefix = format!("{department}/");
        self.opts
            .except
            .iter()
            .flatten()
            .any(|n| n == department || n.starts_with(&prefix))
    }

    fn each_line_range(&self, cop: &str, ranges: &[DirectiveRange], out: &mut Redundant) {
        for (i, range) in ranges.iter().enumerate() {
            if self.ignore_offense(range) || self.expected_final_disable(cop, range) {
                continue;
            }
            let Some(d) = self.comment_directive(range.directive) else {
                continue;
            };
            let following = &ranges[i + 1..];
            if let Some(name) = self.find_redundant_directive(cop, d, range, following) {
                add_redundant(out, d, name);
            }
        }
    }

    /// The directive behind a range, unless `skip_directive?` (config-disabled,
    /// `push`, `pop`, `next`).
    fn comment_directive(&self, r: DirRef) -> Option<usize> {
        match r {
            DirRef::Config(_) => None,
            DirRef::Comment(i) => {
                let d = self.directive(i);
                (!(d.push() || d.pop() || d.next())).then_some(i)
            }
        }
    }

    fn find_redundant_directive(
        &self,
        cop: &str,
        d: usize,
        range: &DirectiveRange,
        following: &[DirectiveRange],
    ) -> Option<String> {
        if self.directive(d).disabled_all() {
            return self.find_redundant_all(range, following.first());
        }
        let (begin, end) = self.line_range_through_repeated_disables(cop, range, following);
        if self.department_disabled(cop, d) {
            self.find_redundant_department(cop, begin, end)
        } else {
            self.find_redundant_cop(cop, begin, end)
        }
    }

    fn line_range_through_repeated_disables(
        &self,
        cop: &str,
        range: &DirectiveRange,
        following: &[DirectiveRange],
    ) -> (i64, i64) {
        let mut last = range;
        for r in following {
            if !(followed_ranges(last, r) && self.repeated_disable(cop, r)) {
                break;
            }
            last = r;
        }
        (range.begin, last.end)
    }

    fn repeated_disable(&self, cop: &str, r: &DirectiveRange) -> bool {
        let Some(d) = self.comment_directive(r.directive) else {
            return false;
        };
        !self.directive(d).disabled_all() && !self.department_disabled(cop, d)
    }

    fn each_already_disabled(&self, cop: &str, ranges: &[DirectiveRange], out: &mut Redundant) {
        for pair in ranges.windows(2) {
            let (previous, range) = (&pair[0], &pair[1]);
            if self.ignore_offense(range) || !followed_ranges(previous, range) {
                continue;
            }
            let Some(d) = self.comment_directive(range.directive) else {
                continue;
            };
            if self.directive(d).disabled_all() {
                continue;
            }
            let redundant = if self.department_disabled(cop, d) {
                self.find_redundant_department(cop, range.begin, range.end)
            } else {
                Some(cop.to_string())
            };
            if let Some(name) = redundant {
                add_redundant(out, d, name);
            }
        }
    }

    fn find_redundant_cop(&self, cop: &str, begin: i64, end: i64) -> Option<String> {
        self.no_offense_in(begin, end, |c| c == cop)
            .then(|| cop.to_string())
    }

    fn find_redundant_all(
        &self,
        range: &DirectiveRange,
        next: Option<&DirectiveRange>,
    ) -> Option<String> {
        if self.opts.except.is_some() {
            return None;
        }
        let has_no_next_range = next.is_none_or(|n| !followed_ranges(range, n));
        (has_no_next_range && self.no_offense_in(range.begin, range.end, |_| true))
            .then(|| "all".to_string())
    }

    fn find_redundant_department(&self, cop: &str, begin: i64, end: i64) -> Option<String> {
        let department = cop.split('/').next().unwrap_or("");
        if self.department_partly_excluded_from_run(department) {
            return None;
        }
        self.no_offense_in(begin, end, |c| c.starts_with(department))
            .then(|| format!("{DEPARTMENT_MARKER}{department}"))
    }

    /// `range_with_offense?`, which is true when *no* selected offense
    /// overlaps the lines.
    fn no_offense_in(&self, begin: i64, end: i64, select: impl Fn(&str) -> bool) -> bool {
        !self
            .offenses
            .iter()
            .any(|o| select(o.cop) && o.first <= end && o.last >= begin)
    }

    fn ignore_offense(&self, range: &DirectiveRange) -> bool {
        if range.begin == NEG_INF {
            return true;
        }
        let cover = |r_begin: i64, r_end: i64| {
            r_begin <= range.begin
                && range.begin <= r_end
                && r_begin <= range.end
                && range.end <= r_end
        };
        match self.cc.disabled_ranges_for(COP_NAME) {
            Some(rs) => rs.iter().any(|r| cover(r.begin, r.end)),
            None => cover(0, 0),
        }
    }

    fn expected_final_disable(&self, cop: &str, range: &DirectiveRange) -> bool {
        self.reg.cop_exists(cop) && !self.cfg.cop_enabled(cop) && range.end == POS_INF
    }

    fn department_disabled(&self, cop: &str, d: usize) -> bool {
        let d = self.directive(d);
        d.in_directive_department(self.reg, cop) && !d.overridden_by_department(self.reg, cop)
    }

    // --- Offenses and corrections -------------------------------------

    fn add_offenses(&mut self, redundant: Redundant) -> Result<(), String> {
        for (d, cops) in redundant {
            let dir = self.directive(d);
            if dir.disabled_all() || dir.directive_count() == cops.len() {
                self.add_offense_for_entire_comment(d, cops);
            } else {
                self.add_offense_for_some_cops(d, cops)?;
            }
        }
        Ok(())
    }

    fn add_offense_for_entire_comment(&mut self, d: usize, mut cops: Vec<String>) {
        let dir = self.directive(d);
        let Some(location) = dir.range() else {
            return;
        };
        cops.sort();
        let names: Vec<String> = cops.iter().map(|c| self.describe(c)).collect();
        let message = message(&names.join(", "), dir.enable_next());
        if cops.iter().any(|c| self.unknown_cop(c)) || self.misplaced_next_directive(dir) {
            self.add_offense(location, message, None);
            return;
        }
        let edit = self.remove_entire_comment(dir);
        self.add_offense(location, message, edit);
    }

    fn remove_entire_comment(&self, dir: &DirectiveComment) -> Option<Edit> {
        let comment = dir.comment?;
        let directive_range = dir.range_with_reason()?;
        let (b, e) = self.comment_range_with_surrounding_space(directive_range, comment);
        if self.leave_free_comment(&dir.text, b, e) {
            Some(Edit {
                begin: b,
                end: e,
                replacement: b" # ".to_vec(),
                replacement_json: None,
            })
        } else {
            Some(Edit {
                begin: b,
                end: e,
                replacement: Vec::new(),
                replacement_json: None,
            })
        }
    }

    fn comment_range_with_surrounding_space(
        &self,
        range: (usize, usize),
        comment: Comment,
    ) -> (usize, usize) {
        let line = self.cc.lines.line_of(range.0);
        if self.cc.lines.blank(line - 1)
            && self.cc.lines.comment_only_line(line)
            && range.0 == comment.begin
        {
            // When the previous line is blank, it should be retained.
            (range.0, self.right_space(range.1, true))
        } else {
            // Eat the entire comment, the preceding space, and the preceding
            // newline if there is one.
            let original_begin = range.0;
            let begin = self.left_space(range.0, true);
            (begin, self.right_space(range.1, original_begin == 0))
        }
    }

    fn leave_free_comment(&self, text: &[u8], b: usize, e: usize) -> bool {
        let needle = strip(&self.src[b..e]);
        let free = gsub(text, needle);
        !free.is_empty() && !free.starts_with(b"#")
    }

    fn add_offense_for_some_cops(&mut self, d: usize, cops: Vec<String>) -> Result<(), String> {
        let dir = self.directive(d);
        let Some(comment) = dir.comment else {
            return Ok(());
        };
        let mut cop_ranges = Vec::new();
        for c in cops {
            let r = self.cop_range(comment, &dir.text, &c)?;
            cop_ranges.push((c, r));
        }
        cop_ranges.sort_by_key(|(_, r)| r.0);
        let ranges: Vec<(usize, usize)> = cop_ranges.iter().map(|(_, r)| *r).collect();
        for (i, (cop, range)) in cop_ranges.iter().enumerate() {
            let message = message(&self.describe(cop), false);
            if self.unknown_cop(cop) {
                self.add_offense(*range, message, None);
            } else {
                let (b, e) = self.directive_range_in_list(i, &ranges);
                self.add_offense(
                    *range,
                    message,
                    Some(Edit {
                        begin: b,
                        end: e,
                        replacement: Vec::new(),
                        replacement_json: None,
                    }),
                );
            }
        }
        Ok(())
    }

    fn directive_range_in_list(&self, i: usize, ranges: &[(usize, usize)]) -> (usize, usize) {
        let (mut b, mut e) = ranges[i];
        // Is there any cop between this one and the end of the line, which
        // is NOT being removed?
        if self.ends_its_line(*ranges.last().unwrap_or(&ranges[i]))
            && self.trailing_range(i, ranges)
        {
            // Eat the comma on the left.
            b = self.left_space(b, true);
            b = self.left_comma(b);
        }
        e = self.right_comma(e);
        // Eat following spaces up to EOL, but not the newline itself.
        (b, self.right_space(e, false))
    }

    fn ends_its_line(&self, range: (usize, usize)) -> bool {
        let line = self.cc.lines.line_of(range.1);
        let Some((lb, le)) = self.cc.lines.source_line(line) else {
            return false;
        };
        let text = &self.src[lb..le];
        let trailing = text.iter().rev().take_while(|c| is_space(**c)).count();
        text.len() - trailing == range.1 - self.cc.lines.line_start(line)
    }

    fn trailing_range(&self, i: usize, ranges: &[(usize, usize)]) -> bool {
        ranges[i..].windows(2).all(|w| {
            let between = &self.src[w[0].1..w[1].0];
            let commas = between.iter().filter(|c| **c == b',').count();
            commas == 1 && between.iter().all(|c| *c == b',' || is_space(*c))
        })
    }

    fn cop_range(
        &self,
        comment: Comment,
        text: &[u8],
        cop: &str,
    ) -> Result<(usize, usize), String> {
        let cop = cop.replace(DEPARTMENT_MARKER, "");
        let badge_name = Badge::parse(&cop).cop_name.unwrap_or_default();
        matching_range(comment, text, &cop)
            .or_else(|| matching_range(comment, text, &badge_name))
            .ok_or_else(|| {
                format!(
                    "Couldn't find {cop} in comment: {}",
                    String::from_utf8_lossy(text)
                )
            })
    }

    fn unknown_cop(&self, cop: &str) -> bool {
        if cop == "all" || cop.starts_with(DEPARTMENT_MARKER) {
            return false;
        }
        !self.reg.cop_exists(cop)
    }

    fn misplaced_next_directive(&self, d: &DirectiveComment) -> bool {
        (d.disable_next() || d.next() || d.enable_next())
            && !self.cc.lines.comment_only_line(d.line)
    }

    fn describe(&self, cop: &str) -> String {
        if cop == "all" {
            return "all cops".to_string();
        }
        if cop.starts_with(DEPARTMENT_MARKER) {
            return format!("`{}` department", cop.replace(DEPARTMENT_MARKER, ""));
        }
        if self.reg.cop_exists(cop) {
            return format!("`{cop}`");
        }
        match similar_cop_name(self.reg, cop) {
            Some(s) => format!("`{cop}` (did you mean `{s}`?)"),
            None => format!("`{cop}` (unknown cop)"),
        }
    }

    fn add_offense(&mut self, range: (usize, usize), message: String, edit: Option<Edit>) {
        if !self.locations.insert(range) {
            return;
        }
        let disabled = !self.opts.ignore_disable_comments
            && self.cc.offense_disabled(COP_NAME, range.0, range.1);
        let edits = match (&edit, disabled) {
            (Some(e), false) => vec![e.clone()],
            _ => Vec::new(),
        };
        self.result.offenses.push(DirectiveOffense {
            offense: Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message,
                begin: range.0,
                end: range.1,
                correctable: edit.is_some(),
                edits,
                disabled,
                ..Offense::default()
            },
            disabled,
        });
    }

    // --- RangeHelp on the raw bytes ----------------------------------

    /// `range_with_surrounding_space(side: :left)` for a begin position.
    fn left_space(&self, mut pos: usize, newlines: bool) -> usize {
        let src = self.src;
        while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        if newlines {
            while pos > 0 && src[pos - 1] == b'\n' {
                pos -= 1;
                if pos > 0 && src[pos - 1] == b'\r' {
                    pos -= 1;
                }
            }
        }
        pos
    }

    /// `range_with_surrounding_space(side: :right)` for an end position.
    fn right_space(&self, mut pos: usize, newlines: bool) -> usize {
        let src = self.src;
        while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
            pos += 1;
        }
        if newlines {
            loop {
                if src.get(pos) == Some(&b'\n') {
                    pos += 1;
                } else if src.get(pos) == Some(&b'\r') && src.get(pos + 1) == Some(&b'\n') {
                    pos += 2;
                } else {
                    break;
                }
            }
        }
        pos
    }

    fn left_comma(&self, mut pos: usize) -> usize {
        while pos > 0 && self.src[pos - 1] == b',' {
            pos -= 1;
        }
        pos
    }

    fn right_comma(&self, mut pos: usize) -> usize {
        while self.src.get(pos) == Some(&b',') {
            pos += 1;
        }
        pos
    }
}

fn message(cop_names: &str, enabling: bool) -> String {
    format!(
        "Unnecessary {} of {cop_names}.",
        if enabling { "enabling" } else { "disabling" }
    )
}

/// `matching_range`: the first `needle` in the comment not followed by a
/// word character.
fn matching_range(comment: Comment, text: &[u8], needle: &str) -> Option<(usize, usize)> {
    let n = needle.as_bytes();
    if n.is_empty() {
        return Some((comment.begin, comment.begin));
    }
    (0..text.len().saturating_sub(n.len() - 1))
        .find(|&i| {
            text[i..].starts_with(n)
                && !text
                    .get(i + n.len())
                    .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        })
        .map(|i| (comment.begin + i, comment.begin + i + n.len()))
}

/// `text.gsub(needle, '')` for a literal needle.
fn gsub(text: &[u8], needle: &[u8]) -> Vec<u8> {
    if needle.is_empty() {
        return text.to_vec();
    }
    let mut out = Vec::with_capacity(text.len());
    let mut i = 0;
    while i < text.len() {
        if text[i..].starts_with(needle) {
            i += needle.len();
        } else {
            out.push(text[i]);
            i += 1;
        }
    }
    out
}
