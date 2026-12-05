//! `RuboCop::CommentConfig` (with its `DisableNext` and `PushPop` parts):
//! which cops `# rubocop:` directives disable on which lines.
//!
//! Lines are 1-based inside this module, as upstream counts them; the
//! public `*_line0` methods take 0-based lines. Disabled ranges use
//! `i64::MIN`/`i64::MAX` for upstream's `-Float::INFINITY`/`Float::INFINITY`.
//!
//! Upstream quirks reproduced:
//! - `# rubocop:disable Syntax` (unqualified) disables `Lint/Syntax`: the
//!   `Lint/Syntax` exclusion happens before names are qualified.
//! - A directive that follows other comment text (`# note # rubocop:disable
//!   X`) counts, but only for its own line (`single_line?`); so does one
//!   inside a `=begin` block, for the block's first line.
//! - Snake-case bare names are camel-cased and qualified
//!   (`line_length` -> `Layout/LineLength`), while a qualified name is used
//!   exactly as written (`layout/line_length` matches no cop).
//! - Bare names emit "no department given" warnings, once per lookup; a bare
//!   name that two departments share (`MultipleComparison`) is an error that
//!   aborts upstream's run.
//! - No directive is honoured in a file whose source doesn't contain
//!   `rubocop`, and then config-disabled cops get no disabled ranges either.

use super::comments::Comment;
use super::directive::DirectiveComment;
use super::directive::STYLE_DISABLE_COPS_DIRECTIVE_COP;
use super::lines::{SourceLines, StatementIndex};
use super::names::{AmbiguousCopName, qualified_cop_name};
use super::registry::{CopRegistry, DirectiveConfig};
use ruby_prism::ParseResult;
use std::collections::{HashMap, HashSet};

pub const NEG_INF: i64 = i64::MIN;
pub const POS_INF: i64 = i64::MAX;

/// Which directive opened a disabled range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirRef {
    /// Index into `CommentConfig::directives`.
    Comment(usize),
    /// Index into the synthetic directives of config-disabled cops.
    Config(usize),
}

/// `CommentConfig::DirectiveRange`: disabled lines `begin..=end` (1-based).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirectiveRange {
    pub begin: i64,
    pub end: i64,
    pub directive: DirRef,
}

/// `CopAnalysis`
#[derive(Debug, Clone, Default)]
struct CopAnalysis {
    line_ranges: Vec<DirectiveRange>,
    start_line: Option<i64>,
    start_directive: Option<DirRef>,
}

impl CopAnalysis {
    fn close(&self, line: i64) -> Vec<DirectiveRange> {
        let mut ranges = self.line_ranges.clone();
        if let (Some(start), Some(dir)) = (self.start_line, self.start_directive)
            && line >= start
        {
            ranges.push(DirectiveRange {
                begin: start,
                end: line,
                directive: dir,
            });
        }
        ranges
    }
}

/// An insertion-ordered map, like a Ruby `Hash` with a default block.
#[derive(Debug, Clone, Default)]
struct Analyses {
    entries: Vec<(String, CopAnalysis)>,
    index: HashMap<String, usize>,
}

impl Analyses {
    /// `analyses[cop]`: the analysis, inserting an empty one.
    fn get(&mut self, cop: &str) -> &CopAnalysis {
        let i = self.slot(cop);
        &self.entries[i].1
    }

    fn slot(&mut self, cop: &str) -> usize {
        if let Some(&i) = self.index.get(cop) {
            return i;
        }
        self.entries.push((cop.to_string(), CopAnalysis::default()));
        self.index.insert(cop.to_string(), self.entries.len() - 1);
        self.entries.len() - 1
    }

    fn set(&mut self, cop: &str, a: CopAnalysis) {
        let i = self.slot(cop);
        self.entries[i].1 = a;
    }

    fn lookup(&self, cop: &str) -> Option<&CopAnalysis> {
        self.index.get(cop).map(|&i| &self.entries[i].1)
    }
}

/// The per-file directive state. Build it once per file with `new`.
pub struct CommentConfig {
    path: String,
    /// Every comment that matches the directive pattern, in source order.
    directives: Vec<DirectiveComment>,
    config_directives: Vec<DirectiveComment>,
    pub(crate) lines: SourceLines,
    ranges: Vec<(String, Vec<DirectiveRange>)>,
    range_index: HashMap<String, usize>,
    detached_next: Vec<usize>,
    opt_in: HashSet<String>,
    extra_enabled: Vec<(Comment, Vec<String>)>,
    warnings: Vec<String>,
}

struct Analyzer<'a> {
    reg: &'a dyn CopRegistry,
    /// `None` when upstream has no AST (a syntax error).
    parse: Option<&'a ParseResult<'a>>,
    statements: Option<StatementIndex>,
    bounds_memo: HashMap<i64, (i64, i64)>,
    stack: Vec<Analyses>,
}

impl CommentConfig {
    /// Parses the directives of one file. `src` is the file's raw bytes,
    /// `parse` Prism's parse of it, `comments` from `comments(parse)`,
    /// `path` the file path as upstream names it in messages
    /// (`processed_source.file_path`).
    ///
    /// On a file with syntax errors the Parser gem sometimes has no AST (then
    /// a `disable-next` directive scopes to its code line alone) and
    /// sometimes a partial one; this always uses Prism's tree. Only
    /// `Lint/Syntax` reports on such files, so it makes no difference.
    pub fn new(
        src: &[u8],
        parse: &ParseResult<'_>,
        comments: &[Comment],
        path: &str,
        reg: &dyn CopRegistry,
        cfg: &dyn DirectiveConfig,
    ) -> Result<CommentConfig, AmbiguousCopName> {
        Self::with_token_comments(src, parse, comments, comments, path, reg, cfg)
    }

    /// `new` for a source whose `ProcessedSource#comments` are not its
    /// comment tokens (rubocop-md narrows a `<!-- # rubocop:... -->` prose
    /// comment to the directive): directives come from `comments`, which
    /// lines hold only comments from `tokens`.
    pub fn with_token_comments(
        src: &[u8],
        parse: &ParseResult<'_>,
        comments: &[Comment],
        tokens: &[Comment],
        path: &str,
        reg: &dyn CopRegistry,
        cfg: &dyn DirectiveConfig,
    ) -> Result<CommentConfig, AmbiguousCopName> {
        let no_directives = !contains(src, b"rubocop");
        let data_start = parse.data_loc().map(|l| l.start() as usize);
        let lines = SourceLines::new(src, tokens, data_start);
        let mut directives = Vec::new();
        if !no_directives {
            for c in comments {
                let text = c.text(src);
                if !contains(text, b"rubocop") {
                    continue;
                }
                let d = DirectiveComment::new(Some(*c), text.to_vec(), lines.line_of(c.begin));
                if d.is_directive() {
                    directives.push(d);
                }
            }
        }
        let mut cc = CommentConfig {
            path: path.to_string(),
            directives,
            config_directives: Vec::new(),
            lines,
            ranges: Vec::new(),
            range_index: HashMap::new(),
            detached_next: Vec::new(),
            opt_in: HashSet::new(),
            extra_enabled: Vec::new(),
            warnings: Vec::new(),
        };
        // Upstream computes the opt-ins first (when the team rounds up its
        // cops), then the disabled ranges (on the first offense).
        cc.compute_opt_in(reg)?;
        if !no_directives {
            let mut an = Analyzer {
                reg,
                parse: Some(parse),
                statements: None,
                bounds_memo: HashMap::new(),
                stack: Vec::new(),
            };
            cc.analyze(&mut an, cfg)?;
        }
        cc.compute_extra_enabled(reg, cfg);
        Ok(cc)
    }

    /// Warnings upstream prints as `<smart path>: Warning: <text>`, in order.
    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }

    /// The directive comments of the file, in source order.
    pub fn directives(&self) -> &[DirectiveComment] {
        &self.directives
    }

    /// The directive behind a disabled range.
    pub fn directive(&self, r: DirRef) -> &DirectiveComment {
        match r {
            DirRef::Comment(i) => &self.directives[i],
            DirRef::Config(i) => &self.config_directives[i],
        }
    }

    /// `cop_disabled_line_ranges`, in upstream's hash order. Lines 1-based.
    pub fn cop_disabled_line_ranges(&self) -> &[(String, Vec<DirectiveRange>)] {
        &self.ranges
    }

    pub fn disabled_ranges_for(&self, cop: &str) -> Option<&[DirectiveRange]> {
        self.range_index
            .get(cop)
            .map(|&i| self.ranges[i].1.as_slice())
    }

    /// `detached_next_directives`: indices into `directives()`.
    pub fn detached_next_directives(&self) -> &[usize] {
        &self.detached_next
    }

    /// `cop_enabled_at_line?` for a 0-based line.
    pub fn cop_enabled_at_line(&self, cop: &str, line0: usize) -> bool {
        self.enabled_at_lines(cop, line0 as i64 + 1, line0 as i64 + 1)
    }

    /// `cop_enabled_at_lines?` for 0-based lines.
    pub fn cop_enabled_at_lines(&self, cop: &str, first0: usize, last0: usize) -> bool {
        self.enabled_at_lines(cop, first0 as i64 + 1, last0 as i64 + 1)
    }

    /// Whether an offense of `cop` at bytes `begin..end` is disabled, as
    /// `Cop::Base#add_offense` decides (`enabled_lines?`): any disabled range
    /// of the cop overlapping the offense's first through last line (the
    /// line of `end`). A disabled offense gets no correction.
    pub fn offense_disabled(&self, cop: &str, begin: usize, end: usize) -> bool {
        let (first, last) = (self.lines.line_of(begin), self.lines.line_of(end));
        !self.enabled_at_lines(cop, first, last)
    }

    /// The `--` reason of the directive that disables an offense (its
    /// `justification`), if it has one.
    pub fn suppression_reason(&self, cop: &str, begin: usize, end: usize) -> Option<String> {
        let (first, last) = (self.lines.line_of(begin), self.lines.line_of(end));
        let r = self
            .disabled_ranges_for(cop)?
            .iter()
            .find(|r| r.end >= first && r.begin <= last)?;
        self.directive(r.directive).reason()
    }

    pub(crate) fn enabled_at_lines(&self, cop: &str, first: i64, last: i64) -> bool {
        match self.disabled_ranges_for(cop) {
            None => true,
            Some(ranges) => !ranges.iter().any(|r| r.end >= first && r.begin <= last),
        }
    }

    /// `cop_opted_in?`: an `enable` directive (or a `+` argument) names the
    /// cop, so it runs on this file even if the config disables it.
    pub fn cop_opted_in(&self, cop: &str) -> bool {
        self.opt_in.contains(cop)
    }

    /// `opt_in_cops`
    pub fn opt_in_cops(&self) -> &HashSet<String> {
        &self.opt_in
    }

    /// `extra_enabled_comments`: `enable` directives with nothing to enable,
    /// and the names they enable needlessly (`all` for `enable all`).
    pub fn extra_enabled_comments(&self) -> &[(Comment, Vec<String>)] {
        &self.extra_enabled
    }

    /// `comment_only_line?` for a 0-based line.
    pub fn comment_only_line0(&self, line0: usize) -> bool {
        self.lines.comment_only_line(line0 as i64 + 1)
    }

    pub(crate) fn path(&self) -> &str {
        &self.path
    }

    fn qualify(&mut self, reg: &dyn CopRegistry, name: &str) -> Result<String, AmbiguousCopName> {
        let path = self.path.clone();
        qualified_cop_name(reg, strip_str(name), &path, &mut self.warnings)
    }

    /// `expand_cop_name`
    fn expand(
        &mut self,
        reg: &dyn CopRegistry,
        name: &str,
    ) -> Result<Vec<String>, AmbiguousCopName> {
        let names: Vec<String> = if reg.department_exists(name) {
            reg.cops_in_department(name)
                .into_iter()
                .map(str::to_string)
                .collect()
        } else {
            vec![name.to_string()]
        };
        names.iter().map(|n| self.qualify(reg, n)).collect()
    }

    /// `resolve_push_cops`
    fn resolve_signed(
        &mut self,
        reg: &dyn CopRegistry,
        d: usize,
    ) -> Result<Vec<(char, Vec<String>)>, AmbiguousCopName> {
        let args = self.directives[d].signed_args();
        let mut out = Vec::new();
        for (op, names) in args {
            let mut cops = Vec::new();
            for n in names {
                cops.extend(self.expand(reg, &n)?);
            }
            out.push((op, cops));
        }
        Ok(out)
    }

    fn compute_opt_in(&mut self, reg: &dyn CopRegistry) -> Result<(), AmbiguousCopName> {
        for i in 0..self.directives.len() {
            let d = &self.directives[i];
            let names: Vec<String> = if d.push() || d.next() {
                let plus: Vec<String> = d
                    .signed_args()
                    .into_iter()
                    .find(|(op, _)| *op == '+')
                    .map(|(_, v)| v)
                    .unwrap_or_default();
                let mut out = Vec::new();
                for n in plus {
                    out.extend(self.expand(reg, &n)?);
                }
                out
            } else if !d.enabled() || d.all_cops() {
                Vec::new()
            } else if d.enable_next() {
                d.cop_names(reg)
            } else {
                d.raw_cop_names()
            };
            self.opt_in.extend(names);
        }
        Ok(())
    }

    fn analyze(
        &mut self,
        an: &mut Analyzer<'_>,
        cfg: &dyn DirectiveConfig,
    ) -> Result<(), AmbiguousCopName> {
        let mut analyses = Analyses::default();
        for cop in cfg.config_disabled_cops() {
            let d = DirectiveComment::config_disabled(&cop);
            self.config_directives.push(d);
            let r = DirRef::Config(self.config_directives.len() - 1);
            let a = analyses.get(&cop).clone();
            let new = self.analyze_cop(a, r);
            analyses.set(&cop, new);
        }

        for i in 0..self.directives.len() {
            let d = &self.directives[i];
            let line = d.line;
            if d.push() {
                let restore = analyses.clone();
                an.stack.push(restore);
                let resolved = self.resolve_signed(an.reg, i)?;
                for (op, cops) in resolved {
                    for cop in cops {
                        let a = analyses.get(&cop).clone();
                        if op == '-' && a.start_line.is_none() {
                            analyses.set(
                                &cop,
                                CopAnalysis {
                                    line_ranges: a.line_ranges,
                                    start_line: Some(line),
                                    start_directive: Some(DirRef::Comment(i)),
                                },
                            );
                        } else if op == '+' && a.start_line.is_some() {
                            analyses.set(
                                &cop,
                                CopAnalysis {
                                    line_ranges: a.close(line),
                                    ..CopAnalysis::default()
                                },
                            );
                        }
                    }
                }
            } else if d.pop() {
                if let Some(restore) = an.stack.pop() {
                    let mut keys: Vec<String> =
                        restore.entries.iter().map(|(k, _)| k.clone()).collect();
                    for (k, _) in &analyses.entries {
                        if restore.lookup(k).is_none() {
                            keys.push(k.clone());
                        }
                    }
                    for cop in keys {
                        let current = analyses.get(&cop).clone();
                        let ranges = current.close(line - 1);
                        let new = match restore.lookup(&cop) {
                            Some(r) if r.start_line.is_some() => CopAnalysis {
                                line_ranges: ranges,
                                start_line: Some(line),
                                start_directive: r.start_directive,
                            },
                            _ => CopAnalysis {
                                line_ranges: ranges,
                                ..CopAnalysis::default()
                            },
                        };
                        analyses.set(&cop, new);
                    }
                }
            } else if d.disable_next() {
                let Some(bounds) = self.statement_scope_after(an, line) else {
                    self.detached_next.push(i);
                    continue;
                };
                let names = self.directives[i].cop_names(an.reg);
                for name in names {
                    let cop = self.qualify(an.reg, &name)?;
                    add_next_range(&mut analyses, &cop, bounds, i);
                }
            } else if d.next() {
                let resolved = self.resolve_signed(an.reg, i)?;
                let Some(bounds) = self.statement_scope_after(an, line) else {
                    self.detached_next.push(i);
                    continue;
                };
                for (op, cops) in resolved {
                    for cop in cops {
                        if op == '-' {
                            add_next_range(&mut analyses, &cop, bounds, i);
                        } else {
                            suspend_disable(&mut analyses, &cop, bounds);
                        }
                    }
                }
            } else if d.enable_next() {
                let Some(bounds) = self.statement_scope_after(an, line) else {
                    self.detached_next.push(i);
                    continue;
                };
                let names = self.directives[i].cop_names(an.reg);
                for name in names {
                    let cop = self.qualify(an.reg, &name)?;
                    suspend_disable(&mut analyses, &cop, bounds);
                }
            } else {
                let names = d.cop_names(an.reg);
                for name in names {
                    let cop = self.qualify(an.reg, &name)?;
                    let a = analyses.get(&cop).clone();
                    let new = self.analyze_cop(a, DirRef::Comment(i));
                    analyses.set(&cop, new);
                }
            }
        }

        let prevent = cfg.enabled_set_to_true(STYLE_DISABLE_COPS_DIRECTIVE_COP);
        for (cop, a) in analyses.entries {
            if prevent && cop == STYLE_DISABLE_COPS_DIRECTIVE_COP {
                continue;
            }
            self.range_index.insert(cop.clone(), self.ranges.len());
            self.ranges.push((cop, a.close(POS_INF)));
        }
        Ok(())
    }

    fn analyze_cop(&self, a: CopAnalysis, r: DirRef) -> CopAnalysis {
        let d = self.directive(r);
        let line = d.line;
        if !self.lines.comment_only_line(line) || d.single_line() {
            if !d.disabled() {
                return a;
            }
            let mut ranges = a.line_ranges;
            ranges.push(DirectiveRange {
                begin: line,
                end: line,
                directive: r,
            });
            CopAnalysis {
                line_ranges: ranges,
                start_line: a.start_line,
                start_directive: a.start_directive,
            }
        } else if d.disabled() {
            CopAnalysis {
                line_ranges: a.close(line),
                start_line: Some(line),
                start_directive: Some(r),
            }
        } else {
            CopAnalysis {
                line_ranges: a.close(line),
                ..CopAnalysis::default()
            }
        }
    }

    /// `statement_scope_after(line)` for each of `lines` (1-based), in
    /// order, for cops that ask it (`Style/DirectiveScope`). The statement
    /// index is built at most once per call.
    pub fn statement_scopes_after(
        &self,
        parse: &ParseResult<'_>,
        lines: &[i64],
    ) -> Vec<Option<(i64, i64)>> {
        let reg = super::registry::CopIndex::new(Vec::<String>::new());
        let mut an = Analyzer {
            reg: &reg,
            parse: Some(parse),
            statements: None,
            bounds_memo: HashMap::new(),
            stack: Vec::new(),
        };
        lines
            .iter()
            .map(|&line| self.statement_scope_after(&mut an, line))
            .collect()
    }

    /// `statement_scope_after(line)` (1-based), for differential tests.
    #[cfg(test)]
    pub(crate) fn statement_scope_for_test(
        &self,
        parse: Option<&ParseResult<'_>>,
        line: i64,
    ) -> Option<(i64, i64)> {
        let reg = super::registry::CopIndex::new(Vec::<String>::new());
        let mut an = Analyzer {
            reg: &reg,
            parse,
            statements: None,
            bounds_memo: HashMap::new(),
            stack: Vec::new(),
        };
        self.statement_scope_after(&mut an, line)
    }

    /// `statement_scope_after`
    fn statement_scope_after(&self, an: &mut Analyzer<'_>, line: i64) -> Option<(i64, i64)> {
        if !self.lines.comment_only_line(line) {
            return None;
        }
        let code_line = self.attached_code_line(line)?;
        if let Some(b) = an.bounds_memo.get(&code_line) {
            return Some(*b);
        }
        let b = match an.parse {
            Some(parse) => an
                .statements
                .get_or_insert_with(|| StatementIndex::new(parse))
                .bounds_at(code_line),
            None => (code_line, code_line),
        };
        an.bounds_memo.insert(code_line, b);
        Some(b)
    }

    /// `attached_code_line`: the next line with code, through comment-only
    /// lines, unless a blank line comes first.
    fn attached_code_line(&self, directive_line: i64) -> Option<i64> {
        for line in directive_line + 1..=self.lines.lines_count() {
            if !self.lines.comment_only_line(line) {
                return Some(line);
            }
            if self.lines.blank(line) {
                return None;
            }
        }
        None
    }

    fn compute_extra_enabled(&mut self, reg: &dyn CopRegistry, cfg: &dyn DirectiveConfig) {
        if self.directives.is_empty() {
            return;
        }
        let mut names: Vec<(String, i64)> = Vec::new();
        let mut index: HashMap<String, usize> = HashMap::new();
        for cop in cfg.config_disabled_cops() {
            match index.get(&cop) {
                Some(&i) => names[i].1 += 1,
                None => {
                    index.insert(cop.clone(), names.len());
                    names.push((cop, 1));
                }
            }
        }
        let mut extras: Vec<(Comment, Vec<String>)> = Vec::new();
        let push_extra =
            |c: Comment, name: String, extras: &mut Vec<(Comment, Vec<String>)>| match extras
                .iter_mut()
                .find(|(k, _)| *k == c)
            {
                Some((_, v)) => v.push(name),
                None => extras.push((c, vec![name])),
            };
        for d in &self.directives {
            if !self.lines.comment_only_line(d.line) {
                continue;
            }
            if d.push() || d.pop() || d.disable_next() || d.next() || d.enable_next() {
                continue;
            }
            let Some(comment) = d.comment else { continue };
            if d.enabled_all() {
                let mut enabled = 0;
                for (_, count) in names.iter_mut() {
                    if *count > 0 {
                        *count -= 1;
                        enabled += 1;
                    }
                }
                if enabled == 0 {
                    push_extra(comment, "all".to_string(), &mut extras);
                }
            } else {
                for name in d.cop_names(reg) {
                    let i = index.get(&name).copied();
                    if d.disabled() {
                        match i {
                            Some(i) => names[i].1 += 1,
                            None => {
                                index.insert(name.clone(), names.len());
                                names.push((name, 1));
                            }
                        }
                    } else if let Some(i) = i.filter(|&i| names[i].1 > 0) {
                        names[i].1 -= 1;
                    } else {
                        push_extra(comment, name, &mut extras);
                    }
                }
            }
        }
        self.extra_enabled = extras;
    }
}

fn add_next_range(analyses: &mut Analyses, cop: &str, bounds: (i64, i64), d: usize) {
    let a = analyses.get(cop).clone();
    let mut ranges = a.line_ranges;
    ranges.push(DirectiveRange {
        begin: bounds.0,
        end: bounds.1,
        directive: DirRef::Comment(d),
    });
    analyses.set(
        cop,
        CopAnalysis {
            line_ranges: ranges,
            start_line: a.start_line,
            start_directive: a.start_directive,
        },
    );
}

/// `suspend_disable`: a statement-sized hole in the cop's open disable.
fn suspend_disable(analyses: &mut Analyses, cop: &str, bounds: (i64, i64)) {
    let a = analyses.get(cop).clone();
    if a.start_line.is_none() {
        return;
    }
    analyses.set(
        cop,
        CopAnalysis {
            line_ranges: a.close(bounds.0 - 1),
            start_line: Some(bounds.1 + 1),
            start_directive: a.start_directive,
        },
    );
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn strip_str(s: &str) -> &str {
    s.trim_matches(|c: char| c.is_ascii() && (super::directive::is_space(c as u8) || c == '\0'))
}
