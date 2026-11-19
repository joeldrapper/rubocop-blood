//! `RuboCop::DirectiveComment`: one comment parsed as a `# rubocop:` directive.

use super::comments::Comment;
use super::registry::CopRegistry;
use regex::bytes::Regex;
use std::sync::LazyLock;

pub const LINT_DEPARTMENT: &str = "Lint";
pub const LINT_REDUNDANT_DIRECTIVE_COP: &str = "Lint/RedundantCopDisableDirective";
pub const LINT_SYNTAX_COP: &str = "Lint/Syntax";
pub const STYLE_DISABLE_COPS_DIRECTIVE_COP: &str = "Style/DisableCopsWithinSourceCodeDirective";
const TRAILING_COMMENT_MARKER: &[u8] = b"--";

// Upstream builds these from pattern strings with every space replaced by
// `\s*`. Ruby's `\w` and `\s` are ASCII-only here, hence `(?-u)`; its `\b`
// is not (`"disable\u00e9" =~ /disable\b/` is nil), hence `(?u:\b)`.
/// `MODES_PATTERN`.
pub const MODES: &str = "disable-next|enable-next|todo-next|disable|enable|todo|push|next|pop";
const COP_NAME: &str = r"([A-Za-z]\w+/)*(?:[A-Za-z]\w+)";
const COP_NAME_NC: &str = r"(?:[A-Za-z]\w+/)*[A-Za-z]\w+";

fn header() -> String {
    format!(r"#\s*rubocop\s*:\s*((?:{MODES}))(?u:\b)")
}

fn directive_pattern() -> String {
    let cop_names = format!(r"(?:{COP_NAME}\s*,\s*)*{COP_NAME}");
    let push_pop = format!(r"([+\-]{COP_NAME_NC}(?:\s+[+\-]{COP_NAME_NC})*)");
    format!(r"{}(?:\s+(all|{cop_names})|\s+{push_pop})?", header())
}

/// `DIRECTIVE_COMMENT_REGEXP`.
static DIRECTIVE_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(&format!("(?-u){}", directive_pattern())).expect("directive regex")
});
/// `text.start_with?(DIRECTIVE_COMMENT_REGEXP)`.
static DIRECTIVE_AT_START_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(&format!(r"(?-u)\A(?:{})", directive_pattern())).expect("directive regex")
});
/// `DIRECTIVE_MARKER_REGEXP`, anchored for `start_with?`.
static MARKER_AT_START_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?-u)\A#\s*rubocop\s*:\s*").expect("marker regex"));
/// `MALFORMED_DIRECTIVE_WITHOUT_COP_NAME_REGEXP`.
static MISSING_COP_NAME_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(&format!(r"(?-u)\A{}\s*\z", header())).expect("malformed regex"));
static RAW_SPLIT_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?-u),\s*").expect("split regex"));

/// A directive's mode (the word after `rubocop:`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Disable,
    Enable,
    Todo,
    Push,
    Pop,
    DisableNext,
    TodoNext,
    EnableNext,
    Next,
}

impl Mode {
    fn parse(s: &[u8]) -> Option<Mode> {
        Some(match s {
            b"disable" => Mode::Disable,
            b"enable" => Mode::Enable,
            b"todo" => Mode::Todo,
            b"push" => Mode::Push,
            b"pop" => Mode::Pop,
            b"disable-next" => Mode::DisableNext,
            b"todo-next" => Mode::TodoNext,
            b"enable-next" => Mode::EnableNext,
            b"next" => Mode::Next,
            _ => return None,
        })
    }
}

/// A parsed comment. Lines are 1-based; the synthetic directive standing for
/// a cop disabled in the configuration has line `i64::MIN` (upstream's
/// `-Float::INFINITY`) and no comment.
#[derive(Debug, Clone)]
pub struct DirectiveComment {
    /// The source comment, `None` for a config-disabled cop.
    pub comment: Option<Comment>,
    /// The comment's text (Parser's `Comment#text`).
    pub text: Vec<u8>,
    pub line: i64,
    /// The `DIRECTIVE_COMMENT_REGEXP` match (byte range in `text`), unless
    /// it is preceded by a lone `#` (a commented-out directive).
    matched: Option<(usize, usize)>,
    pub mode: Option<Mode>,
    /// The cops capture (COPS_PATTERN, else PUSH_POP_ARGS_PATTERN).
    pub cops: Option<String>,
}

impl DirectiveComment {
    /// Parses `text`, the text of `comment` (`None` for synthetic ones).
    pub fn new(comment: Option<Comment>, text: Vec<u8>, line: i64) -> DirectiveComment {
        let mut matched = None;
        let mut mode = None;
        let mut cops = None;
        if let Some(caps) = DIRECTIVE_RE.captures(&text) {
            let m = caps
                .get(0)
                .map(|m| (m.start(), m.end()))
                .unwrap_or_default();
            let pre = &text[..m.0];
            let commented_out = pre.first() == Some(&b'#') && pre[1..].iter().all(|b| is_space(*b));
            if !commented_out {
                matched = Some(m);
                mode = caps.get(1).and_then(|g| Mode::parse(g.as_bytes()));
                cops = caps
                    .get(2)
                    .or_else(|| caps.get(5))
                    .map(|g| String::from_utf8_lossy(g.as_bytes()).into_owned());
            }
        }
        DirectiveComment {
            comment,
            text,
            line,
            matched,
            mode,
            cops,
        }
    }

    /// The directive `ConfigDisabledCopDirectiveComment` stands for.
    pub fn config_disabled(cop: &str) -> DirectiveComment {
        DirectiveComment::new(
            None,
            format!("# rubocop:disable {cop}").into_bytes(),
            i64::MIN,
        )
    }

    pub fn is_directive(&self) -> bool {
        self.mode.is_some()
    }

    /// `start_with_marker?`
    pub fn start_with_marker(&self) -> bool {
        MARKER_AT_START_RE.is_match(&self.text)
    }

    fn post_match(&self) -> &[u8] {
        self.matched.map(|(_, e)| &self.text[e..]).unwrap_or(b"")
    }

    /// `malformed?`
    pub fn malformed(&self) -> bool {
        if !self.start_with_marker() || self.matched.is_none() {
            return true;
        }
        if self.missing_cop_name() || self.invalid_signed_args() {
            return true;
        }
        let tail = lstrip(self.post_match());
        !(tail.is_empty() || tail.starts_with(TRAILING_COMMENT_MARKER))
    }

    /// `missing_cop_name?`
    pub fn missing_cop_name(&self) -> bool {
        if self.push() || self.pop() {
            return false;
        }
        MISSING_COP_NAME_RE.is_match(&self.text)
    }

    /// `invalid_signed_args?`
    pub fn invalid_signed_args(&self) -> bool {
        if self.pop() {
            return self.cops.as_ref().is_some_and(|c| !c.is_empty());
        }
        if !(self.push() || self.next()) {
            return false;
        }
        let Some(cops) = &self.cops else {
            return false;
        };
        split_ws(cops).any(|spec| !spec.starts_with(['+', '-']))
    }

    /// `reason`: the text after a `--` following the directive.
    pub fn reason(&self) -> Option<String> {
        self.matched?;
        let tail = lstrip(self.post_match());
        let rest = tail.strip_prefix(TRAILING_COMMENT_MARKER)?;
        let reason = strip(rest);
        (!reason.is_empty()).then(|| String::from_utf8_lossy(reason).into_owned())
    }

    /// `single_line?`: the comment does not start with the directive.
    pub fn single_line(&self) -> bool {
        !DIRECTIVE_AT_START_RE.is_match(&self.text)
    }

    /// `range`: byte range of the directive (marker, mode and cop list).
    pub fn range(&self) -> Option<(usize, usize)> {
        let begin = self.comment?.begin;
        let m = DIRECTIVE_RE.find(&self.text)?;
        Some((begin + m.start(), begin + m.end()))
    }

    /// `range_with_reason`: `range`, extended to the comment's end when a
    /// `--` reason follows.
    pub fn range_with_reason(&self) -> Option<(usize, usize)> {
        let (b, e) = self.range()?;
        let comment = self.comment?;
        let trailing = &self.text[e - comment.begin..];
        if lstrip(trailing).starts_with(TRAILING_COMMENT_MARKER) {
            Some((b, comment.end))
        } else {
            Some((b, e))
        }
    }

    pub fn disabled(&self) -> bool {
        matches!(self.mode, Some(Mode::Disable | Mode::Todo)) || self.disable_next()
    }

    pub fn disable_next(&self) -> bool {
        matches!(self.mode, Some(Mode::DisableNext | Mode::TodoNext))
    }

    pub fn enabled(&self) -> bool {
        self.mode == Some(Mode::Enable) || self.enable_next()
    }

    pub fn enable_next(&self) -> bool {
        self.mode == Some(Mode::EnableNext)
    }

    pub fn push(&self) -> bool {
        self.mode == Some(Mode::Push)
    }

    pub fn pop(&self) -> bool {
        self.mode == Some(Mode::Pop)
    }

    pub fn next(&self) -> bool {
        self.mode == Some(Mode::Next)
    }

    /// `signed_args`: the `+`/`-` arguments of `push`/`next`, in the order
    /// each sign first appears.
    pub fn signed_args(&self) -> Vec<(char, Vec<String>)> {
        let mut args: Vec<(char, Vec<String>)> = Vec::new();
        if !(self.push() || self.next()) {
            return args;
        }
        let Some(cops) = &self.cops else {
            return args;
        };
        for spec in split_ws(cops) {
            let op = spec.chars().next().unwrap_or(' ');
            if op != '+' && op != '-' {
                continue;
            }
            let name = spec[1..].to_string();
            match args.iter_mut().find(|(o, _)| *o == op) {
                Some((_, names)) => names.push(name),
                None => args.push((op, vec![name])),
            }
        }
        args
    }

    pub fn all_cops(&self) -> bool {
        self.cops.as_deref() == Some("all")
    }

    pub fn enabled_all(&self) -> bool {
        !self.disabled() && self.all_cops()
    }

    pub fn disabled_all(&self) -> bool {
        self.disabled() && self.all_cops()
    }

    /// `cop_names`: the cops named, departments expanded (`all` is every
    /// cop), without `Lint/Syntax`.
    pub fn cop_names(&self, reg: &dyn CopRegistry) -> Vec<String> {
        if self.all_cops() {
            return exclude_lint_department_cops(reg.cop_names());
        }
        let mut out = Vec::new();
        for name in self.raw_cop_names() {
            if reg.department_exists(&name) {
                let names = reg.cops_in_department(&name);
                if name == LINT_DEPARTMENT {
                    out.extend(exclude_lint_department_cops(names));
                } else {
                    out.extend(names.into_iter().map(str::to_string));
                }
            } else {
                out.push(name);
            }
        }
        out.retain(|n| n != LINT_SYNTAX_COP);
        out
    }

    /// `raw_cop_names`: the cop list split on commas, unresolved.
    pub fn raw_cop_names(&self) -> Vec<String> {
        let cops = self.cops.as_deref().unwrap_or("");
        let mut parts: Vec<String> = RAW_SPLIT_RE
            .split(cops.as_bytes())
            .map(|p| String::from_utf8_lossy(p).into_owned())
            .collect();
        while parts.last().is_some_and(String::is_empty) {
            parts.pop();
        }
        parts
    }

    /// `department_names`
    pub fn department_names(&self, reg: &dyn CopRegistry) -> Vec<String> {
        self.raw_cop_names()
            .into_iter()
            .filter(|n| reg.department_exists(n))
            .collect()
    }

    /// `in_directive_department?`
    pub fn in_directive_department(&self, reg: &dyn CopRegistry, cop: &str) -> bool {
        self.department_names(reg)
            .iter()
            .any(|d| cop.starts_with(d.as_str()))
    }

    /// `overridden_by_department?`
    pub fn overridden_by_department(&self, reg: &dyn CopRegistry, cop: &str) -> bool {
        self.in_directive_department(reg, cop) && self.raw_cop_names().iter().any(|n| n == cop)
    }

    /// `directive_count`
    pub fn directive_count(&self) -> usize {
        if self.push() || self.next() {
            return self.signed_args().iter().map(|(_, v)| v.len()).sum();
        }
        self.raw_cop_names().len()
    }

    /// `match?(cop_names)`: same set of (unexpanded-department) names.
    pub fn match_names(&self, reg: &dyn CopRegistry, cop_names: &[&str]) -> bool {
        let mut mine = self.parsed_cop_names(reg);
        mine.sort();
        mine.dedup();
        let mut theirs: Vec<String> = cop_names.iter().map(|s| s.to_string()).collect();
        theirs.sort();
        theirs.dedup();
        mine == theirs
    }

    fn parsed_cop_names(&self, reg: &dyn CopRegistry) -> Vec<String> {
        if self.all_cops() {
            // `parsed_cop_names` doesn't special-case `all`.
            return vec!["all".to_string()];
        }
        self.cop_names(reg)
    }
}

fn exclude_lint_department_cops(names: Vec<&str>) -> Vec<String> {
    names
        .into_iter()
        .filter(|n| *n != LINT_REDUNDANT_DIRECTIVE_COP && *n != LINT_SYNTAX_COP)
        .map(str::to_string)
        .collect()
}

/// `DIRECTIVE_COMMENT_REGEXP` (group 1 the mode, 2 the `COPS_PATTERN`
/// list), for `Lint/CopDirectiveSyntax`, which scans comments with it.
pub fn directive_regex() -> &'static Regex {
    &DIRECTIVE_RE
}

/// `DirectiveComment.before_comment(line)`: the line up to the directive.
pub fn before_comment(line: &[u8]) -> &[u8] {
    match DIRECTIVE_RE.find(line) {
        Some(m) => &line[..m.start()],
        None => line,
    }
}

/// `String#split` with no argument: on runs of whitespace.
fn split_ws(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| c.is_ascii() && is_space(c as u8))
        .filter(|p| !p.is_empty())
}

/// Ruby's `\s`.
pub(crate) fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// What `String#strip`/`lstrip` remove: whitespace and NUL.
fn is_strippable(b: u8) -> bool {
    is_space(b) || b == 0
}

pub(crate) fn lstrip(s: &[u8]) -> &[u8] {
    let n = s.iter().take_while(|b| is_strippable(**b)).count();
    &s[n..]
}

pub(crate) fn strip(s: &[u8]) -> &[u8] {
    let s = lstrip(s);
    let n = s.iter().rev().take_while(|b| is_strippable(**b)).count();
    &s[..s.len() - n]
}

#[cfg(test)]
mod tests {
    use super::super::registry::CopIndex;
    use super::*;

    fn d(text: &str) -> DirectiveComment {
        DirectiveComment::new(
            Some(Comment {
                begin: 0,
                end: text.len(),
            }),
            text.as_bytes().to_vec(),
            1,
        )
    }

    #[test]
    fn match_captures() {
        let c = d("# rubocop:disable all");
        assert_eq!(
            (c.mode, c.cops.as_deref()),
            (Some(Mode::Disable), Some("all"))
        );
        let c = d("# rubocop:enable Foo/Bar");
        assert_eq!(
            (c.mode, c.cops.as_deref()),
            (Some(Mode::Enable), Some("Foo/Bar"))
        );
        assert_eq!(d("# rudocop:todo Dig/ThisMine").mode, None);
        assert_eq!(d("#   # rubocop:disable AbcSize").mode, None);
        let c = d("# some comment # rubocop:disable Metrics/AbcSize");
        assert_eq!(c.cops.as_deref(), Some("Metrics/AbcSize"));
        assert!(c.single_line());
        let c = d("#rubocop : disable-next Metrics/AbcSize ,Style/For -- why");
        assert_eq!(c.mode, Some(Mode::DisableNext));
        assert_eq!(c.raw_cop_names(), ["Metrics/AbcSize ", "Style/For"]);
        assert_eq!(c.reason().as_deref(), Some("why"));
        assert!(!c.malformed());
        let c = d("# rubocop:next +Metrics/AbcSize -Style/For");
        assert_eq!(
            c.signed_args(),
            [
                ('+', vec!["Metrics/AbcSize".to_string()]),
                ('-', vec!["Style/For".to_string()])
            ]
        );
        assert_eq!(c.directive_count(), 2);
        assert!(d("# rubocop:disable").missing_cop_name());
        assert!(d("# rubocop:disable Foo bar").malformed());
        assert!(d("# rubocop:push Foo").malformed());
        assert!(!d("# rubocop:pop").malformed());
        assert_eq!(d("# rubocop:disabled Foo").mode, None);
    }

    #[test]
    fn cop_names_expand_departments() {
        let reg = CopIndex::rubocop_1_92_3();
        let c = d("# rubocop:disable Lint, Style/For, Lint/Syntax");
        let names = c.cop_names(&reg);
        assert!(
            !names
                .iter()
                .any(|n| n == LINT_SYNTAX_COP || n == LINT_REDUNDANT_DIRECTIVE_COP)
        );
        assert!(names.iter().any(|n| n == "Lint/Void"));
        assert_eq!(names.last().map(String::as_str), Some("Style/For"));
        assert!(c.in_directive_department(&reg, "Lint/Void"));
        assert!(!c.overridden_by_department(&reg, "Lint/Void"));
    }

    #[test]
    fn ranges() {
        let c = d("# rubocop:disable Foo -- why");
        assert_eq!(c.range(), Some((0, 21)));
        assert_eq!(c.range_with_reason(), Some((0, 28)));
        assert_eq!(
            before_comment(b"def foo # rubocop:disable all"),
            b"def foo "
        );
    }
}
