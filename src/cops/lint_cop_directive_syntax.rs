//! `Lint/CopDirectiveSyntax`: malformed `# rubocop:` directive comments.
//!
//! There is no AST work: upstream walks `processed_source.comments` and
//! parses each with `DirectiveComment`, which `src/directives` already
//! ports (`DirectiveComment`, its `DIRECTIVE_COMMENT_REGEXP`, Parser's
//! comment list). The text of a comment is its raw bytes, as `CommentConfig`
//! takes it.
//!
//! - `comment_only_line?` (for an end-of-line `-next` directive) comes from a
//!   `CommentConfig` built for the file only when such a directive needs it,
//!   with a configuration that disables nothing (the line facts don't depend
//!   on it).
//! - The cop registry (`Cop::Registry.global`, plugins included) is
//!   `Config#registry_names` at configuration time. Unknown cop names are
//!   resolved as `Registry#qualified_cop_name(name, nil, warn: false)` does
//!   (namespace correction on); an ambiguous name raises there, which ends
//!   the cop's investigation with the offenses found so far kept (the error
//!   itself is not reported).
//! - `DidYouMean::Levenshtein` and `NameSimilarity` are assumed available.
//!
//! Ruby's `\b` after the mode is Unicode-aware (a mode followed by a
//! non-ASCII letter is no mode): `directive_regex` and `NEAR_MISS_RE` use
//! `(?u:\b)` for it. `\s`, `\w` and `split(' ')` stay ASCII, as in Ruby.

use crate::config::{Config, CopConfig};
use crate::cops::{ConfiguredCop, FileContext, NativeCop, util};
use crate::directives::{
    self, Badge, CommentConfig, CopIndex, CopRegistry, DirectiveComment, DirectiveConfig, MODES,
    directive_regex, find_similar_name,
};
use crate::offense::{Edit, Offense, Severity};
use regex::bytes::{Captures, Regex};
use std::sync::LazyLock;

pub const COP_NAME: &str = "Lint/CopDirectiveSyntax";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CopDirectiveSyntax),
    notes: "0 diffs: spec corpus, corpus (own/default config), no options; autocorrect \
            (-a/-A on rails/mastodon/discourse, -A on the rubocop spec corpus); edge cases \
            (odd spacing, missing modes/names, push/pop/next args, multiple directives, \
            near-miss keywords, unknown/misqualified names, EOL -next, CRLF/lone CR, \
            NUL/control bytes, non-ASCII). An ambiguous cop name (upstream raises) ends \
            the investigation silently",
};

const COMMON_MSG: &str = "Malformed directive comment detected.";
const MISSING_MODE_NAME_MSG: &str = "The mode name is missing.";
const INVALID_MODE_NAME_MSG: &str = "The mode name must be one of `enable`, `disable`, \
    `disable-next`, `enable-next`, `todo`, `todo-next`, `next`, `push`, or `pop`.";
const MISSING_COP_NAME_MSG: &str = "The cop name is missing.";
const MULTIPLE_DIRECTIVES_MSG: &str = "Only the first directive on a line takes effect. \
    List the cop names in a single directive instead.";
const MALFORMED_COP_NAMES_MSG: &str = "Cop names must be separated by commas. \
    Comment in the directive must start with `--`.";
const INVALID_SIGNED_ARGS_MSG: &str = "`push` and `next` arguments must be `+`- or \
    `-`-prefixed cop names, and `pop` takes no arguments.";
const NEXT_DIRECTIVE_AT_EOL_MSG: &str =
    "A `-next` directive must be on its own line, above the statement it applies to.";
const AVAILABLE_MODES: [&[u8]; 9] = [
    b"disable",
    b"enable",
    b"todo",
    b"push",
    b"pop",
    b"disable-next",
    b"todo-next",
    b"enable-next",
    b"next",
];

/// `NEAR_MISS_KEYWORD_REGEXP`.
static NEAR_MISS_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(&format!(
        r"(?-u)\A#+\s*(?P<keyword>[A-Za-z][\w-]*)\s*:\s*(?:{MODES})(?u:\b)"
    ))
    .expect("near-miss regex")
});
/// `DIRECTIVE_MARKER_REGEXP`, for `sub`.
static MARKER_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?-u)#\s*rubocop\s*:\s*").expect("marker regex"));

pub struct CopDirectiveSyntax;

pub struct Cfg {
    index: CopIndex,
}

impl NativeCop for CopDirectiveSyntax {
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

/// `CommentConfig` is only asked for line facts here.
struct NoConfig;

impl DirectiveConfig for NoConfig {
    fn config_disabled_cops(&self) -> Vec<String> {
        vec![]
    }
    fn enabled_set_to_true(&self, _cop: &str) -> bool {
        false
    }
    fn cop_enabled(&self, _cop: &str) -> bool {
        true
    }
    fn pending_not_enabled(&self, _cop: &str) -> bool {
        false
    }
    fn disabled_by_preview(&self, _cop: &str) -> bool {
        false
    }
    fn cop_excluded_for_file(&self, _cop: &str) -> bool {
        false
    }
}

/// An ambiguous cop name: upstream's `qualified_cop_name` raises.
struct Raised;

impl ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        let comments = directives::comments(file.parse);
        let mut cc: Option<Option<CommentConfig>> = None;
        let mut out = vec![];
        let (mut line, mut pos) = (1, 0);
        for c in &comments {
            let text = c.text(src);
            line += src[pos..c.begin].iter().filter(|b| **b == b'\n').count() as i64;
            pos = c.begin;
            let d = DirectiveComment::new(Some(*c), text.to_vec(), line);
            let found = if d.start_with_marker() {
                let comment_only = |line: i64| {
                    let cc = cc.get_or_insert_with(|| {
                        let path = file.path.to_string_lossy();
                        CommentConfig::new(
                            src,
                            file.parse,
                            &comments,
                            &path,
                            &self.index,
                            &NoConfig,
                        )
                        .ok()
                    });
                    cc.as_ref()
                        .is_none_or(|cc| cc.comment_only_line0((line - 1) as usize))
                };
                match self.check_directive(text, &d, comment_only) {
                    Ok(found) => found,
                    Err(Raised) => break,
                }
            } else {
                near_miss_keyword(text).map(|k| {
                    let msg =
                        format!("{COMMON_MSG} The directive keyword must be `rubocop`, not `{k}`.");
                    (msg, None)
                })
            };
            if let Some((message, edits)) = found {
                out.push(util::offense(
                    COP_NAME,
                    Severity::Warning,
                    message,
                    c.begin,
                    c.end,
                    edits.map(|replacement| {
                        vec![Edit {
                            begin: c.begin,
                            end: c.end,
                            replacement,
                            replacement_json: None,
                        }]
                    }),
                ));
            }
        }
        out
    }
}

type Found = Option<(String, Option<Vec<u8>>)>;

impl Cfg {
    fn check_directive(
        &self,
        text: &[u8],
        d: &DirectiveComment,
        mut comment_only_line: impl FnMut(i64) -> bool,
    ) -> Result<Found, Raised> {
        if let Some(matches) = multiple_directives(text, d) {
            let msg = format!("{COMMON_MSG} {MULTIPLE_DIRECTIVES_MSG}");
            return Ok(Some((msg, merge_directives(text, &matches))));
        }
        if d.malformed() {
            return Ok(Some((offense_message(text, d), None)));
        }
        let next_directive = d.disable_next() || d.enable_next() || d.next();
        if next_directive && !comment_only_line(d.line) {
            return Ok(Some((NEXT_DIRECTIVE_AT_EOL_MSG.to_string(), None)));
        }
        if let Some(name) = self.unknown_cop_name(d)? {
            let names = self.index.cop_names();
            let suggestion = find_similar_name(&name, &names)
                .map(|s| format!(" (did you mean `{s}`?)"))
                .unwrap_or_default();
            return Ok(Some((
                format!("Unknown cop name `{name}`{suggestion}."),
                None,
            )));
        }
        Ok(None)
    }

    fn unknown_cop_name(&self, d: &DirectiveComment) -> Result<Option<String>, Raised> {
        if d.pop() || d.all_cops() {
            return Ok(None);
        }
        let names: Vec<String> = if d.push() || d.next() {
            d.signed_args().into_iter().flat_map(|(_, v)| v).collect()
        } else {
            d.raw_cop_names()
        };
        for name in names {
            if self.index.department_exists(&name) {
                continue;
            }
            let qualified = self.qualified_cop_name(&name)?;
            if !(self.index.cop_exists(&qualified) || self.index.department_exists(&qualified)) {
                return Ok(Some(name));
            }
        }
        Ok(None)
    }

    /// `Registry#qualified_cop_name(name, nil, warn: false)`.
    fn qualified_cop_name(&self, name: &str) -> Result<String, Raised> {
        let badge = Badge::parse(name);
        if self.index.cop_exists(&badge.to_s()) {
            return Ok(name.to_string());
        }
        let cop = badge.cop_name.as_deref().unwrap_or("");
        let mut potential = self
            .index
            .departments()
            .into_iter()
            .map(|d| format!("{d}/{cop}"))
            .filter(|n| self.index.cop_exists(n));
        match (potential.next(), potential.next()) {
            (None, _) => Ok(name.to_string()),
            (Some(n), None) => Ok(n),
            _ => Err(Raised),
        }
    }
}

/// `multiple_directives`: every directive in the comment, when there are
/// several (those followed by nothing but whitespace when a `--` reason
/// may mention them).
fn multiple_directives<'t>(text: &'t [u8], d: &DirectiveComment) -> Option<Vec<Captures<'t>>> {
    let mut matches: Vec<Captures<'t>> = directive_regex().captures_iter(text).collect();
    if d.reason().is_some() && matches.len() > 1 {
        let first = matches.remove(0);
        matches.retain(|m| is_blank(&text[m.get(0).map_or(0, |g| g.end())..], is_space));
        matches.insert(0, first);
    }
    (matches.len() > 1).then_some(matches)
}

/// `merge_directives`: the replacement, when the directives can be merged.
fn merge_directives(text: &[u8], matches: &[Captures<'_>]) -> Option<Vec<u8>> {
    let span = |m: &Captures<'_>| m.get(0).map_or((0, 0), |g| (g.start(), g.end()));
    // `directives_adjacent?`
    let adjacent = matches.iter().enumerate().all(|(i, m)| {
        let from = span(m).1;
        let to = matches.get(i + 1).map_or(text.len(), |n| span(n).0);
        is_blank(&text[from..to], |b| is_space(b) || b == 0)
    });
    if !adjacent {
        return None;
    }
    // `merged_mode`
    let mut modes: Vec<&[u8]> = vec![];
    for m in matches {
        let mode = m.get(1).map_or(&b""[..], |g| g.as_bytes());
        if !modes.contains(&mode) {
            modes.push(mode);
        }
    }
    if modes.len() != 1 && !modes.iter().all(|m| *m == b"disable" || *m == b"todo") {
        return None;
    }
    // `merged_cops`
    let mut cops: Vec<&[u8]> = vec![];
    for m in matches {
        let list = m.get(2).map_or(&b""[..], |g| g.as_bytes());
        for cop in list.split(|b| *b == b',') {
            let cop = strip(cop);
            if !cop.is_empty() && !cops.contains(&cop) {
                cops.push(cop);
            }
        }
    }
    if cops.is_empty() || cops.contains(&&b"all"[..]) {
        return None;
    }
    let mut out = b"# rubocop:".to_vec();
    out.extend_from_slice(modes[0]);
    out.push(b' ');
    out.extend_from_slice(&cops.join(&b", "[..]));
    Some(out)
}

/// `offense_message` for a malformed directive.
fn offense_message(text: &[u8], d: &DirectiveComment) -> String {
    let after_marker = match MARKER_RE.find(text) {
        Some(m) => [&text[..m.start()], &text[m.end()..]].concat(),
        None => text.to_vec(),
    };
    // `split(' ', 2).first`: the first whitespace-separated field.
    let mode = after_marker.split(|b| is_space(*b)).find(|f| !f.is_empty());
    let additional = match mode {
        None => MISSING_MODE_NAME_MSG,
        Some(m) if !AVAILABLE_MODES.contains(&m) => INVALID_MODE_NAME_MSG,
        _ if d.missing_cop_name() => MISSING_COP_NAME_MSG,
        _ if d.invalid_signed_args() => INVALID_SIGNED_ARGS_MSG,
        _ => MALFORMED_COP_NAMES_MSG,
    };
    format!("{COMMON_MSG} {additional}")
}

/// `near_miss_keyword`: a keyword like `rubocop` before a colon and a mode.
fn near_miss_keyword(text: &[u8]) -> Option<String> {
    let caps = NEAR_MISS_RE.captures(text)?;
    let keyword = std::str::from_utf8(caps.name("keyword")?.as_bytes()).ok()?;
    if keyword == "rubocop" {
        return None;
    }
    let similar = keyword.eq_ignore_ascii_case("rubocop")
        || levenshtein(&keyword.to_ascii_lowercase(), "rubocop") <= 2;
    similar.then(|| keyword.to_string())
}

/// `DidYouMean::Levenshtein.distance`.
fn levenshtein(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut cur = vec![i + 1; b.len() + 1];
        for (j, cb) in b.iter().enumerate() {
            let cost = usize::from(ca != *cb);
            cur[j + 1] = (prev[j] + cost).min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        prev = cur;
    }
    prev[b.len()]
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

fn is_blank(s: &[u8], blank: impl Fn(u8) -> bool) -> bool {
    s.iter().all(|b| blank(*b))
}

/// `String#strip`: whitespace and NUL.
fn strip(s: &[u8]) -> &[u8] {
    let keep = |b: &u8| !(is_space(*b) || *b == 0);
    let Some(start) = s.iter().position(keep) else {
        return &s[..0];
    };
    let end = s.iter().rposition(keep).map_or(start, |e| e + 1);
    &s[start..end]
}
