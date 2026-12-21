//! `Layout/LineLength` (rubocop 1.92.3), with its corrections, on Prism.
//!
//! The line checks (`check_line` and the `LineLengthHelp` exemptions) work
//! on `processed_source.lines` ([`SourceFile::line_text`], cut as upstream's
//! `ProcessedSource#lines` cuts them, see [`lines_len`]).
//!
//! `processed_source.lines` stops at the first `__END__` line at or after
//! the last token's line. The last token is in Parser's order, where a
//! heredoc's body comes before the rest of its opening line, so a heredoc
//! opened on the last line of code whose body holds a line `__END__` cuts
//! `lines` there: the lines after it are not checked, and
//! `CheckLineBreakable#extract_breakable_node_from_elements` reads
//! `processed_source.lines[node.first_line - 1]` as `nil` for a breakable
//! collection (an interpolated call, array, hash or `def` with two or more
//! elements) starting further down the body, raising `NoMethodError`
//! (`nil.length`) in that `on_send`/`on_array`/`on_hash`/`on_def`. The cop
//! reproduces each such error ([`super::FileContext::cop_error`]) at the
//! node, walking the tree even when no line is too long.
//!
//! The corrections need upstream's `breakable_range_by_line_index`, which
//! is filled in this order:
//!
//! 1. after each `tSEMI` token (`check_for_breakable_semicolons`), from
//!    [`super::FileContext::tokens`];
//! 2. by the AST callbacks in Parser's pre-order: `on_block`
//!    (overwrites), `on_send`/`on_array`/`on_hash`/`on_def`
//!    (`CheckLineBreakable`, keeps the first) and, with `SplitStrings`,
//!    `on_str`/`on_dstr` (keep the first).
//!
//! Prism's tree is walked so that each Parser node of interest fires where
//! Parser's pre-order would: a block before its call (the call's range then
//! excludes the block, and the call is not an ancestor of the block's
//! body), `a[i, j] op= v` as the `send` inside `op_asgn`, a `rescue` list
//! of two or more classes as an `array`, a braceless keyword hash as the
//! last argument flattened by `process_args`. For strings, Parser splits a
//! literal at each newline in its source (not at an escaped newline of an
//! interpolating literal): a multi-line `"..."` is a `dstr` of one `str`
//! per line, and so is each multi-line part of an interpolated string.
//!
//! Only the ancestors `CheckLineBreakable` can act on are kept (calls,
//! arrays and braced hashes with two or more elements): the others can
//! neither make a node safe to ignore nor, since an ancestor starts on the
//! line of the node or before it, end the same-line walk any differently.

mod uri_regexps;

use super::nodes::Kind as NodeKind;
use super::util::{self, display_column};
use crate::config::Value;
use crate::config::value::Regexp;
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use crate::tokens::Kind as TokenKind;
use ruby_prism::{Location, Node, Visit};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

pub const COP_NAME: &str = "Layout/LineLength";

pub struct LineLength;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&LineLength),
    notes: "0 diffs (offenses and correction edits): full harness (10 repo variants, 4 spec suites); spec suite; rails, discourse, mastodon, sinatra, rubocop-rspec with default config; rails, discourse, mastodon with Max 80 plus AllowURI/AllowQualifiedName false, AllowHeredoc list and false, AllowedPatterns (string and regexp), SplitStrings, AllowCopDirectives false, AllowRBSInlineAnnotation, tabs (IndentationWidth 4), URISchemes with ftp. A `mailto:` URI that `URI::MailTo` rejects makes upstream error out; here it is just not a URI. In a binary source a high byte matches no character class (U+0378 stand-in), and a fixed-UTF-8 AllowedPattern on a long line with high bytes raises Encoding::CompatibilityError, ending the check, as upstream. A heredoc opened on the last code line with a body line `__END__` cuts `processed_source.lines` there (later lines unchecked), and a breakable call/array/hash/def further down the body raises NoMethodError (`nil.length` in `CheckLineBreakable`), as upstream",
};

/// `AllowHeredoc`.
#[derive(Debug)]
enum AllowHeredoc {
    Off,
    All,
    /// A list: `include?` compares delimiters with its strings.
    List(Vec<String>),
    /// A string: `include?` is a substring test.
    Substr(String),
}

pub struct Config {
    max: i64,
    allow_heredoc: AllowHeredoc,
    allow_uri: bool,
    allow_qualified_name: bool,
    uri: Option<UriMatcher>,
    allow_rbs: bool,
    allow_cop_directives: bool,
    /// `allowed_pattern_regexps`, each with whether Ruby gives it a fixed
    /// UTF-8 encoding ([`util::fixed_utf8`]).
    patterns: Vec<(Arc<Regexp>, bool)>,
    split_strings: bool,
    /// `tab_indentation_width`.
    tab_width: i64,
    /// `EndlessMethodRewriter#configured_indentation_width`.
    endless_indent: i64,
    /// `Style/EndlessMethod` enabled with `require_always`.
    require_endless: bool,
    /// `Layout/SpaceInsideArrayLiteralBrackets` enabled with `compact`.
    compact_array: bool,
}

/// A width setting that is either unset (`nil`/`false`) or an integer.
fn opt_int(v: Option<&Value>, what: &str) -> Result<Option<i64>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(v) => Err(format!("unsupported {what} {}", v.inspect())),
    }
}

impl super::NativeCop for LineLength {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cc: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cc.get(k).is_some_and(Value::truthy);
        let max = match cc.get("Max") {
            Some(Value::Int(i)) => *i,
            other => return Err(format!("unsupported Max {other:?}")),
        };
        let allow_heredoc = match cc.get("AllowHeredoc") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => AllowHeredoc::Off,
            Some(Value::Bool(true)) => AllowHeredoc::All,
            Some(Value::Array(a)) => AllowHeredoc::List(
                a.iter()
                    .filter_map(|v| match v {
                        Value::Str(s) => Some(s.clone()),
                        _ => None,
                    })
                    .collect(),
            ),
            Some(Value::Str(s)) => AllowHeredoc::Substr(s.clone()),
            Some(v) => return Err(format!("unsupported AllowHeredoc {}", v.inspect())),
        };
        let allow_uri = truthy("AllowURI");
        let uri = if allow_uri {
            Some(UriMatcher::new(cc.get("URISchemes"))?)
        } else {
            None
        };
        let allow_cop_directives = match cc.get("IgnoreCopDirectives") {
            Some(v) if v.truthy() => true,
            Some(Value::Bool(false)) => false,
            _ => truthy("AllowCopDirectives"),
        };
        let other = |cop: &str, key: &str| config.for_cop(cop).and_then(|c| c.get(key));
        let endless_indent = match opt_int(cc.get("IndentationWidth"), "IndentationWidth")? {
            Some(w) => w,
            None => opt_int(other("Layout/IndentationWidth", "Width"), "Width")?.unwrap_or(2),
        };
        let tab_width = opt_int(
            other("Layout/IndentationStyle", "IndentationWidth"),
            "Layout/IndentationStyle IndentationWidth",
        )?
        .unwrap_or(endless_indent);
        let enabled_with = |cop: &str, style: &str| {
            other(cop, "Enabled").is_some_and(Value::truthy)
                && other(cop, "EnforcedStyle").and_then(Value::as_str) == Some(style)
        };
        Ok(Box::new(Config {
            max,
            allow_heredoc,
            allow_uri,
            allow_qualified_name: truthy("AllowQualifiedName"),
            uri,
            allow_rbs: truthy("AllowRBSInlineAnnotation"),
            allow_cop_directives,
            patterns: util::allowed_patterns(cc)?
                .into_iter()
                .map(|r| {
                    let fixed = r.options & Regexp::NOENCODING == 0
                        && util::fixed_utf8(&r.source, r.options & Regexp::EXTENDED != 0);
                    (r, fixed)
                })
                .collect(),
            split_strings: truthy("SplitStrings"),
            tab_width,
            endless_indent,
            require_endless: enabled_with("Style/EndlessMethod", "require_always"),
            compact_array: enabled_with("Layout/SpaceInsideArrayLiteralBrackets", "compact"),
        }))
    }
}

// ---------------------------------------------------------------------------
// URIs and qualified names (`LineLengthHelp`).

/// `uri_regexp` and `valid_uri?`.
struct UriMatcher {
    re: onig::Regex,
}

/// `Regexp.escape`.
fn regexp_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            ' ' => out.push_str("\\ "),
            '[' | ']' | '{' | '}' | '(' | ')' | '|' | '-' | '*' | '.' | '\\' | '?' | '+' | '^'
            | '$' | '#' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out
}

impl UriMatcher {
    fn new(schemes: Option<&Value>) -> Result<UriMatcher, String> {
        let (source, options) = match schemes {
            None | Some(Value::Nil) => (
                uri_regexps::ABS_URI_REF.to_string(),
                uri_regexps::ABS_URI_REF_OPTIONS,
            ),
            Some(v) => {
                let list: Vec<&str> = match v {
                    Value::Str(s) => vec![s.as_str()],
                    Value::Array(a) => a
                        .iter()
                        .map(|v| {
                            v.as_str()
                                .ok_or_else(|| format!("unsupported URIScheme {}", v.inspect()))
                        })
                        .collect::<Result<_, _>>()?,
                    v => return Err(format!("unsupported URISchemes {}", v.inspect())),
                };
                let union = if list.is_empty() {
                    "(?!)".to_string()
                } else {
                    list.iter()
                        .map(|s| regexp_escape(s))
                        .collect::<Vec<_>>()
                        .join("|")
                };
                (
                    uri_regexps::URI_REGEXP_TEMPLATE.replace("SCHEMES", &union),
                    0,
                )
            }
        };
        let re = crate::config::regex::compile(&source, options)
            .map_err(|e| format!("URI regexp does not compile: {e}"))?;
        Ok(UriMatcher { re })
    }

    /// `match_uris(line)`: byte ranges of the matches `URI.parse` accepts.
    fn matches(&self, line: &str) -> Vec<(usize, usize)> {
        self.re
            .find_iter(line)
            .filter(|&(s, e)| valid_uri(&line[s..e]))
            .collect()
    }
}

/// A regexp constant of upstream's, compiled once.
fn lazy(cell: &'static OnceLock<onig::Regex>, source: &str, options: i64) -> &'static onig::Regex {
    cell.get_or_init(|| crate::config::regex::compile(source, options).expect("built-in regexp"))
}

fn rfc3986_uri() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    lazy(
        &C,
        uri_regexps::RFC3986_URI,
        uri_regexps::RFC3986_URI_OPTIONS,
    )
}

fn qualified_name_regexp() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    lazy(
        &C,
        r"\b(?:[A-Z][A-Za-z0-9_]*::)+[A-Za-z_][A-Za-z0-9_]*\b",
        0,
    )
}

/// `ESCAPE_SEQUENCE_TAIL` (`/x` whitespace removed).
fn escape_sequence_tail() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    lazy(
        &C,
        r"(?<!\\)(?:\\\\)*(\\(?:(?:[MC]-|c)\\)*(?:u\{[\da-f\x20]*|u[\da-f]{0,4}|x[\da-f]{0,2}|[0-7]{0,3}|[MC]-?|c)?)\z",
        1,
    )
}

/// `MailTo`'s check of the `to` part.
fn mailto_to() -> &'static onig::Regex {
    static C: OnceLock<onig::Regex> = OnceLock::new();
    lazy(&C, r"\A(?:[^@,;]+@[^@,;]+(?:\z|[,;]))*\z", 0)
}

/// `valid_uri?`: `URI.parse` (uri 0.13.1, `RFC3986_Parser`) does not raise
/// `InvalidURIError`. The parser accepts an ASCII string matching
/// `RFC3986_URI`; then the scheme's class may still reject it: `FTP` an
/// opaque URI (no path), `LDAP`/`LDAPS` an opaque one or a fragment.
/// `MailTo` raises `InvalidComponentError` instead, which upstream does not
/// rescue (the cop errors out); such a match counts as invalid here.
fn valid_uri(s: &str) -> bool {
    if !s.is_ascii() || rfc3986_uri().find(s).is_none() {
        return false;
    }
    let Some(colon) = s.find(':') else {
        return false;
    };
    let opaque = s[colon + 1..]
        .bytes()
        .next()
        .is_some_and(|b| !matches!(b, b'/' | b'?' | b'#'));
    match s[..colon].to_ascii_uppercase().as_str() {
        "FTP" => !opaque,
        "LDAP" | "LDAPS" => !opaque && !s.contains('#'),
        "MAILTO" => {
            let rest = &s[colon + 1..];
            let (path, query) = match rest.find('?') {
                Some(q) => (&rest[..q], Some(&rest[q + 1..])),
                None => (rest, None),
            };
            let path = path.split('#').next().unwrap_or("");
            let opaque_part = if opaque {
                Some(match query {
                    Some(q) => format!("{path}?{}", q.split('#').next().unwrap_or("")),
                    None => path.to_string(),
                })
            } else {
                query.map(|q| format!("?{}", q.split('#').next().unwrap_or("")))
            };
            match opaque_part {
                None => false,
                Some(o) => mailto_to()
                    .find(o.split('?').next().unwrap_or(""))
                    .is_some(),
            }
        }
        _ => true,
    }
}

/// Ruby's `\s` (ASCII).
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r')
}

/// The characters `String#strip` removes.
fn is_strip(c: char) -> bool {
    c == '\0' || is_space(c)
}

/// Character offset of byte offset `b` within `s`.
fn char_idx(s: &str, b: usize) -> usize {
    if s.is_ascii() {
        b
    } else {
        s[..b].chars().count()
    }
}

// ---------------------------------------------------------------------------
// Per-file analysis.

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let idx = src.line_index();
        let nlines = lines_len(file);
        // Lines cut before a node may start: the callbacks can raise.
        let may_raise = nlines < src.line_count()
            && file
                .parse
                .data_loc()
                .is_none_or(|d| idx.line_of(d.start() as usize) != nlines);
        let max = self.max;
        // `processed_source.lines[i].length`, exact whenever it exceeds Max.
        let mut line_len = Vec::with_capacity(nlines);
        let mut long = vec![];
        // A binary (ASCII-8BIT) source's lines are byte strings: lengths and
        // match offsets count bytes. Each non-ASCII byte becomes one
        // character in no character class ([`util::bytes_as_chars`]).
        let binary = src.encoding().is_binary();
        for l in 0..nlines {
            let t = if binary {
                let start = idx.line_start(l);
                let end = super::util::line_end_of(&src.raw, start);
                std::borrow::Cow::Owned(util::bytes_as_chars(&src.raw[start..end]))
            } else {
                src.line_text(l)
            };
            let bytes = t.len() as i64;
            if bytes <= max && !t.starts_with('\t') {
                line_len.push(t.len());
                continue;
            }
            let chars = t.chars().count();
            line_len.push(chars);
            let length = chars as i64 + self.indentation_difference(&t);
            if length > max {
                long.push((l, t.into_owned(), length));
            }
        }
        if long.is_empty() && !may_raise {
            return vec![];
        }

        let prep = Prep::new(file, self);
        let comments = crate::directives::comments(file.parse);
        // The AST callbacks run (and raise) before `on_investigation_end`.
        let mut breaks: Option<Breaks> =
            may_raise.then(|| Breaker::run(self, file, &prep, &line_len, &comments));
        if long.is_empty() {
            return vec![];
        }
        let mut comment_at: HashMap<usize, (usize, usize)> = HashMap::new();
        for c in &comments {
            comment_at.insert(idx.line_of(c.begin), (c.begin, c.end));
        }
        let mut offenses = vec![];
        let mut seen = HashSet::new();
        for (l, line, length) in &long {
            // allowed_line? (`matches_allowed_pattern?`): a binary line with
            // non-ASCII bytes is incompatible with a fixed-UTF-8 pattern, and
            // `match?` raises, ending `on_investigation_end` (no node: no
            // line or column); the offenses of earlier lines stay.
            let high = binary && !line.is_ascii();
            let mut allowed = false;
            for (re, fixed) in &self.patterns {
                if high && *fixed {
                    file.cop_error_at_end(super::CopError {
                        cop: COP_NAME,
                        line: None,
                        column: None,
                        class: "Encoding::CompatibilityError".into(),
                        message: "incompatible encoding regexp match (UTF-8 regexp with \
                                  ASCII-8BIT string)"
                            .into(),
                    });
                    return offenses;
                }
                if re.is_match(line) {
                    allowed = true;
                    break;
                }
            }
            if allowed {
                continue;
            }
            let Some(action) = self.check_line(&prep, &comment_at, src, *l, line, *length) else {
                continue;
            };
            // The endless method rewrites only `replace`, flat edits; the
            // line breaks are `insert_before`s, a corrector.
            let (cols, length, edits, corrector) = match action {
                Action::Endless { cols, edit } => (cols, *length, edit.into_iter().collect(), None),
                Action::Register { cols, length } => {
                    let b = breaks.get_or_insert_with(|| {
                        Breaker::run(self, file, &prep, &line_len, &comments)
                    });
                    (cols, length, vec![], b.corrector(self, src, *l))
                }
            };
            let line_char = idx.char_offset(idx.line_start(*l)) as i64;
            let begin_char = line_char + cols.0;
            let end_char = begin_char + (cols.1 - cols.0).max(0);
            let begin = util::byte_at_char(src, begin_char.max(0) as usize);
            let end = util::byte_at_char(src, end_char.max(0) as usize);
            if !seen.insert((begin, end)) {
                continue;
            }
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!("Line is too long. [{length}/{max}]"),
                begin,
                end,
                correctable: !edits.is_empty() || corrector.is_some(),
                edits,
                corrector,
                ..Default::default()
            });
        }
        offenses
    }
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one
/// is `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line.
fn lines_len(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let all = src.line_count();
    let data_marker = |ix: usize| src.line_bytes(ix).as_ref() == b"__END__";
    if !src.raw.windows(7).any(|w| w == b"__END__") || !(0..all).any(data_marker) {
        return all;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last_token_line..all)
        .find(|&ix| data_marker(ix))
        .unwrap_or(all)
}

/// What `check_line` does with a long line.
enum Action {
    /// `register_offense` at these columns, reporting `length`.
    Register { cols: (i64, i64), length: i64 },
    /// `register_endless_method_offense` and friends.
    Endless {
        cols: (i64, i64),
        edit: Option<Edit>,
    },
}

impl Config {
    /// `indentation_difference(line)`.
    fn indentation_difference(&self, line: &str) -> i64 {
        if !line.starts_with('\t') {
            return 0;
        }
        let index = line.bytes().position(|b| b != b'\t').unwrap_or(0);
        index as i64 * (self.tab_width - 1)
    }

    /// `highlight_start(line)`.
    fn highlight_start(&self, line: &str) -> i64 {
        (self.max - self.indentation_difference(line)).max(0)
    }

    fn excess_cols(&self, range: Option<(i64, i64)>, line: &str, length: i64) -> (i64, i64) {
        let pos = match range {
            Some((b, e)) if b < self.max => e,
            _ => self.highlight_start(line),
        };
        (pos, length)
    }

    fn check_line(
        &self,
        prep: &Prep,
        comment_at: &HashMap<usize, (usize, usize)>,
        src: &SourceFile,
        l: usize,
        line: &str,
        length: i64,
    ) -> Option<Action> {
        // allowed_line? (the patterns are matched by the caller)
        if l == 0 && line.starts_with("#!") {
            return None;
        }
        if self.line_in_permitted_heredoc(prep, l) {
            return None;
        }
        if let Some(e) = prep.endless.get(&l) {
            return Some(Action::Endless {
                cols: self.excess_cols(None, line, length),
                edit: e.edit.clone(),
            });
        }
        let comment = comment_at.get(&l).map(|&(b, e)| &src.raw[b..e]);
        if self.allow_rbs && comment.is_some_and(rbs_inline_annotation) {
            return None;
        }
        if self.allow_cop_directives
            && comment.is_some_and(|c| {
                crate::directives::DirectiveComment::new(None, c.to_vec(), 0).is_directive()
            })
        {
            // check_directive_line
            let before = crate::directives::before_comment(line.as_bytes());
            let before = String::from_utf8_lossy(before);
            let len = before.trim_end_matches(is_strip).chars().count() as i64;
            if len <= self.max {
                return None;
            }
            return Some(Action::Register {
                cols: (self.max, len),
                length: len,
            });
        }
        if self.allow_uri || self.allow_qualified_name {
            let uri = self.uri.as_ref().and_then(|u| {
                let m = u.matches(line);
                self.find_excessive_range(line, m.last().copied())
            });
            let qn = if self.allow_qualified_name {
                let last = qualified_name_regexp().find_iter(line).last();
                self.find_excessive_range(line, last)
            } else {
                None
            };
            let allowed =
                |r: Option<(i64, i64)>| r.is_some_and(|(b, e)| b < self.max && e == length);
            let ok = match (uri, qn) {
                (Some(_), Some(_)) => allowed(uri) && allowed(qn),
                (Some(_), None) => allowed(uri),
                (None, Some(_)) => allowed(qn),
                (None, None) => false,
            };
            if ok {
                return None;
            }
            return Some(Action::Register {
                cols: self.excess_cols(uri.or(qn), line, length),
                length,
            });
        }
        Some(Action::Register {
            cols: self.excess_cols(None, line, length),
            length,
        })
    }

    /// `find_excessive_range` for the last match (byte range in `line`).
    fn find_excessive_range(&self, line: &str, m: Option<(usize, usize)>) -> Option<(i64, i64)> {
        let (bb, be) = m?;
        let chars: Vec<char> = line.chars().collect();
        let begin = char_idx(line, bb) as i64;
        let mut end = char_idx(line, be) as i64;
        // extend_end_position: a YARD `{<uri> <title>}` link.
        let n = chars.len() as i64;
        // (Without a `}` after the match upstream raises NoMethodError,
        // which URI and constant matches cannot give.)
        if chars.last() == Some(&'}')
            && chars[..chars.len() - 1].contains(&'{')
            && end <= n
            && let Some(p) = chars[end as usize..].iter().rposition(|&c| c == '}')
        {
            end += p as i64 + 1;
        }
        // ... and to the end of the word.
        if end <= n {
            let run = chars[end as usize..]
                .iter()
                .take_while(|&&c| !is_space(c))
                .count();
            if run > 0 {
                end += run as i64;
            }
        }
        let diff = self.indentation_difference(line);
        let (begin, end) = (begin + diff, end + diff);
        if begin < self.max && end < self.max {
            return None;
        }
        Some((begin, end))
    }

    /// `line_in_permitted_heredoc?(line_index.succ)`.
    fn line_in_permitted_heredoc(&self, prep: &Prep, l: usize) -> bool {
        if matches!(self.allow_heredoc, AllowHeredoc::Off) {
            return false;
        }
        prep.heredocs.iter().any(|h| {
            h.body_first <= l
                && l < h.body_last
                && match &self.allow_heredoc {
                    AllowHeredoc::Off => false,
                    AllowHeredoc::All => true,
                    AllowHeredoc::List(list) => list.contains(&h.delimiter),
                    AllowHeredoc::Substr(s) => s.contains(h.delimiter.as_str()),
                }
        })
    }
}

/// `comment.text.start_with?(/#:|#\[.+\]|#\|/)`.
fn rbs_inline_annotation(text: &[u8]) -> bool {
    if text.starts_with(b"#:") || text.starts_with(b"#|") {
        return true;
    }
    if !text.starts_with(b"#[") {
        return false;
    }
    let first_line = text.split(|&b| b == b'\n').next().unwrap_or(b"");
    first_line.len() > 3 && first_line[3..].contains(&b']')
}

// ---------------------------------------------------------------------------
// Pass 1: heredocs and endless methods.

struct Heredoc {
    /// 0-based lines `body.first_line - 1 ... body.last_line - 1`.
    body_first: usize,
    body_last: usize,
    delimiter: String,
}

struct Endless {
    edit: Option<Edit>,
}

struct Prep {
    heredocs: Vec<Heredoc>,
    /// Heredoc openers' begin offsets, sorted.
    openers: Vec<usize>,
    /// The smallest opener begin per line.
    opener_by_line: HashMap<usize, usize>,
    /// `endless_methods_by_line`.
    endless: HashMap<usize, Endless>,
}

/// The opening of a heredoc string node (`str`/`dstr`/`xstr` with
/// `heredoc?`), if `node` is one.
fn heredoc_opening<'pr>(node: &Node<'pr>) -> Option<Location<'pr>> {
    let o = if let Some(s) = node.as_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_interpolated_string_node() {
        s.opening_loc()
    } else if let Some(s) = node.as_x_string_node() {
        Some(s.opening_loc())
    } else {
        node.as_interpolated_x_string_node()
            .map(|s| s.opening_loc())
    }?;
    o.as_slice().starts_with(b"<<").then_some(o)
}

fn range_of(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc_range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// The expression a Parser node has where Prism has a one-statement
/// `StatementsNode`.
fn unwrap_statements<'pr>(n: Node<'pr>) -> Node<'pr> {
    if let Some(s) = n.as_statements_node() {
        let mut body: Vec<Node<'pr>> = s.body().iter().collect();
        if body.len() == 1 {
            return body.pop().expect("one statement");
        }
    }
    n
}

/// The source text upstream gives a range: `Range#source`, from Parser's
/// buffer (UTF-8, CRLF as LF).
fn source_bytes(src: &SourceFile, b: usize, e: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(e - b);
    src.buffer_bytes(b, e, &mut out);
    out
}

/// End of a call's `send` (Parser's range excludes a literal block).
fn send_end(c: &ruby_prism::CallNode<'_>) -> usize {
    let has_block = c.block().is_some_and(|b| b.as_block_node().is_some());
    if !has_block {
        return c.location().end() as usize;
    }
    let mut end = c.location().start() as usize;
    if let Some(r) = c.receiver() {
        end = end.max(r.location().end() as usize);
    }
    for l in [
        c.call_operator_loc(),
        c.message_loc(),
        c.opening_loc(),
        c.closing_loc(),
    ]
    .into_iter()
    .flatten()
    {
        end = end.max(l.end() as usize);
    }
    if let Some(a) = c.arguments() {
        end = end.max(a.location().end() as usize);
    }
    end
}

struct PrepVisitor<'a> {
    cfg: &'a Config,
    src: &'a SourceFile,
    heredocs: Vec<Heredoc>,
    openers: Vec<usize>,
    endless: HashMap<usize, Endless>,
}

impl Prep {
    fn new(file: &super::FileContext<'_>, cfg: &Config) -> Prep {
        let mut v = PrepVisitor {
            cfg,
            src: file.source,
            heredocs: vec![],
            openers: vec![],
            endless: HashMap::new(),
        };
        let nodes = file.nodes();
        let kinds = [
            NodeKind::StringNode,
            NodeKind::XStringNode,
            NodeKind::InterpolatedStringNode,
            NodeKind::InterpolatedXStringNode,
            NodeKind::DefNode,
        ];
        // In the old walk's order: heredocs from the enter hooks, endless
        // defs from `visit_def_node`.
        for id in nodes.ids_of_any(&kinds) {
            let n = nodes.node(id);
            if let Some(d) = n.as_def_node() {
                if d.equal_loc().is_some() {
                    v.endless_def(&d);
                }
            } else if nodes.entered(id) {
                v.node(n);
            }
        }
        let idx = file.source.line_index();
        let mut openers = v.openers;
        openers.sort_unstable();
        let mut opener_by_line = HashMap::new();
        for &o in &openers {
            opener_by_line.entry(idx.line_of(o)).or_insert(o);
        }
        Prep {
            heredocs: v.heredocs,
            openers,
            opener_by_line,
            endless: v.endless,
        }
    }

    /// `after_heredoc_opener?(range)` for a range starting at `begin`.
    fn after_heredoc_opener(&self, src: &SourceFile, begin: usize) -> bool {
        let line = src.line_index().line_of(begin);
        self.opener_by_line.get(&line).is_some_and(|&o| o < begin)
    }

    /// The first heredoc opener in `begin..end`.
    fn opener_within(&self, begin: usize, end: usize) -> Option<usize> {
        let i = self.openers.partition_point(|&o| o < begin);
        self.openers.get(i).copied().filter(|&o| o < end)
    }
}

impl PrepVisitor<'_> {
    fn node(&mut self, node: &Node<'_>) {
        let Some(open) = heredoc_opening(node) else {
            return;
        };
        let (body, closing) = if let Some(s) = node.as_string_node() {
            (Some(s.content_loc().start()), s.closing_loc())
        } else if let Some(s) = node.as_x_string_node() {
            (Some(s.content_loc().start()), Some(s.closing_loc()))
        } else if let Some(s) = node.as_interpolated_string_node() {
            (
                s.parts().iter().next().map(|p| p.location().start()),
                s.closing_loc(),
            )
        } else if let Some(s) = node.as_interpolated_x_string_node() {
            (
                s.parts().iter().next().map(|p| p.location().start()),
                Some(s.closing_loc()),
            )
        } else {
            return;
        };
        let Some(closing) = closing else {
            return;
        };
        let idx = self.src.line_index();
        let close_start = closing.start() as usize;
        let body_start = body.map_or(close_start, |b| b as usize).min(close_start);
        let delimiter = String::from_utf8_lossy(closing.as_slice())
            .trim_matches(is_strip)
            .to_string();
        self.heredocs.push(Heredoc {
            body_first: idx.line_of(body_start),
            body_last: idx.line_of(close_start),
            delimiter,
        });
        self.openers.push(open.start() as usize);
    }

    fn endless_def(&mut self, d: &ruby_prism::DefNode<'_>) {
        let src = self.src;
        let (begin, end) = range_of(&d.as_node());
        let line = src.line_index().line_of(begin);
        let indent = display_column(src, begin);
        let body = d.body().map(unwrap_statements);
        let edit = if self.cfg.require_endless {
            body.and_then(|b| self.endless_block_edit(&b, indent))
        } else {
            body.map(|b| {
                // correct_to_multiline
                let mut r = b"def ".to_vec();
                let kw_end = d.def_keyword_loc().end() as usize;
                let name_start = d.name_loc().start() as usize;
                let recv = source_bytes(src, kw_end, name_start);
                let lead = recv
                    .iter()
                    .take_while(|&&c| c == 0 || util::is_space(c))
                    .count();
                r.extend_from_slice(&recv[lead..]);
                // `method_name`, a UTF-8 symbol.
                let name = d.name_loc();
                r.extend(source_bytes(
                    src,
                    name.start() as usize,
                    name.end() as usize,
                ));
                // `arguments(node)`: the source of a non-empty `args`.
                if d.parameters().is_some()
                    && let (Some(lp), Some(rp)) = (d.lparen_loc(), d.rparen_loc())
                {
                    r.extend(source_bytes(src, lp.start() as usize, rp.end() as usize));
                }
                r.push(b'\n');
                r.extend(std::iter::repeat_n(
                    b' ',
                    (indent as i64 + self.cfg.endless_indent).max(0) as usize,
                ));
                let (bb, be) = range_of(&b);
                r.extend(source_bytes(src, bb, be));
                r.push(b'\n');
                r.extend(std::iter::repeat_n(b' ', indent));
                r.extend_from_slice(b"end");
                Edit {
                    begin,
                    end,
                    replacement: r,
                    replacement_json: None,
                }
            })
        };
        self.endless.insert(line, Endless { edit });
    }

    /// `correct_endless_method_block_to_multiline`, when
    /// `correctable_endless_method_block?`.
    fn endless_block_edit(&self, body: &Node<'_>, indent: usize) -> Option<Edit> {
        let src = self.src;
        let idx = src.line_index();
        // (send_node range, receiver, params, opening, closing, block body)
        let (send, receiver, params, opening, closing, block_body) =
            if let Some(c) = body.as_call_node() {
                let b = c.block()?.as_block_node()?;
                (
                    (c.location().start() as usize, send_end(&c)),
                    c.receiver(),
                    b.parameters(),
                    b.opening_loc(),
                    b.closing_loc(),
                    b.body(),
                )
            } else {
                let l = body.as_lambda_node()?;
                (
                    loc_range(&l.operator_loc()),
                    None,
                    l.parameters(),
                    l.opening_loc(),
                    l.closing_loc(),
                    l.body(),
                )
            };
        if closing.as_slice() != b"}"
            || idx.line_of(opening.start() as usize) != idx.line_of(closing.start() as usize)
        {
            return None;
        }
        let block_body = block_body?;
        if let Some(r) = receiver {
            let (rb, re) = range_of(&r);
            if heredoc_opening(&r).is_some() || self.openers.iter().any(|&o| o >= rb && o < re) {
                return None;
            }
        }
        let mut r = source_bytes(src, send.0, send.1);
        r.extend_from_slice(b" do");
        if let Some(p) = params
            && let Some(bp) = p.as_block_parameters_node()
            && (bp.parameters().is_some() || bp.locals().iter().next().is_some())
        {
            r.push(b' ');
            let (pb, pe) = range_of(&p);
            r.extend(source_bytes(src, pb, pe));
        }
        r.push(b'\n');
        r.extend(std::iter::repeat_n(b' ', indent + 2));
        let (bb, be) = range_of(&block_body);
        r.extend(source_bytes(src, bb, be));
        r.push(b'\n');
        r.extend(std::iter::repeat_n(b' ', indent));
        r.extend_from_slice(b"end");
        let (b, e) = range_of(body);
        Some(Edit {
            begin: b,
            end: e,
            replacement: r,
            replacement_json: None,
        })
    }
}

// ---------------------------------------------------------------------------
// Pass 2: breakable ranges.

#[derive(Default)]
struct Breaks {
    /// `breakable_range_by_line_index`: the break's byte range, as wide
    /// as upstream's (a whole node, or one character).
    range: HashMap<usize, (usize, usize)>,
    /// `breakable_string_delimiters`.
    delims: HashMap<usize, u8>,
    /// `breakable_strings`.
    strings: HashMap<usize, StrNode>,
}

impl Breaks {
    /// The correction of `register_offense` for line `l`: an
    /// `insert_before` at each break range, in `break_ranges` order.
    fn corrector(&self, cfg: &Config, src: &SourceFile, l: usize) -> Option<Corrector> {
        let &first = self.range.get(&l)?;
        let pos = first.0;
        let delim = self.delims.get(&l).copied();
        let insertion = match delim {
            Some(d) => vec![d, b' ', b'\\', b'\n', d],
            None => b"\n".to_vec(),
        };
        let mut ranges = vec![first];
        if let (Some(node), Some(d)) = (self.strings.get(&l), delim)
            && node.end_begin.is_some()
        {
            // string_break_ranges
            let idx = src.line_index();
            let mut p = idx.char_offset(pos);
            loop {
                let mut rest = vec![d as char];
                rest.extend_from_slice(&node.src[p - node.begin..]);
                let len = rest.len();
                let r = StrNode {
                    src: rest,
                    begin: 0,
                    col: 0,
                    content_begin: 1,
                    end_begin: Some(len - 1),
                    starts_after_quote: true,
                };
                let Some(rp) = breakable_string_position(cfg.max, &r) else {
                    break;
                };
                p = p + rp - 1;
                ranges.push(char_range(src, char_boundary(src, p)));
            }
        }
        let mut c = Corrector::new(src.raw.len());
        for (b, e) in ranges {
            c.insert_before(b, e, insertion.clone()).ok()?;
        }
        Some(c)
    }
}

/// The byte where character `chars` begins. `util::byte_at_char` gives
/// the smallest byte whose `char_offset` is `chars`, and after a
/// multi-byte character that is the character's first trail byte (a trail
/// byte already counts the character it belongs to); step over trail
/// bytes, but not over the CR of a CRLF.
fn char_boundary(src: &SourceFile, chars: usize) -> usize {
    let idx = src.line_index();
    let len = src.raw.len();
    let mut b = util::byte_at_char(src, chars);
    while b < len && src.raw[b] != b'\r' && idx.char_offset(b + 1) == idx.char_offset(b) {
        b += 1;
    }
    b
}

/// `range_between(pos, pos + 1)` (in characters) for byte offset `p`.
fn char_range(src: &SourceFile, p: usize) -> (usize, usize) {
    let end = char_boundary(src, src.line_index().char_offset(p) + 1).min(src.raw.len());
    (p, end)
}

/// A Parser `str` node as `breakable_string_position` sees it, in
/// character offsets (its buffer's).
#[derive(Clone)]
struct StrNode {
    src: Vec<char>,
    begin: usize,
    col: usize,
    /// `loc.begin.end_pos` when it has delimiters, else `begin`.
    content_begin: usize,
    /// `loc.end.begin_pos`.
    end_begin: Option<usize>,
    starts_after_quote: bool,
}

/// `escape_sequence_start(text)`: char index of `ESCAPE_SEQUENCE_TAIL`'s
/// group.
fn escape_sequence_start(text: &[char]) -> Option<usize> {
    let s: String = text.iter().collect();
    let caps = escape_sequence_tail().captures(&s)?;
    let (b, _) = caps.pos(1)?;
    Some(char_idx(&s, b))
}

fn all_blank(chars: &[char]) -> bool {
    chars.iter().all(|&c| is_strip(c))
}

/// `breakable_string_position(node)`: the break's character offset.
fn breakable_string_position(max: i64, n: &StrNode) -> Option<usize> {
    let size = n.src.len();
    if ((n.col + size) as i64) < max {
        return None;
    }
    let mut end = breakable_string_range(max, n)?;
    if end > n.content_begin
        && n.starts_after_quote
        && all_blank(&n.src[n.content_begin - n.begin..end - n.begin])
    {
        end = breakable_string_range_at_limit(max, n)?;
    }
    // leaves_two_parts?
    if end <= n.content_begin {
        return None;
    }
    let content_len = n.end_begin.unwrap_or(n.begin + size) - n.begin;
    let offset = end - n.begin;
    let rest = if offset < content_len {
        &n.src[offset..content_len]
    } else {
        &[][..]
    };
    (!all_blank(rest)).then_some(end)
}

fn breakable_string_range(max: i64, n: &StrNode) -> Option<usize> {
    let size = n.src.len();
    let sub_len = ((max - 3 - n.col as i64).max(0) as usize).min(size);
    let sub = &n.src[..sub_len];
    if let Some(sp) = breakable_space_position(n, sub_len) {
        let upto = (sp + 1).min(sub_len);
        let e = escape_sequence_start(&sub[..upto]);
        Some(n.begin + e.unwrap_or(sp + 1))
    } else if let Some(e) = escape_sequence_start(sub) {
        Some(n.begin + e)
    } else {
        breakable_string_range_at_limit(max, n)
    }
}

fn breakable_space_position(n: &StrNode, sub_len: usize) -> Option<usize> {
    let content_len = n.end_begin.unwrap_or(n.begin + n.src.len()) - n.begin;
    let limit = content_len as i64 - 1;
    let sp = space_before_word(&n.src, sub_len as i64 - 1)?;
    if sp as i64 + 1 > limit {
        return space_before_word(&n.src, limit - 1);
    }
    Some(sp)
}

/// `node.source.rindex(/\s(?=\S)/, max_pos)`.
fn space_before_word(src: &[char], max_pos: i64) -> Option<usize> {
    if max_pos < 0 || src.is_empty() {
        return None;
    }
    let top = (max_pos as usize).min(src.len() - 1);
    (0..=top)
        .rev()
        .find(|&p| is_space(src[p]) && src.get(p + 1).is_some_and(|&c| !is_space(c)))
}

fn breakable_string_range_at_limit(max: i64, n: &StrNode) -> Option<usize> {
    let size = n.src.len() as i64;
    let adjustment = max - (n.col as i64 + size) - 3;
    if adjustment.abs() > size {
        return None;
    }
    let cut = (size + adjustment) as usize;
    let cut = size_before_whitespace_run(&n.src, cut);
    let e = escape_sequence_start(&n.src[..cut.min(n.src.len())]);
    Some(n.begin + e.unwrap_or(cut))
}

fn size_before_whitespace_run(text: &[char], size: usize) -> usize {
    if size == 0 {
        return 0;
    }
    if !text.get(size).is_some_and(|&c| is_space(c)) {
        return size;
    }
    text[..size]
        .iter()
        .rposition(|&c| !is_space(c))
        .unwrap_or(size)
}

#[derive(Clone, Copy)]
struct Elem {
    begin: usize,
    end: usize,
    heredoc: bool,
}

fn elem(n: &Node<'_>) -> Elem {
    let (begin, end) = range_of(n);
    Elem {
        begin,
        end,
        heredoc: heredoc_opening(n).is_some(),
    }
}

/// A breakable ancestor (`breakable_collection?` holds).
struct Anc {
    first_line: usize,
    elems: Vec<Elem>,
    could_break: Option<bool>,
}

/// The parent of a Parser `str`/`dstr`, as far as the cop asks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `pair`, `kwoptarg` or `array`: strings there are never split.
    Excluded,
    /// A `dstr`, with its `loc.begin` if it has one.
    Dstr(Option<(usize, usize)>),
    Other,
}

/// One candidate node of `check_for_breakable_node`.
struct Cand {
    begin: usize,
    /// `already_on_multiple_lines?`.
    multi: bool,
    elems: Vec<Elem>,
    movable: bool,
    /// The children `heredoc_begin_position` searches (call, array, hash).
    heredoc_children: Option<Vec<Elem>>,
    /// An array with square brackets (`compact_nested_array_break?`).
    square_array: bool,
}

struct Breaker<'a> {
    cfg: &'a Config,
    src: &'a SourceFile,
    prep: &'a Prep,
    line_len: &'a [usize],
    comment_lines: HashSet<usize>,
    kinds: Vec<Kind>,
    anc: Vec<Anc>,
    b: Breaks,
    /// Where `extract_breakable_node_from_elements` read a line past
    /// `processed_source.lines` (the node's start) and raised.
    raised: Vec<usize>,
}

/// Parser's arguments of a call (block pass last), and `process_args` of
/// them.
fn call_args(
    args: Option<&ruby_prism::ArgumentsNode<'_>>,
    block_arg: Option<&Node<'_>>,
) -> (Vec<Elem>, Vec<Elem>) {
    let mut plain = vec![];
    let mut kwhash: Option<Vec<Elem>> = None;
    if let Some(a) = args {
        for n in a.arguments().iter() {
            plain.push(elem(&n));
            kwhash = n
                .as_keyword_hash_node()
                .map(|h| h.elements().iter().map(|e| elem(&e)).collect());
        }
    }
    if let Some(b) = block_arg {
        plain.push(elem(b));
        kwhash = None;
    }
    let processed = match kwhash {
        Some(k) => {
            let mut p = plain[..plain.len() - 1].to_vec();
            p.extend(k);
            p
        }
        None => plain.clone(),
    };
    (plain, processed)
}

/// `chained_to_heredoc?`, starting from the call's receiver.
fn chained_to_heredoc(recv: Option<&Node<'_>>) -> bool {
    let Some(r) = recv else {
        return false;
    };
    if heredoc_opening(r).is_some() {
        return true;
    }
    let mut next = r.as_call_node().and_then(|c| c.receiver());
    while let Some(n) = next {
        if heredoc_opening(&n).is_some() {
            return true;
        }
        next = n.as_call_node().and_then(|c| c.receiver());
    }
    false
}

impl<'a> Breaker<'a> {
    fn run(
        cfg: &'a Config,
        file: &'a super::FileContext<'_>,
        prep: &'a Prep,
        line_len: &'a [usize],
        comments: &[crate::directives::Comment],
    ) -> Breaks {
        let src = file.source;
        let idx = src.line_index();
        let mut b = Breaker {
            cfg,
            src,
            prep,
            line_len,
            comment_lines: comments.iter().map(|c| idx.line_of(c.begin)).collect(),
            kinds: vec![],
            anc: vec![],
            b: Breaks::default(),
            raised: vec![],
        };
        if src.raw.contains(&b';') {
            b.semicolons(file);
        }
        b.visit(&file.parse.node());
        for &at in &b.raised {
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(util::line0(src, at) as u64 + 1),
                column: Some(util::column(src, at) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `length' for nil".into(),
            });
        }
        b.b
    }

    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    fn col(&self, byte: usize) -> usize {
        self.src.line_index().line_col(byte).1
    }

    fn after_heredoc_opener(&self, begin: usize) -> bool {
        self.prep.after_heredoc_opener(self.src, begin)
    }

    /// `check_for_breakable_semicolons`.
    fn semicolons(&mut self, file: &super::FileContext<'_>) {
        let raw = &self.src.raw;
        let tokens = file.tokens();
        for t in tokens.as_slice().iter().rev() {
            if t.kind != TokenKind::tSEMI {
                continue;
            }
            let p = t.end;
            if matches!(raw.get(p), Some(b'\r' | b'\n' | b';')) {
                continue;
            }
            if self.after_heredoc_opener(p) {
                continue;
            }
            // breakable_range_after_semicolon: the character after it.
            let l = self.line(p);
            self.b.range.insert(l, char_range(self.src, p));
        }
    }

    /// `check_for_breakable_block`.
    fn on_block(
        &mut self,
        expr_begin: usize,
        opening: &Location<'_>,
        closing: &Location<'_>,
        args_close: Option<usize>,
    ) {
        if self.line(opening.start() as usize) != self.line(closing.start() as usize) {
            return;
        }
        let li = self.line(expr_begin);
        if self.b.delims.contains_key(&li) {
            return;
        }
        let pos = match args_close {
            Some(p) => p + 1,
            None if closing.as_slice() == b"}" => opening.start() as usize + 1,
            None => opening.start() as usize + 2,
        };
        if self.after_heredoc_opener(pos) {
            return;
        }
        self.b.range.insert(li, char_range(self.src, pos));
    }

    /// The closing `|` of a block's arguments, when `arguments?`.
    fn block_args_close(params: Option<Node<'_>>) -> Option<usize> {
        let p = params?;
        let bp = p.as_block_parameters_node()?;
        if bp.parameters().is_none() && bp.locals().iter().next().is_none() {
            return None;
        }
        bp.closing_loc().map(|l| l.start() as usize)
    }

    fn block_node(&mut self, expr_begin: usize, lambda: bool, b: &ruby_prism::BlockNode<'_>) {
        let close = if lambda {
            None
        } else {
            Self::block_args_close(b.parameters())
        };
        self.on_block(expr_begin, &b.opening_loc(), &b.closing_loc(), close);
    }

    /// Visits a literal block's parameters and body.
    fn block_children(&mut self, b: &ruby_prism::BlockNode<'_>) {
        self.kinds.push(Kind::Other);
        if let Some(p) = b.parameters() {
            self.visit(&p);
        }
        if let Some(body) = b.body() {
            self.visit(&body);
        }
        self.kinds.pop();
    }

    /// `check_for_breakable_node`, after `breakable_collection?` held.
    fn candidate(&mut self, c: Cand) {
        let max = self.cfg.max;
        let first_line = self.line(c.begin);
        let Some(&len) = self.line_len.get(first_line) else {
            // `processed_source.lines[node.first_line - 1].length` on nil.
            self.raised.push(c.begin);
            return;
        };
        if len as i64 <= max {
            return;
        }
        if self.comment_lines.contains(&first_line) || c.multi {
            return;
        }
        // contained_by_breakable_collection_on_same_line? and
        // contained_by_multiline_collection_that_could_be_broken_up?
        if let Some(a) = self.anc.last_mut() {
            if a.first_line == first_line {
                return;
            }
            let could = match a.could_break {
                Some(v) => v,
                None => {
                    let v = children_could_be_broken_up(self.src, &a.elems);
                    a.could_break = Some(v);
                    v
                }
            };
            if could {
                return;
            }
        }
        // extract_first_element_over_column_limit
        let els = if c.movable {
            &c.elems[..]
        } else {
            &c.elems[1..]
        };
        let mut i = 0;
        while i < els.len()
            && self.col(els[i].begin) as i64 <= max
            && self.line(els[i].begin) == first_line
        {
            i += 1;
        }
        if let Some(children) = &c.heredoc_children
            && let Some(hp) = children
                .iter()
                .find_map(|ch| self.prep.opener_within(ch.begin, ch.end))
        {
            match els.iter().rposition(|e| e.begin <= hp) {
                None => return,
                Some(0) if els[0].end > hp => return,
                Some(ls) => i = i.min(ls + 1),
            }
        }
        let k = if i == 0 { 0 } else { i - 1 };
        let chosen = els[k];
        if c.square_array
            && c.movable
            && k == 0
            && self.src.raw[chosen.begin] == b'['
            && self.cfg.compact_array
        {
            return;
        }
        let li = self.line(chosen.begin);
        if self.b.range.contains_key(&li) || self.after_heredoc_opener(chosen.begin) {
            return;
        }
        // The whole node's `source_range`.
        self.b.range.insert(li, (chosen.begin, chosen.end));
    }

    fn push_anc(&mut self, begin: usize, elems: Vec<Elem>) -> bool {
        if elems.len() < 2 {
            return false;
        }
        let first_line = self.line(begin);
        self.anc.push(Anc {
            first_line,
            elems,
            could_break: None,
        });
        true
    }

    /// A Parser `send`/`csend`: the candidate, then its receiver and
    /// arguments with the call as their ancestor.
    #[allow(clippy::too_many_arguments)]
    fn send<'pr>(
        &mut self,
        begin: usize,
        end: usize,
        receiver: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block_arg: Option<Node<'pr>>,
        parenthesized: bool,
    ) {
        let (plain, processed) = call_args(args.as_ref(), block_arg.as_ref());
        if processed.len() >= 2 && !chained_to_heredoc(receiver.as_ref()) {
            let movable = parenthesized || plain.first().is_some_and(|e| e.heredoc);
            self.candidate(Cand {
                begin,
                multi: self.line(begin) != self.line(end),
                elems: processed.clone(),
                movable,
                heredoc_children: Some(plain),
                square_array: false,
            });
        }
        let pushed = self.push_anc(begin, processed);
        if let Some(r) = receiver {
            self.visit(&r);
        }
        if let Some(a) = args {
            for n in a.arguments().iter() {
                self.visit(&n);
            }
        }
        if let Some(b) = block_arg {
            self.visit(&b);
        }
        if pushed {
            self.anc.pop();
        }
    }

    /// `on_str` (with `SplitStrings`): `check_for_breakable_str`.
    fn on_str(
        &mut self,
        begin: usize,
        end: usize,
        own: Option<((usize, usize), (usize, usize))>,
        parent: Kind,
    ) {
        let li = self.line(begin);
        if self.b.range.contains_key(&li) || !self.breakable_string(begin, end, parent) {
            return;
        }
        let Some(delim) = self.string_delimiter(own.map(|o| o.0), parent) else {
            return;
        };
        let idx = self.src.line_index();
        let cbegin = idx.char_offset(begin);
        let node = StrNode {
            src: self.src.text(begin, end).chars().collect(),
            begin: cbegin,
            col: self.col(begin),
            content_begin: own.map_or(cbegin, |o| idx.char_offset(o.0.1)),
            end_begin: own.map(|o| idx.char_offset(o.1.0)),
            starts_after_quote: own.is_some()
                || matches!(parent, Kind::Dstr(Some((_, qe))) if qe == begin),
        };
        let Some(pos) = breakable_string_position(self.cfg.max, &node) else {
            return;
        };
        let pos = char_boundary(self.src, pos);
        self.b.range.insert(li, char_range(self.src, pos));
        self.b.delims.insert(li, delim);
        self.b.strings.insert(li, node);
    }

    /// `on_dstr` (with `SplitStrings`): `check_for_breakable_dstr`.
    fn on_dstr(
        &mut self,
        begin: usize,
        end: usize,
        own_begin: Option<(usize, usize)>,
        parent: Kind,
        children: usize,
        interps: &[(usize, usize)],
    ) {
        let li = self.line(begin);
        if self.b.range.contains_key(&li)
            || !self.breakable_string(begin, end, parent)
            || children == 1
        {
            return;
        }
        let Some(delim) = self.string_delimiter(own_begin, parent) else {
            return;
        };
        let max = self.cfg.max;
        for &(ib, ie) in interps {
            let (cb, ce) = (self.col(ib) as i64, self.col(ie) as i64);
            if !(cb < max && ce >= max) {
                continue;
            }
            // opens_string?
            if let Some((_, qe)) = own_begin
                && self.src.raw[qe..ib]
                    .iter()
                    .all(|&c| c == 0 || util::is_space(c))
            {
                continue;
            }
            self.b.range.insert(li, char_range(self.src, ib));
            self.b.delims.insert(li, delim);
            return;
        }
    }

    /// `breakable_string?` (SplitStrings is on; never a heredoc here).
    fn breakable_string(&self, begin: usize, end: usize, parent: Kind) -> bool {
        self.line(begin) == self.line(end)
            && parent != Kind::Excluded
            && !self.after_heredoc_opener(begin)
    }

    /// `string_delimiter(node)`.
    fn string_delimiter(&self, own_begin: Option<(usize, usize)>, parent: Kind) -> Option<u8> {
        let d = match (own_begin, parent) {
            (Some(b), _) => b,
            (None, Kind::Dstr(Some(b))) => b,
            _ => return None,
        };
        match &self.src.raw[d.0..d.1] {
            b"'" => Some(b'\''),
            b"\"" => Some(b'"'),
            _ => None,
        }
    }

    /// The Parser `str` nodes of a string literal (or part) spanning
    /// `begin..end`: one per source line.
    fn chunks(&self, begin: usize, end: usize, interpolating: bool) -> Vec<(usize, usize)> {
        let raw = &self.src.raw;
        let mut out = vec![];
        let mut s = begin;
        for i in begin..end {
            if raw[i] != b'\n' {
                continue;
            }
            if interpolating {
                let mut j = i;
                if j > begin && raw[j - 1] == b'\r' {
                    j -= 1;
                }
                let n = raw[begin..j]
                    .iter()
                    .rev()
                    .take_while(|&&c| c == b'\\')
                    .count();
                if n % 2 == 1 {
                    continue;
                }
            }
            out.push((s, i + 1));
            s = i + 1;
        }
        if s < end {
            out.push((s, end));
        }
        out
    }

    fn parent_kind(&self, depth: usize) -> Kind {
        self.kinds
            .len()
            .checked_sub(depth)
            .and_then(|i| self.kinds.get(i))
            .copied()
            .unwrap_or(Kind::Other)
    }
}

fn interpolating(opening: &[u8]) -> bool {
    match opening {
        [b'"', ..] => true,
        [b'%', b'q', ..] => false,
        [b'%', b'Q', ..] => true,
        [b'%', c, ..] => !c.is_ascii_alphanumeric(),
        _ => false,
    }
}

/// `compute_children_could_be_broken_up?`.
fn children_could_be_broken_up(src: &SourceFile, elems: &[Elem]) -> bool {
    let idx = src.line_index();
    let (Some(first), Some(last)) = (elems.first(), elems.last()) else {
        return false;
    };
    if idx.line_of(first.begin) == idx.line_of(last.end) {
        return false;
    }
    let mut last_seen: i64 = -1;
    for e in elems {
        if last_seen >= idx.line_of(e.begin) as i64 {
            return true;
        }
        last_seen = idx.line_of(e.end) as i64;
    }
    false
}

impl<'pr> Visit<'pr> for Breaker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let k = if node.as_array_node().is_some()
            || node.as_assoc_node().is_some()
            || node.as_optional_keyword_parameter_node().is_some()
        {
            Kind::Excluded
        } else if let Some(s) = node.as_interpolated_string_node() {
            match s.opening_loc() {
                Some(o) if o.as_slice().starts_with(b"<<") => Kind::Dstr(None),
                o => Kind::Dstr(o.map(|o| loc_range(&o))),
            }
        } else {
            Kind::Other
        };
        self.kinds.push(k);
    }

    fn visit_branch_node_leave(&mut self) {
        self.kinds.pop();
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let block = node.block();
        let lit = block.as_ref().and_then(|b| b.as_block_node());
        let begin = node.location().start() as usize;
        if let Some(b) = &lit {
            let lambda = node.name().as_slice() == b"lambda";
            self.block_node(begin, lambda, b);
        }
        let parenthesized = node.closing_loc().is_some_and(|l| l.as_slice() == b")");
        let block_arg = match &block {
            Some(b) if b.as_block_argument_node().is_some() => node.block(),
            _ => None,
        };
        self.send(
            begin,
            send_end(node),
            node.receiver(),
            node.arguments(),
            block_arg,
            parenthesized,
        );
        if let Some(b) = lit {
            self.block_children(&b);
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let lit = node.block().and_then(|b| b.as_block_node());
        if let Some(b) = &lit {
            self.block_node(node.location().start() as usize, false, b);
        }
        if let Some(a) = node.arguments() {
            for n in a.arguments().iter() {
                self.visit(&n);
            }
        }
        match lit {
            Some(b) => self.block_children(&b),
            None => {
                if let Some(b) = node.block() {
                    self.visit(&b);
                }
            }
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.block_node(node.location().start() as usize, false, &b);
            self.block_children(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.on_block(
            node.location().start() as usize,
            &node.opening_loc(),
            &node.closing_loc(),
            None,
        );
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        let (begin, end) = range_of(&node.as_node());
        let elems: Vec<Elem> = node.elements().iter().map(|e| elem(&e)).collect();
        if elems.len() >= 2 {
            self.candidate(Cand {
                begin,
                multi: self.line(begin) != self.line(end),
                elems: elems.clone(),
                movable: true,
                heredoc_children: Some(elems.clone()),
                square_array: node.opening_loc().is_some_and(|o| o.as_slice() == b"["),
            });
        }
        let pushed = self.push_anc(begin, elems);
        ruby_prism::visit_array_node(self, node);
        if pushed {
            self.anc.pop();
        }
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        let (begin, end) = range_of(&node.as_node());
        let elems: Vec<Elem> = node.elements().iter().map(|e| elem(&e)).collect();
        if elems.len() >= 2 {
            self.candidate(Cand {
                begin,
                multi: self.line(begin) != self.line(end),
                elems: elems.clone(),
                movable: true,
                heredoc_children: Some(elems.clone()),
                square_array: false,
            });
        }
        let pushed = self.push_anc(begin, elems);
        ruby_prism::visit_hash_node(self, node);
        if pushed {
            self.anc.pop();
        }
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if node.equal_loc().is_none()
            && let Some(p) = node.parameters()
        {
            let mut elems: Vec<Elem> = vec![];
            elems.extend(p.requireds().iter().map(|n| elem(&n)));
            elems.extend(p.optionals().iter().map(|n| elem(&n)));
            elems.extend(p.rest().iter().map(elem));
            elems.extend(p.posts().iter().map(|n| elem(&n)));
            elems.extend(p.keywords().iter().map(|n| elem(&n)));
            elems.extend(p.keyword_rest().iter().map(elem));
            elems.extend(p.block().iter().map(elem));
            elems.sort_by_key(|e| e.begin);
            if elems.len() >= 2 {
                let begin = node.location().start() as usize;
                let last = elems.last().expect("two elements").end;
                self.candidate(Cand {
                    begin,
                    multi: self.line(begin) != self.line(last),
                    elems,
                    movable: node.lparen_loc().is_some(),
                    heredoc_children: None,
                    square_array: false,
                });
            }
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let elems: Vec<Elem> = node.exceptions().iter().map(|e| elem(&e)).collect();
        let mut pushed = false;
        if elems.len() >= 2 {
            let begin = elems[0].begin;
            let end = elems.last().expect("two").end;
            self.candidate(Cand {
                begin,
                multi: self.line(begin) != self.line(end),
                elems: elems.clone(),
                movable: true,
                heredoc_children: Some(elems.clone()),
                square_array: false,
            });
            pushed = self.push_anc(begin, elems);
            // The `array` is the exceptions' parent.
            self.kinds.push(Kind::Excluded);
        }
        for e in node.exceptions().iter() {
            self.visit(&e);
        }
        if pushed {
            self.kinds.pop();
            self.anc.pop();
        }
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit_rescue_node(&s);
        }
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        let begin = node.location().start() as usize;
        let end = node.closing_loc().end() as usize;
        self.send(
            begin,
            end,
            node.receiver(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
            false,
        );
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        let begin = node.location().start() as usize;
        let end = node.closing_loc().end() as usize;
        self.send(
            begin,
            end,
            node.receiver(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
            false,
        );
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        let begin = node.location().start() as usize;
        let end = node.closing_loc().end() as usize;
        self.send(
            begin,
            end,
            node.receiver(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
            false,
        );
        self.visit(&node.value());
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        let (begin, end) = range_of(&node.as_node());
        self.send(
            begin,
            end,
            Some(node.receiver()),
            node.arguments(),
            node.block().map(|b| b.as_node()),
            false,
        );
    }

    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        if !self.cfg.split_strings {
            return;
        }
        let parent = self.parent_kind(1);
        match node.opening_loc() {
            Some(o) if o.as_slice().starts_with(b"<<") => {}
            Some(o) => {
                let (ob, oe) = loc_range(&o);
                if !matches!(&self.src.raw[ob..oe], b"'" | b"\"") {
                    return;
                }
                let Some(c) = node.closing_loc() else {
                    return;
                };
                let content = node.content_loc();
                let chunks = self.chunks(
                    content.start() as usize,
                    content.end() as usize,
                    interpolating(o.as_slice()),
                );
                let (b, e) = range_of(&node.as_node());
                if chunks.len() <= 1 {
                    self.on_str(b, e, Some(((ob, oe), loc_range(&c))), parent);
                } else {
                    // A multi-line `dstr` (never breakable) of one `str`
                    // per line.
                    for (cb, ce) in chunks {
                        self.on_str(cb, ce, None, Kind::Dstr(Some((ob, oe))));
                    }
                }
            }
            None => {
                let Kind::Dstr(Some(q)) = parent else {
                    return;
                };
                let (b, e) = range_of(&node.as_node());
                let interp = interpolating(&self.src.raw[q.0..q.1]);
                for (cb, ce) in self.chunks(b, e, interp) {
                    self.on_str(cb, ce, None, parent);
                }
            }
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if self.cfg.split_strings
            && !node
                .opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"))
        {
            let parent = self.parent_kind(2);
            let own = node.opening_loc().map(|o| loc_range(&o));
            let (b, e) = range_of(&node.as_node());
            let parts: Vec<Node<'pr>> = node.parts().iter().collect();
            let interps: Vec<(usize, usize)> = parts
                .iter()
                .filter(|p| p.as_embedded_statements_node().is_some())
                .map(range_of)
                .collect();
            self.on_dstr(b, e, own, parent, parts.len(), &interps);
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_uri_as_uri_parse() {
        // `URI.parse` (Ruby 3.3.6, uri 0.13.1) not raising InvalidURIError.
        for (s, want) in [
            ("http://example.com", true),
            ("https://a.b/c?d=e#f", true),
            ("http://ex%ample.com", false),
            ("http://[::1]:80/", true),
            ("ftp:foo", false),
            ("ftp://x/y;type=a", true),
            ("ldap://h/dc?x#f", false),
            ("ldap://h/dc?x", true),
            ("ldap:opaque", false),
            ("http:foo", true),
            ("http://a b", false),
            ("http://\u{e9}.com", false),
            ("http://a.com/%zz", false),
            ("http://a.com/{x}", false),
            ("mailto:a@b.com", true),
            // Upstream raises InvalidComponentError (the cop errors out).
            ("mailto:foo", false),
            ("http://a.com/a|b", false),
            ("http://a.com:x/", false),
            ("http://a@b@c/", false),
            ("http://a.com/#a#b", false),
            ("Foo::Bar", true),
            ("http://", true),
            ("http:", true),
        ] {
            assert_eq!(valid_uri(s), want, "{s}");
        }
    }

    #[test]
    fn uri_regexp_scans_like_ruby() {
        let m = UriMatcher::new(Some(&Value::array(vec![
            Value::Str("http".into()),
            Value::Str("https".into()),
        ])))
        .unwrap();
        let line = "# see http://example.com/a?b=c and Http::Foo, https://x.org.";
        let found: Vec<&str> = m.matches(line).iter().map(|&(b, e)| &line[b..e]).collect();
        assert_eq!(found, ["http://example.com/a?b=c", "https://x.org."]);
        assert!(UriMatcher::new(None).is_ok());
    }

    #[test]
    fn escape_sequences() {
        let start = |s: &str| escape_sequence_start(&s.chars().collect::<Vec<_>>());
        assert_eq!(start("abc"), None);
        assert_eq!(start("ab\\\\"), None);
        assert_eq!(start("ab\\u00"), Some(2));
        assert_eq!(start("ab\\\\\\x4"), Some(4));
        assert_eq!(start("a\\M-\\C-"), Some(1));
    }

    #[test]
    fn regexp_escape_as_ruby() {
        assert_eq!(regexp_escape("a b\t-#."), "a\\ b\\t\\-\\#\\.");
    }

    /// The 1-based lines of the offenses, and the cop errors' classes, for
    /// `src` with `AllowedPatterns` (YAML) and Max 18.
    fn run_patterns(src: &[u8], patterns: &str) -> (Vec<usize>, Vec<String>) {
        let (lines, errors) = run(src, &format!("  Max: 18\n  AllowedPatterns: {patterns}\n"));
        (lines, errors.into_iter().map(|e| e.0).collect())
    }

    /// Offense lines and `(class, line, column)` of the errors with this
    /// `Layout/LineLength` configuration (indented YAML).
    #[allow(clippy::type_complexity)]
    fn run(src: &[u8], cop_yml: &str) -> (Vec<usize>, Vec<(String, u64, u64)>) {
        use crate::config::{ConfigOptions, ConfigStore};
        use crate::cops::NativeCop;
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-line-length-{}-{}",
            std::process::id(),
            N.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\nLayout/LineLength:\n{cop_yml}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = LineLength
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = super::super::FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let idx = source.line_index();
        let lines = offenses.iter().map(|o| idx.line_of(o.begin) + 1).collect();
        let errors = file
            .errors
            .borrow()
            .iter()
            .chain(file.end_errors.borrow().iter())
            .map(|e| (e.class.clone(), e.line.unwrap_or(0), e.column.unwrap_or(0)))
            .collect();
        std::fs::remove_dir_all(&dir).ok();
        (lines, errors)
    }

    #[test]
    fn heredoc_end_line_cuts_lines() {
        let long = "z".repeat(30);
        let cfg = "  Max: 20\n  AllowHeredoc: false\n";
        // A heredoc on the last code line: `lines` stops at its `__END__`,
        // and a breakable call further down raises (even with no long line).
        let src = format!("foo(<<~X)\n  {long}\n__END__\n  #{{bar(a, b)}} {long}\n  #{{[1]}}\nX\n");
        let (lines, errors) = run(src.as_bytes(), cfg);
        assert_eq!(lines, vec![2]);
        assert_eq!(errors, vec![("NoMethodError".into(), 4, 4)]);
        let (lines, errors) = run(b"foo(<<~X)\n__END__\n  #{{a: 1, b: 2}}\nX\n", cfg);
        assert!(lines.is_empty());
        assert_eq!(errors, vec![("NoMethodError".into(), 3, 4)]);
        // Code after the heredoc: no cut.
        let src = format!("foo(<<~X)\n__END__\n  #{{bar(a, b)}} {long}\nX\ny\n");
        let (lines, errors) = run(src.as_bytes(), cfg);
        assert_eq!(lines, vec![3]);
        assert!(errors.is_empty());
        // A real data section.
        let src = format!("x\n__END__\n{long}\n");
        let (lines, errors) = run(src.as_bytes(), cfg);
        assert!(lines.is_empty() && errors.is_empty());
    }

    #[test]
    fn binary_high_bytes_in_no_character_class() {
        // As Ruby matching an ASCII-8BIT line: a high byte is neither a
        // control nor a printable character.
        let src = b"# encoding: binary\nx = \"\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\"\ny = 'aaaaaaaaaaaaaaaa'\n";
        assert_eq!(run_patterns(src, "['[[:cntrl:]]']"), (vec![2, 3], vec![]));
        assert_eq!(run_patterns(src, "['[^[:print:]]']"), (vec![3], vec![]));
        assert_eq!(run_patterns(src, "['[^\\x00-\\x7f]']"), (vec![3], vec![]));
        // A pattern only regexp comments make look fixed-UTF-8 is not.
        assert_eq!(
            run_patterns(src, "['(?#\\p{L})[^\\x00-\\x7f]']"),
            (vec![3], vec![])
        );
    }

    #[test]
    fn binary_high_bytes_and_fixed_utf8_patterns() {
        // `match?` raises on the first long line with high bytes; earlier
        // offenses stay, later lines go unchecked.
        let src = b"# encoding: binary\nz = 'aaaaaaaaaaaaaaaa'\nx = \"\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\xe9\"\ny = 'aaaaaaaaaaaaaaaa'\n";
        let err = vec!["Encoding::CompatibilityError".to_string()];
        assert_eq!(run_patterns(src, "['\\p{Cc}']"), (vec![2], err.clone()));
        assert_eq!(run_patterns(src, "['\\u00e9']"), (vec![2], err.clone()));
        // Patterns are tried in order: one that matches first exempts the
        // line, and an ASCII-only line matches a fixed pattern as usual.
        assert_eq!(
            run_patterns(src, "['x =', '\\p{Cc}']"),
            (vec![2, 4], vec![])
        );
        assert_eq!(run_patterns(src, "['y =', '\\p{Cc}']"), (vec![2], err));
    }
}
