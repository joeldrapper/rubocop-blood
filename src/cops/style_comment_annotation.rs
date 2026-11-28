//! `Style/CommentAnnotation`: annotation keywords (`TODO`, `FIXME`, ...)
//! must be upper case and followed by a colon (or not, with
//! `RequireColon: false`), a space and a note.
//!
//! The cop works on `processed_source.comments` only, so there is no AST
//! mapping: Prism's comment list ([`crate::directives::comments`]) is the
//! list Parser gives, in the same order, with the same ranges (`=begin`
//! blocks are one comment, including their trailing newline). Upstream's
//! pieces:
//!
//! - `first_comment_line?`: the first comment, or one whose start line is
//!   more than one past the previous comment's start line.
//! - `inline_comment?`: `Util#comment_line?` (`/^\s*#/`) fails on the
//!   source line the comment starts on. This reads the whole line, so a
//!   comment after a multi-line string whose last line starts with `#` is
//!   not inline, and an `=begin` block always is.
//! - `AnnotationComment`: `comment.text.match(regex)` with
//!   `/^(# ?)(\b#{Regexp.union(keywords sorted by -length)}\b)(\s*:)?(\s+)?(\S+)?/i`,
//!   compiled on Onigmo semantics ([`crate::config::regex`]: Unicode `\b`,
//!   ASCII `\s`, Unicode case folding). `^` is a line anchor, so in an
//!   `=begin` block the match can start on a later line; upstream still
//!   places the range at the comment's start plus the margin's length
//!   (`bounds`), in characters, which is reproduced.
//! - `keyword.upcase` / `keyword.capitalize`: Ruby's full case mapping
//!   without context (no final sigma), with titlecase for the first
//!   character of `capitalize`.
//!
//! Corrections are `corrector.replace(range, "KEYWORD: ")` (or
//! `"KEYWORD "`), so they are `edits`. An offense without a note gets an
//! empty corrector upstream (`next if annotation.note.nil?`), i.e. it is not
//! correctable.

use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Style/CommentAnnotation";

const MSG_COLON_STYLE: &str = "Annotation keywords like `%<keyword>s` should be all upper case, \
                               followed by a colon, and a space, then a note describing the problem.";
const MSG_SPACE_STYLE: &str = "Annotation keywords like `%<keyword>s` should be all upper case, \
                               followed by a space, then a note describing the problem.";
const MISSING_NOTE: &str = "Annotation comment, with keyword `%<keyword>s`, is missing a note.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CommentAnnotation),
    notes: "zero diffs: spec corpus, 5 repos (src + default), RequireColon: false and custom/non-ASCII/empty Keywords on default repos and an adversarial set (=begin, CRLF, Latin-1); -a/-A autocorrect on rails/mastodon/discourse and specs; invalid Keywords go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct CommentAnnotation;

impl super::NativeCop for CommentAnnotation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['Keywords']`: `sort_by` needs an array, and
        // `Regexp.union` strings (anything else raises upstream).
        let keywords: Vec<String> = match cop_config.get("Keywords") {
            Some(Value::Array(items)) => items
                .iter()
                .map(|v| match v {
                    Value::Str(s) => Ok(s.clone()),
                    _ => Err(format!("Keywords item {}", v.inspect())),
                })
                .collect::<Result<_, _>>()?,
            Some(v) => return Err(format!("Keywords {}", v.inspect())),
            None => return Err("Keywords missing".into()),
        };
        let regex = annotation_regex(&keywords)
            .map_err(|e| format!("Keywords regexp {keywords:?}: {e}"))?;
        Ok(Box::new(Configured {
            require_colon: cop_config.get("RequireColon").is_some_and(Value::truthy),
            regex,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// The cop for one configuration.
struct Configured {
    /// `cop_config['RequireColon']` (truthiness).
    require_colon: bool,
    /// `AnnotationComment#regex`.
    regex: onig::Regex,
}

/// `AnnotationComment#split_comment`'s captures.
struct Annotation {
    /// `margin.length` in characters.
    margin: usize,
    keyword: String,
    colon: Option<String>,
    space: Option<String>,
    note: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        self.check(file.source, file.parse)
    }
}

impl Configured {
    /// `on_new_investigation`.
    fn check(
        &self,
        src: &crate::source::SourceFile,
        parse: &ruby_prism::ParseResult<'_>,
    ) -> Vec<Offense> {
        let idx = src.line_index();
        let comments = crate::directives::comments(parse);
        let lines: Vec<usize> = comments.iter().map(|c| idx.line_of(c.begin)).collect();
        let mut out = Vec::new();
        for (i, c) in comments.iter().enumerate() {
            // `first_comment_line?(comments, index) || inline_comment?(comment)`
            let first = i == 0 || lines[i - 1] + 1 < lines[i];
            if !first && comment_line(&src.line_text(lines[i])) {
                continue;
            }
            let text = src.text(c.begin, c.end);
            let Some(a) = self.split_comment(&text) else {
                continue;
            };
            if !annotation(&a) || correct(&a, self.require_colon) {
                continue;
            }
            // `bounds`: character offsets from the comment's start.
            let start_char = idx.char_offset(c.begin) + a.margin;
            let len = a.keyword.chars().count()
                + a.colon.as_deref().map_or(0, |s| s.chars().count())
                + a.space.as_deref().map_or(0, |s| s.chars().count());
            let begin = byte_of_char(idx, c.begin, c.end, start_char);
            let end = byte_of_char(idx, c.begin, c.end, start_char + len);
            let (message, edits) = if a.note {
                let msg = if self.require_colon {
                    MSG_COLON_STYLE
                } else {
                    MSG_SPACE_STYLE
                };
                let upcased = upcase(&a.keyword);
                let replacement = if self.require_colon {
                    format!("{upcased}: ")
                } else {
                    format!("{upcased} ")
                };
                let edit = Edit {
                    begin,
                    end,
                    replacement: replacement.into_bytes(),
                    replacement_json: None,
                };
                (msg, vec![edit])
            } else {
                (MISSING_NOTE, vec![])
            };
            out.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: message.replace("%<keyword>s", &a.keyword),
                begin,
                end,
                correctable: !edits.is_empty(),
                edits,
                ..Default::default()
            });
        }
        out
    }

    /// `split_comment`: `nil` captures for a failed match (`false` there
    /// leaves every attribute but `margin` nil, and `annotation?` false).
    fn split_comment(&self, text: &str) -> Option<Annotation> {
        let caps = self.regex.captures(text)?;
        let keyword = caps.at(2)?.to_string();
        Some(Annotation {
            margin: caps.at(1).map_or(0, |s| s.chars().count()),
            keyword,
            colon: caps.at(3).map(str::to_string),
            space: caps.at(4).map(str::to_string),
            note: caps.at(5).is_some(),
        })
    }
}

/// `AnnotationComment#annotation?`: `keyword_appearance? &&
/// !just_keyword_of_sentence?`.
fn annotation(a: &Annotation) -> bool {
    let appearance = a.colon.is_some() || a.space.is_some();
    let sentence =
        a.keyword == capitalize(&a.keyword) && a.colon.is_none() && a.space.is_some() && a.note;
    appearance && !sentence
}

/// `AnnotationComment#correct?(colon:)`.
fn correct(a: &Annotation, colon: bool) -> bool {
    if a.space.is_none() || !a.note {
        return false;
    }
    if a.keyword != upcase(&a.keyword) {
        return false;
    }
    a.colon.is_none() == !colon
}

/// `Util#comment_line?`: `/^\s*#/` on the comment's source line (one line,
/// so `^` is its start).
fn comment_line(line: &str) -> bool {
    line.trim_start_matches([' ', '\t', '\n', '\x0B', '\x0C', '\r'])
        .starts_with('#')
}

/// The byte in `begin..=end` at which the `char`th character of the buffer
/// starts (the first such byte; `end` when it is past the comment).
fn byte_of_char(idx: &crate::source::LineIndex, begin: usize, end: usize, char: usize) -> usize {
    let (mut lo, mut hi) = (begin, end);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if idx.char_offset(mid) < char {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// `AnnotationComment#regex`.
fn annotation_regex(keywords: &[String]) -> Result<onig::Regex, onig::Error> {
    let mut sorted: Vec<&String> = keywords.iter().collect();
    sorted.sort_by_key(|k| std::cmp::Reverse(k.chars().count()));
    // `Regexp.union([])` is `/(?!)/`.
    let union = if sorted.is_empty() {
        "(?!)".to_string()
    } else {
        sorted
            .iter()
            .map(|k| regexp_escape(k))
            .collect::<Vec<_>>()
            .join("|")
    };
    let pat = format!(r"^(# ?)(\b(?i:{union})\b)(\s*:)?(\s+)?(\S+)?");
    crate::config::regex::compile(&pat, 1)
}

/// Ruby's `Regexp.escape`.
fn regexp_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0C' => out.push_str("\\f"),
            '\x0B' => out.push_str("\\v"),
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

/// `String#upcase`: full mapping, per character.
fn upcase(s: &str) -> String {
    s.chars().flat_map(char::to_uppercase).collect()
}

/// `String#capitalize`: the first character titlecased, the rest
/// downcased (per character: Ruby has no final-sigma rule).
fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return String::new();
    };
    let mut out = titlecase(first);
    out.extend(chars.flat_map(char::to_lowercase));
    out
}

/// Titlecase mapping (UnicodeData and SpecialCasing) where it differs from
/// the uppercase one.
fn titlecase(c: char) -> String {
    let special: Option<&str> = match c {
        '\u{1C4}'..='\u{1C6}' => Some("\u{1C5}"),
        '\u{1C7}'..='\u{1C9}' => Some("\u{1C8}"),
        '\u{1CA}'..='\u{1CC}' => Some("\u{1CB}"),
        '\u{1F1}'..='\u{1F3}' => Some("\u{1F2}"),
        'ß' => Some("Ss"),
        'ŉ' => Some("\u{2BC}N"),
        '\u{FB00}' => Some("Ff"),
        '\u{FB01}' => Some("Fi"),
        '\u{FB02}' => Some("Fl"),
        '\u{FB03}' => Some("Ffi"),
        '\u{FB04}' => Some("Ffl"),
        '\u{FB05}' | '\u{FB06}' => Some("St"),
        '\u{587}' => Some("\u{535}\u{582}"),
        '\u{FB13}' => Some("\u{544}\u{576}"),
        '\u{FB14}' => Some("\u{544}\u{565}"),
        '\u{FB15}' => Some("\u{544}\u{56B}"),
        '\u{FB16}' => Some("\u{54E}\u{576}"),
        '\u{FB17}' => Some("\u{544}\u{56D}"),
        _ => None,
    };
    if let Some(s) = special {
        return s.to_string();
    }
    let cp = c as u32;
    // Georgian Mkhedruli letters are their own titlecase.
    if (0x10D0..=0x10FA).contains(&cp) || (0x10FD..=0x10FF).contains(&cp) {
        return c.to_string();
    }
    // Greek letters with ypogegrammeni titlecase to the prosgegrammeni
    // forms (one character).
    let greek = match cp {
        0x1F80..=0x1F87 | 0x1F90..=0x1F97 | 0x1FA0..=0x1FA7 => Some(cp + 8),
        0x1F88..=0x1F8F | 0x1F98..=0x1F9F | 0x1FA8..=0x1FAF => Some(cp),
        0x1FB3 | 0x1FBC => Some(0x1FBC),
        0x1FC3 | 0x1FCC => Some(0x1FCC),
        0x1FF3 | 0x1FFC => Some(0x1FFC),
        _ => None,
    };
    if let Some(t) = greek.and_then(char::from_u32) {
        return t.to_string();
    }
    c.to_uppercase().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(
        src: &str,
        keywords: &[&str],
        require_colon: bool,
    ) -> Vec<(usize, usize, String, String)> {
        let source = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let keywords: Vec<String> = keywords.iter().map(|s| s.to_string()).collect();
        let cop = Configured {
            require_colon,
            regex: annotation_regex(&keywords).unwrap(),
        };
        let mut v: Vec<_> = cop
            .check(&source, &parse)
            .into_iter()
            .map(|o| {
                let rep = o
                    .edits
                    .first()
                    .map(|e| String::from_utf8(e.replacement.clone()).unwrap())
                    .unwrap_or_default();
                (o.begin, o.end, o.message, rep)
            })
            .collect();
        v.sort();
        v
    }

    const KW: &[&str] = &["TODO", "FIXME", "OPTIMIZE", "HACK", "REVIEW", "NOTE"];

    #[test]
    fn basic() {
        let v = run("# TODO make better\n", KW, true);
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].0, v[0].1), (2, 7));
        assert_eq!(v[0].3, "TODO: ");
        assert!(run("# TODO: make better\n", KW, true).is_empty());
        assert!(run("# TODO make better\n", KW, false).is_empty());
        let v = run("# fixme: x\n", KW, false);
        assert_eq!(v[0].3, "FIXME ");
        assert!(run("# Optimize if you want.\n# Hack is fun.\n", KW, true).is_empty());
        assert!(run("# Todo.destroy(1)\n", KW, true).is_empty());
        let v = run("# HACK:\n", KW, true);
        assert_eq!(
            v[0].2,
            "Annotation comment, with keyword `HACK`, is missing a note."
        );
        assert_eq!(v[0].3, "");
    }

    #[test]
    fn consecutive_lines() {
        assert!(run("# foo\n# TODO make better\n", KW, true).is_empty());
        assert_eq!(run("x # foo\ny # TODO make better\n", KW, true).len(), 1);
        assert!(run("# x\n", &[], true).is_empty());
    }

    #[test]
    fn begin_block() {
        let v = run("=begin\n# TODO foo\n=end\n", KW, true);
        assert_eq!(v.len(), 1);
        assert_eq!((v[0].0, v[0].1), (2, 7));
    }

    #[test]
    fn case_mapping() {
        assert_eq!(capitalize("\u{1C6}a"), "\u{1C5}a");
        assert_eq!(capitalize("ßa"), "Ssa");
        assert_eq!(capitalize("ΣΑΣ"), "Σασ");
        assert_eq!(upcase("ﬁ"), "FI");
    }
}
