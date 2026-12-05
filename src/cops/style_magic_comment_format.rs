//! `Style/MagicCommentFormat`, on the comment list and the token stream.
//!
//! Upstream looks at the comments on the lines before the first non-comment
//! token (`each_comment_in_lines(0...first_non_comment_token.line)`, so only
//! comments that start on such a line), keeps those that
//! `MagicComment.parse(text).valid?` (see [`super::util::magic_comment`]),
//! and scans each one's whole text with two regexps:
//!
//! - `DIRECTIVE_REGEXP`, the union of `MagicComment::KEYWORDS` with `/i`,
//!   anywhere in the text (no word boundaries: `fileencoding` holds
//!   `encoding`, a value can hold a directive);
//! - `VALUE_REGEXP`, `(?:DIRECTIVE: *)(.*?)(?=;|$)` (the `"\s"` in upstream's
//!   double-quoted source is a space), so an Emacs comment's last value runs
//!   through the closing `-*-`.
//!
//! A directive offends when it holds the wrong separator or the wrong
//! capitalization, a value when its capitalization is wrong; each is
//! replaced (`tr` of the separator, Ruby's `downcase`/`upcase`). Directive
//! offenses come first, and a value at a range a directive offense already
//! took is dropped (`current_offense_locations`). Nothing is reported when
//! Parser has no AST. With autocorrect, an overlapping directive and value
//! correction clobber, and upstream's cop stops there (see
//! [`stop_at_clobbering`]).

use super::util::magic_comment::{self, KEYWORDS, MagicComment};
use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use onig::Regex;
use std::sync::OnceLock;

pub const COP_NAME: &str = "Style/MagicCommentFormat";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MagicCommentFormat),
    notes: "zero offense and autocorrect (-a/-A) diffs: spec corpus, real-world corpus (default \
            and own config, plus stress configs), stress corpus of mixed Emacs/Vim/simple magic \
            comments under every EnforcedStyle x DirectiveCapitalization x ValueCapitalization \
            on Ruby 2.7 and 3.4 (bar a Latin-1 file whose correction grows every pass, which \
            upstream never finishes)",
};

pub struct MagicCommentFormat;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Capitalization {
    Lowercase,
    Uppercase,
}

impl Capitalization {
    fn name(self) -> &'static str {
        match self {
            Capitalization::Lowercase => "lowercase",
            Capitalization::Uppercase => "uppercase",
        }
    }

    /// `replace_capitalization`.
    fn apply(self, text: &str) -> String {
        match self {
            Capitalization::Lowercase => magic_comment::downcase(text),
            Capitalization::Uppercase => magic_comment::upcase(text),
        }
    }
}

struct Configured {
    kebab: bool,
    directive: Option<Capitalization>,
    value: Option<Capitalization>,
    /// `format(MSG, style: expected_style)`.
    directive_message: String,
}

/// `directive_capitalization` / `value_capitalization`: `nil`, or a
/// `SupportedCapitalizations` entry upstream knows how to apply.
fn capitalization(
    cop_config: &crate::config::CopConfig,
    key: &str,
) -> Result<Option<Capitalization>, String> {
    use crate::config::value::Value;
    let name = match cop_config.get(key) {
        None | Some(Value::Nil) => return Ok(None),
        Some(Value::Str(s) | Value::Sym(s)) => s.as_str(),
        Some(v) => return Err(format!("unsupported {key} {}", v.to_s())),
    };
    let cap = match name {
        "lowercase" => Capitalization::Lowercase,
        "uppercase" => Capitalization::Uppercase,
        _ => return Err(format!("unsupported {key} {name}")),
    };
    // `valid_capitalization?` raises unless it is supported.
    match cop_config.get("SupportedCapitalizations") {
        Some(Value::Array(a))
            if a.iter()
                .any(|v| matches!(v, Value::Str(s) | Value::Sym(s) if s == name)) =>
        {
            Ok(Some(cap))
        }
        _ => Err(format!("{key} {name} is not in SupportedCapitalizations")),
    }
}

impl super::NativeCop for MagicCommentFormat {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let kebab = match cop_config.str("EnforcedStyle") {
            Some("snake_case") => false,
            Some("kebab_case") => true,
            _ => return Err("unsupported EnforcedStyle".to_string()),
        };
        let directive = capitalization(cop_config, "DirectiveCapitalization")?;
        let value = capitalization(cop_config, "ValueCapitalization")?;
        // `[directive_capitalization, style].compact.join(' ').gsub(/_?case\b/, '')`.
        let style = match (directive, kebab) {
            (None, false) => "snake",
            (None, true) => "kebab",
            (Some(Capitalization::Lowercase), false) => "lower snake",
            (Some(Capitalization::Lowercase), true) => "lower kebab",
            (Some(Capitalization::Uppercase), false) => "upper snake",
            (Some(Capitalization::Uppercase), true) => "upper kebab",
        };
        Ok(Box::new(Configured {
            kebab,
            directive,
            value,
            directive_message: format!("Prefer {style} case for magic comments."),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// `CommentRange::DIRECTIVE_REGEXP`.
fn directive_regexp() -> &'static Regex {
    static R: OnceLock<Regex> = OnceLock::new();
    R.get_or_init(|| {
        let union: Vec<String> = KEYWORDS.iter().map(|k| format!("(?i:{k})")).collect();
        crate::config::regex::compile(&union.join("|"), 0).expect("built-in regexp compiles")
    })
}

/// `CommentRange::VALUE_REGEXP`.
fn value_regexp() -> &'static Regex {
    static R: OnceLock<Regex> = OnceLock::new();
    R.get_or_init(|| {
        let union: Vec<String> = KEYWORDS.iter().map(|k| format!("(?i:{k})")).collect();
        let src = format!("(?:(?:{}): *)(.*?)(?=;|$)", union.join("|"));
        crate::config::regex::compile(&src, 0).expect("built-in regexp compiles")
    })
}

/// `processed_source.blank?`.
fn blank(root: &ruby_prism::Node<'_>) -> bool {
    root.as_program_node()
        .is_some_and(|p| p.statements().body().iter().next().is_none())
}

/// A comment's text as upstream's Ruby string, and how its offsets map
/// back to the raw source.
enum Text {
    /// The raw bytes (UTF-8, or ASCII): offsets are raw offsets.
    Raw,
    /// A binary source with non-ASCII bytes ([`magic_comment::binary_text`]):
    /// character offsets are byte offsets.
    Binary,
    /// Transcoded to UTF-8: character offsets, from the comment's column.
    Transcoded { line0: usize, col: usize },
}

struct Comment {
    begin: usize,
    text: String,
    kind: Text,
}

impl Comment {
    fn new(source: &SourceFile, begin: usize, end: usize) -> Option<Comment> {
        let bytes = &source.raw[begin..end];
        let enc = source.encoding();
        if bytes.is_ascii() || (!enc.is_binary() && enc.name == "UTF-8") {
            let text = std::str::from_utf8(bytes).ok()?.to_string();
            return Some(Comment {
                begin,
                text,
                kind: Text::Raw,
            });
        }
        if enc.is_binary() {
            return Some(Comment {
                begin,
                text: magic_comment::binary_text(bytes),
                kind: Text::Binary,
            });
        }
        let (line, col) = source.line_index().line_col(begin);
        Some(Comment {
            begin,
            text: source.text(begin, end).into_owned(),
            kind: Text::Transcoded {
                line0: line - 1,
                col,
            },
        })
    }

    /// Raw byte offset of the text's byte offset `i`.
    fn raw(&self, source: &SourceFile, i: usize) -> usize {
        match self.kind {
            Text::Raw => self.begin + i,
            Text::Binary => self.begin + self.text[..i].chars().count(),
            Text::Transcoded { line0, col } => {
                source.byte_at(line0, col + self.text[..i].chars().count())
            }
        }
    }

    /// The replacement bytes for `text`, in the buffer's encoding.
    fn bytes(&self, text: String) -> Vec<u8> {
        match self.kind {
            Text::Binary => magic_comment::binary_bytes(&text),
            _ => text.into_bytes(),
        }
    }
}

fn check(file: &super::FileContext<'_>, cfg: &Configured) -> Vec<Offense> {
    if blank(&file.parse.node()) {
        return vec![];
    }
    let source = file.source;
    let comments = crate::directives::comments(file.parse);
    let mut offenses: Vec<Offense> = Vec::new();
    let mut limit: Option<usize> = None;
    // `comment_index`: the last comment starting on each line.
    let mut lines_seen: Vec<(usize, crate::directives::Comment)> = Vec::new();
    for c in &comments {
        let line = source.line_index().line_of(c.begin) + 1;
        match lines_seen.last_mut() {
            Some((l, last)) if *l == line => *last = *c,
            _ => lines_seen.push((line, *c)),
        }
    }
    for (line, c) in lines_seen {
        let Some(comment) = Comment::new(source, c.begin, c.end) else {
            continue;
        };
        if !MagicComment::parse(&comment.text).valid() {
            continue;
        }
        // `0...first_non_comment_token.line`, computed on the first
        // candidate only.
        let limit = *limit.get_or_insert_with(|| {
            let tokens = file.tokens();
            tokens
                .as_slice()
                .iter()
                .find(|t| !t.comment())
                .map_or(usize::MAX, |t| tokens.line(t))
        });
        if line >= limit {
            break;
        }
        investigate_comment(source, &comment, cfg, &mut offenses);
    }
    if file.autocorrect {
        stop_at_clobbering(file, &mut offenses);
    }
    offenses
}

/// With autocorrect, `add_offense` merges each correction into the cop's
/// corrector, and a directive and a value correction can overlap (a value
/// holding a directive keyword). The `ClobberingError` then escapes
/// `on_new_investigation`: that offense is lost, the error is reported
/// without a location, and nothing after it is added.
fn stop_at_clobbering(file: &super::FileContext<'_>, offenses: &mut Vec<Offense>) {
    let len = file.source.raw.len();
    let mut corrector = crate::corrector::Corrector::new(len);
    let clobbered = offenses.iter().position(|o| {
        if !file.enabled_lines(COP_NAME, o.begin, o.end) {
            return false;
        }
        let mut c = crate::corrector::Corrector::new(len);
        for e in &o.edits {
            // One replacement per offense: it can't clobber on its own.
            let _ = c.replace(e.begin, e.end, e.replacement.clone());
        }
        corrector.merge(&c).is_err()
    });
    if let Some(i) = clobbered {
        offenses.truncate(i);
        // Raised from `on_new_investigation`: no node, so no location.
        file.cop_error(super::CopError {
            cop: COP_NAME,
            line: None,
            column: None,
            class: "Parser::ClobberingError".to_string(),
            message: "Parser::Source::TreeRewriter detected clobbering".to_string(),
        });
    }
}

fn investigate_comment(
    source: &SourceFile,
    comment: &Comment,
    cfg: &Configured,
    offenses: &mut Vec<Offense>,
) {
    let text = comment.text.as_str();
    let (wrong, right) = if cfg.kebab { ('_', '-') } else { ('-', '_') };
    let wrong_cap = |s: &str, cap: Option<Capitalization>| cap.is_some_and(|c| c.apply(s) != s);
    let add = |offenses: &mut Vec<Offense>, b: usize, e: usize, msg: &str, repl: String| {
        let (begin, end) = (comment.raw(source, b), comment.raw(source, e));
        if offenses.iter().any(|o| o.begin == begin && o.end == end) {
            return;
        }
        let edit = Edit {
            begin,
            end,
            replacement: comment.bytes(repl),
            replacement_json: None,
        };
        offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    };
    for m in directive_regexp().find_iter(text) {
        let d = &text[m.0..m.1];
        if d.contains(wrong) || wrong_cap(d, cfg.directive) {
            let cased = match cfg.directive {
                Some(c) => c.apply(d),
                None => d.to_string(),
            };
            let repl = cased.replace(wrong, &right.to_string());
            add(offenses, m.0, m.1, &cfg.directive_message, repl);
        }
    }
    let Some(cap) = cfg.value else {
        return;
    };
    let msg = format!("Prefer {} for magic comment values.", cap.name());
    for caps in value_regexp().captures_iter(text) {
        let Some((b, e)) = caps.pos(1) else {
            continue;
        };
        let v = &text[b..e];
        if wrong_cap(v, Some(cap)) {
            add(offenses, b, e, &msg, cap.apply(v));
        }
    }
}
