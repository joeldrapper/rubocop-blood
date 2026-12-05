//! `Lint/MisplacedMagicComment`: magic comments placed where Ruby ignores
//! them.
//!
//! A port of upstream's cop (rubocop 1.92.3). It reads no AST, only
//! `processed_source.comments`, `processed_source.lines`, the buffer's lines
//! and `sorted_tokens`, so the Parser-vs-Prism mapping is about those:
//!
//! * `processed_source.comments` = `crate::directives::comments` (Prism's
//!   comments, as Parser lists them: an inline comment ends before the CR
//!   of a CRLF; `=begin` blocks are one comment, never magic-shaped here).
//! * `comment.text` is the buffer's text (UTF-8, CRLF as LF). For matching,
//!   a binary file's non-ASCII bytes stand as U+FFFD, which no
//!   `[[:alnum:]]` or `\s` matches, as for Ruby's ASCII-8BIT strings.
//! * `processed_source.lines[n]` = the buffer line (no line break); every
//!   line the cop reads precedes a comment, so the `__END__` cut never
//!   applies.
//! * `sorted_tokens.find { !comment? }` = [`super::FileContext::tokens`]'s
//!   first non-`tCOMMENT` token by `begin_pos` (a deferred `tNL` counts as
//!   code, as upstream).
//! * `MagicComment.parse(text)` is [`MagicComment::parse`]
//!   (`util::magic_comment`, upstream's regexps on Onigmo). `Encoding.find` is
//!   `crate::source::encodings::Encoding::find` (`internal` is nil).
//!
//! Corrections are the same corrector calls: `remove` of the comment's whole
//! lines (or the comment and the spaces before it), and `insert_before` /
//! `insert_after` on `buffer.line_range(target)`. An offense is correctable
//! only when its block left the corrector non-empty (a conflicting encoding
//! comment, or a `frozen_string_literal` held back while an encoding comment
//! moves in, are not).

use super::util::magic_comment::MagicComment;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::directives::Comment;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use crate::source::encodings::Encoding;
use std::borrow::Cow;

pub const COP_NAME: &str = "Lint/MisplacedMagicComment";

pub const COP: super::Cop = super::Cop {
    native: Some(&MisplacedMagicComment),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (15 offenses), 30 edge-case files (BOM, CRLF, binary, shebang, Emacs/Vim, `=begin`, `__END__`; 41 offenses) at Ruby 2.7 and 3.4, src+default rails/mastodon/discourse/sinatra/rubocop-rspec (0 offenses); autocorrect -a/-A on rails/mastodon/discourse, specs -A (18 files corrected) and the edge files -A (35 corrected). No config options.",
};

const MSG_ENCODING: &str = "The `encoding` magic comment is ignored unless placed on the first \
                            line (or below a shebang on the first line).";
const MSG_ABOVE_SHEBANG: &str = "A magic comment above a shebang renders the shebang ineffective.";

pub struct MisplacedMagicComment;

struct Cfg;

impl super::NativeCop for MisplacedMagicComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if file.source.raw.is_empty() {
            return vec![];
        }
        let mut cx = Cx::new(file);
        cx.check_magic_comment_above_shebang();
        for i in 0..cx.comments.len() {
            cx.check_comment(i);
        }
        cx.offenses
    }
}

struct Cx<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    comments: Vec<Comment>,
    /// `comment.text` as matched (see [`match_text`]).
    texts: Vec<String>,
    offenses: Vec<Offense>,
}

impl<'a, 'f> Cx<'a, 'f> {
    fn new(file: &'a super::FileContext<'f>) -> Self {
        let src = file.source;
        let comments = crate::directives::comments(file.parse);
        let texts = comments
            .iter()
            .map(|c| match_text(src, c.begin, c.end).into_owned())
            .collect();
        Cx {
            file,
            src,
            comments,
            texts,
            offenses: vec![],
        }
    }

    /// 1-based `comment.source_range.line`.
    fn line(&self, i: usize) -> usize {
        self.src.line_index().line_of(self.comments[i].begin) + 1
    }

    /// `processed_source.lines[line1 - 1]`, as matched.
    fn line_text(&self, line1: usize) -> Cow<'a, str> {
        let idx = self.src.line_index();
        let line0 = line1 - 1;
        if line0 >= idx.line_count() {
            return Cow::Borrowed("");
        }
        let start = idx.line_start(line0);
        let end = super::util::line_end_of(&self.src.raw, start);
        match_text(self.src, start, end)
    }

    fn add(&mut self, i: usize, message: String, corrector: Option<Corrector>) {
        let c = self.comments[i];
        // `add_offense` drops a second offense at the same range.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == c.begin && o.end == c.end)
        {
            return;
        }
        let corrector = corrector.filter(|c| !c.is_empty());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message,
            begin: c.begin,
            end: c.end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    fn check_comment(&mut self, i: usize) {
        let text = self.texts[i].as_str();
        if !magic_comment_shaped(text) {
            return;
        }
        let magic = MagicComment::parse(text);
        if !magic.valid() {
            return;
        }
        if let Some(encoding) = magic.encoding() {
            if !known_encoding(&encoding) {
                return;
            }
            self.check_encoding_comment(i);
        } else if magic.frozen_string_literal_specified() {
            self.check_top_block_comment(i, "frozen_string_literal");
        }
    }

    fn shebang(&self) -> bool {
        self.src.raw.starts_with(b"#!")
    }

    fn effective_encoding_line(&self) -> usize {
        if self.shebang() { 2 } else { 1 }
    }

    fn check_encoding_comment(&mut self, i: usize) {
        if !self.misplaced_encoding_position(i) {
            return;
        }
        let corrector = self.correct_encoding_comment(i);
        self.add(i, MSG_ENCODING.to_string(), corrector);
    }

    fn misplaced_encoding_position(&self, i: usize) -> bool {
        let line = self.line(i);
        if line == self.effective_encoding_line() && self.comment_starts_line(i) {
            return false;
        }
        !self.preceded_only_by_magic_comments(i)
    }

    fn correct_encoding_comment(&self, i: usize) -> Option<Corrector> {
        let mut corrector = Corrector::new(self.src.raw.len());
        match self.effective_encoding_comment() {
            None => self.move_comment(&mut corrector, i, self.effective_encoding_line())?,
            Some(e) => {
                if comment_encoding(&self.texts[e]) == comment_encoding(&self.texts[i]) {
                    let (b, e) = self.comment_removal_range(i);
                    corrector.remove(b, e).ok()?;
                }
            }
        }
        Some(corrector)
    }

    fn check_top_block_comment(&mut self, i: usize, directive: &str) {
        let Some(first) = self
            .file
            .tokens()
            .sorted()
            .find(|t| !t.comment())
            .map(|t| t.begin)
        else {
            return;
        };
        if self.comments[i].begin <= first {
            return;
        }
        let message = format!("The `{directive}` magic comment is ignored after any code.");
        let corrector = if self.encoding_comment_moving_in() {
            // Upstream's block `next`s: an empty corrector.
            None
        } else {
            let mut corrector = Corrector::new(self.src.raw.len());
            self.move_comment(&mut corrector, i, self.top_block_insertion_line())
                .map(|()| corrector)
        };
        self.add(i, message, corrector);
    }

    fn encoding_comment_moving_in(&self) -> bool {
        if self.effective_encoding_comment().is_some() {
            return false;
        }
        (0..self.comments.len())
            .any(|i| self.known_encoding_comment(i) && self.misplaced_encoding_position(i))
    }

    fn effective_encoding_comment(&self) -> Option<usize> {
        let line = self.effective_encoding_line();
        (0..self.comments.len()).find(|&i| {
            self.line(i) == line
                && self.comment_starts_line(i)
                && MagicComment::parse(&self.texts[i]).encoding().is_some()
        })
    }

    fn known_encoding_comment(&self, i: usize) -> bool {
        let text = &self.texts[i];
        if !magic_comment_shaped(text) {
            return false;
        }
        MagicComment::parse(text)
            .encoding()
            .is_some_and(|e| known_encoding(&e))
    }

    fn top_block_insertion_line(&self) -> usize {
        let line = self.effective_encoding_line();
        if self.effective_encoding_comment().is_some() {
            line + 1
        } else {
            line
        }
    }

    fn check_magic_comment_above_shebang(&mut self) {
        let Some(i) = (0..self.comments.len()).find(|&i| {
            self.line(i) > 1
                && self.texts[i].starts_with("#!")
                && super::util::column(self.src, self.comments[i].begin) == 0
        }) else {
            return;
        };
        if !self.preceded_only_by_magic_comments(i) {
            return;
        }
        self.add(i, MSG_ABOVE_SHEBANG.to_string(), None);
    }

    fn preceded_only_by_magic_comments(&self, i: usize) -> bool {
        (1..self.line(i)).all(|n| {
            let text = self.line_text(n);
            (n == 1 && text.starts_with("#!")) || MagicComment::parse(&text).valid()
        })
    }

    fn comment_starts_line(&self, i: usize) -> bool {
        ruby_lstrip(&self.line_text(self.line(i))).starts_with('#')
    }

    /// `move_comment`; `None` where upstream would raise.
    fn move_comment(&self, corrector: &mut Corrector, i: usize, target_line: usize) -> Option<()> {
        let (b, e) = self.comment_removal_range(i);
        corrector.remove(b, e).ok()?;
        let idx = self.src.line_index();
        let target0 = target_line - 1;
        if target0 >= idx.line_count() {
            return None;
        }
        let start = idx.line_start(target0);
        let end = super::util::line_end_of(&self.src.raw, start);
        let text = self.buffer_text(i);
        if self.line(i) < target_line {
            let mut s = vec![b'\n'];
            s.extend_from_slice(&text);
            corrector.insert_after(start, end, s).ok()?;
        } else {
            let mut s = text.into_owned();
            s.push(b'\n');
            corrector.insert_before(start, end, s).ok()?;
        }
        Some(())
    }

    /// `comment.text` as inserted: the buffer's text (raw bytes for binary).
    fn buffer_text(&self, i: usize) -> Cow<'a, [u8]> {
        let c = self.comments[i];
        if self.src.encoding().is_binary() {
            let mut out = Vec::new();
            self.src.buffer_bytes(c.begin, c.end, &mut out);
            return Cow::Owned(out);
        }
        match self.src.text(c.begin, c.end) {
            Cow::Borrowed(s) => Cow::Borrowed(s.as_bytes()),
            Cow::Owned(s) => Cow::Owned(s.into_bytes()),
        }
    }

    fn comment_removal_range(&self, i: usize) -> (usize, usize) {
        let c = self.comments[i];
        let raw = &self.src.raw;
        if self.comment_starts_line(i) {
            let e = super::util::whole_lines_removal(raw, c.begin, c.end);
            (e.begin, e.end)
        } else {
            // `range_with_surrounding_space(side: :left)`: spaces/tabs,
            // then newlines.
            let mut b = c.begin;
            while b > 0 && matches!(raw[b - 1], b' ' | b'\t') {
                b -= 1;
            }
            loop {
                if b > 0 && raw[b - 1] == b'\n' {
                    b -= 1;
                    if b > 0 && raw[b - 1] == b'\r' {
                        b -= 1;
                    }
                } else {
                    break;
                }
            }
            (b, c.end)
        }
    }
}

/// The text upstream's regexps see for `begin..end`: the buffer's text; a
/// binary file's non-ASCII bytes are single characters no `[[:alnum:]]` or
/// `\s` matches, U+FFFD stands for each.
fn match_text(src: &SourceFile, begin: usize, end: usize) -> Cow<'_, str> {
    if !src.encoding().is_binary() {
        return src.text(begin, end);
    }
    let bytes = &src.raw[begin..end];
    let mut out = String::with_capacity(bytes.len());
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
            // CRLF is LF in the buffer.
        } else if b.is_ascii() {
            out.push(b as char);
        } else {
            out.push('\u{FFFD}');
        }
    }
    Cow::Owned(out)
}

/// `/\A#(?![^#]*#)/`: a `#` first and no other.
fn magic_comment_shaped(text: &str) -> bool {
    text.strip_prefix('#')
        .is_some_and(|rest| !rest.contains('#'))
}

/// `Encoding.find(name)` does not raise.
fn known_encoding(name: &str) -> bool {
    Encoding::find(name).is_ok()
}

/// `Encoding.find(MagicComment.parse(text).encoding)`, nil on ArgumentError
/// (and for `internal`).
fn comment_encoding(text: &str) -> Option<&'static str> {
    let name = MagicComment::parse(text).encoding()?;
    Encoding::find(&name).ok().flatten().map(|e| e.name)
}

/// `String#lstrip`: ASCII whitespace and NUL.
fn ruby_lstrip(s: &str) -> &str {
    s.trim_start_matches(['\0', '\t', '\n', '\x0b', '\x0c', '\r', ' '])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helpers() {
        assert!(magic_comment_shaped("# encoding: x"));
        assert!(!magic_comment_shaped("#   # -*- coding: UTF-8 -*-"));
        assert!(!magic_comment_shaped("=begin\n# encoding: x\n=end"));
        assert!(known_encoding("utf-8"));
        assert!(known_encoding("internal"));
        assert!(!known_encoding("force"));
        assert_eq!(
            comment_encoding("# -*- coding: binary -*-"),
            Some("ASCII-8BIT")
        );
        assert_eq!(
            comment_encoding("# encoding: ascii-8bit"),
            Some("ASCII-8BIT")
        );
        assert_eq!(comment_encoding("# encoding: internal"), None);
        assert_eq!(ruby_lstrip("\0 \t# a"), "# a");
    }
}
