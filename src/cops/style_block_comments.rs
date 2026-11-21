//! `Style/BlockComments`, on Prism's comment list.
//!
//! Upstream (rubocop 1.92.3) walks `processed_source.comments`, reports
//! every `document?` comment (`=begin`/`=end`) at its `source_range`, and
//! corrects it by removing the first `"=begin\n".length` (7) characters,
//! removing the last `"\n=end".length` (5) characters, and prefixing the
//! lines in between with `# `. Everything is character arithmetic on the
//! comment's range, so this port does the same arithmetic on upstream's
//! character offsets (`LineIndex::char_offset`) and maps the results back
//! to raw bytes (`util::byte_at_char`); CRLF and multi-byte characters
//! fall out of that mapping.
//!
//! Parser-vs-Prism mapping:
//!
//! * A `document?` comment is Prism's `EmbDocComment`. Both run from `=`
//!   of `=begin` through the newline after `=end` (or the end of the file).
//! * Engine quirk reproduced: when the comment ends the file without a
//!   newline after `=end`, the Parser gem (`parser_whitequark`) ends its
//!   range two characters past the end of the buffer (its lexer's padding),
//!   while Prism's translation (`parser_prism`) ends it at the end of the
//!   file. The offense range keeps that overflow.
//!
//! Upstream quirks reproduced (none of them fixed):
//!
//! * `eq_end` is the last 5 characters, or, when `comment.text` has no
//!   trailing line break (`chomp == text`), the 4 characters ending 2
//!   before the range's end. With Parser's overflowing range that is
//!   exactly `=end`; with Prism's it removes two characters before `=end`
//!   and leaves `nd` (`=begin\nfoo\n=end` becomes `# fond`).
//! * `=begin`/`=end` followed by text on the same line: only 7 characters
//!   are removed at the start and 5 at the end, whatever they are.
//! * A text that ends with a lone CR at the end of the file counts as
//!   having a line break (`chomp` strips `\r`).
//! * `parts` raising: with Prism, an `=begin\n=end` (plus up to one more
//!   character) ending the file makes `range_between` raise `ArgumentError`
//!   (end before begin); with Parser, a comment ending in a lone CR at the
//!   end of the file makes `corrector.remove(eq_end)` raise `IndexError`
//!   (range outside the source). Either aborts `on_new_investigation`: that
//!   comment's offense is not added, later comments are not looked at, and
//!   the error is reported without a location. A directive that disables
//!   the offense skips the corrector block, so then nothing raises.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::CommentType;

pub const COP_NAME: &str = "Style/BlockComments";

const MSG: &str = "Do not use block comments.";
/// `"=begin\n".length`
const BEGIN_LENGTH: usize = 7;
/// `"\n=end".length`
const END_LENGTH: usize = 5;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockComments),
    notes: "zero diffs: spec corpus, 5 repos (default + src), -a/-A difftest; \
            EOF/CR/CRLF/multibyte edge cases and their upstream errors under both parser engines",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BlockComments;

impl super::NativeCop for BlockComments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// Parser gem ranges (the end-of-file overflow), else Prism's.
    whitequark: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let raw = &src.raw;
        let idx = src.line_index();
        let byte = |chars: usize| super::util::byte_at_char(src, chars);
        let mut offenses = Vec::new();
        for c in file.parse.comments() {
            if c.type_() != CommentType::EmbDocComment {
                continue;
            }
            let loc = c.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            let last = raw[..e].last().copied();
            // Upstream's `source_range` in characters.
            let begin_pos = idx.char_offset(b);
            let mut end_pos = idx.char_offset(e);
            if self.whitequark && last != Some(b'\n') {
                end_pos += 2;
            }
            let (off_begin, off_end) = (byte(begin_pos), byte(end_pos));
            let mut offense = Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: off_begin,
                end: off_end,
                correctable: true,
                ..Default::default()
            };
            if !file.offense_enabled(COP_NAME, off_begin, off_end) {
                // `enabled_lines?` is false: the corrector block never runs.
                offense.correctable = false;
                offenses.push(offense);
                continue;
            }
            // `parts`
            let eq_begin = (begin_pos, begin_pos + BEGIN_LENGTH);
            let chomped = matches!(last, Some(b'\n' | b'\r'));
            let eq_end = if chomped {
                (end_pos - END_LENGTH, end_pos)
            } else {
                (end_pos - END_LENGTH - 1, end_pos - 2)
            };
            let contents = (eq_begin.1, eq_end.0);
            if contents.1 < contents.0 {
                file.cop_error(error(
                    "ArgumentError",
                    "Parser::Source::Range: end_pos must not be less than begin_pos".into(),
                ));
                break;
            }
            let total = idx.char_offset(raw.len());
            let mut edits = Vec::new();
            let mut out_of_bounds = None;
            for (range, text) in [
                (eq_begin, Some(Vec::new())),
                (
                    contents,
                    (contents.0 != contents.1).then(|| {
                        let mut text = Vec::new();
                        src.buffer_bytes(byte(contents.0), byte(contents.1), &mut text);
                        comment_out(&text)
                    }),
                ),
                (eq_end, Some(Vec::new())),
            ] {
                let Some(replacement) = text else { continue };
                if range.1 > total {
                    out_of_bounds = Some(range);
                    break;
                }
                edits.push(Edit {
                    begin: byte(range.0),
                    end: byte(range.1),
                    replacement,
                    replacement_json: None,
                });
            }
            if let Some((rb, re)) = out_of_bounds {
                file.cop_error(error(
                    "IndexError",
                    format!("The range {rb}...{re} is outside the bounds of the source"),
                ));
                break;
            }
            offense.edits = edits;
            offenses.push(offense);
        }
        offenses
    }
}

fn error(class: &str, message: String) -> super::CopError {
    // Raised in `on_new_investigation`, which has no node.
    super::CopError {
        cop: COP_NAME,
        line: None,
        column: None,
        class: class.into(),
        message,
    }
}

/// `contents.source.gsub(/\A/, '# ').gsub("\n\n", "\n#\n")
/// .gsub(/\n(?=[^#])/, "\n# ")`
/// on `Range#source` (the buffer's bytes: UTF-8, CRLF as LF).
fn comment_out(contents: &[u8]) -> Vec<u8> {
    let mut bytes = b"# ".to_vec();
    let mut i = 0;
    while i < contents.len() {
        if contents[i..].starts_with(b"\n\n") {
            bytes.extend_from_slice(b"\n#\n");
            i += 2;
        } else {
            bytes.push(contents[i]);
            i += 1;
        }
    }
    let mut out = Vec::with_capacity(bytes.len() + 16);
    for (i, &ch) in bytes.iter().enumerate() {
        out.push(ch);
        if ch == b'\n' && bytes.get(i + 1).is_some_and(|&n| n != b'#') {
            out.extend_from_slice(b"# ");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::comment_out;

    #[test]
    fn comments_out_contents() {
        assert_eq!(comment_out(b"a\n\nb\n"), b"# a\n#\n# b\n");
        assert_eq!(
            comment_out(b"# a\n#b\n\n\nc\n  d\n"),
            b"# # a\n#b\n#\n# \n# c\n#   d\n"
        );
    }
}
