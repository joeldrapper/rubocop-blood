//! `Style/InlineComment`, on Prism's comment list.
//!
//! Upstream (rubocop 1.92.3) walks `processed_source.comments` and reports
//! every comment whose first line (`processed_source[comment.loc.line - 1]`)
//! does not match `comment_line?` (`/^\s*#/`), unless its text starts with
//! `# rubocop:enable`, `# rubocop:disable` or `# rubocop:todo`. The offense
//! is the comment's `source_range`.
//!
//! Upstream quirks reproduced:
//!
//! * `=begin`/`=end` comments (Prism's `EmbDocComment`) always start their
//!   line with `=`, so every one of them is reported, over its whole range.
//! * Engine quirk: an `=begin` comment ending the file without a newline
//!   after `=end` ends two characters past the end of the buffer under the
//!   Parser gem (`parser_whitequark`), at the end of the file under
//!   `parser_prism` (see `style_block_comments.rs`).
//! * The directive check is on the comment's own text only, so
//!   `x # rubocop:disable Foo` is not reported while `x # rubocop: disable`
//!   and `x #rubocop:disable` are.

use crate::offense::{Offense, Severity};
use ruby_prism::CommentType;

pub const COP_NAME: &str = "Style/InlineComment";

const MSG: &str = "Avoid trailing inline comments.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InlineComment),
    notes: "0 diffs: spec corpus, 10 corpus variants; edge fixtures under default config, \
            TargetRubyVersion 2.7 (parser_whitequark) and 3.4 (parser_prism) on edge + 2 repos: \
            directives (disable/enable/todo, `#rubocop:`, `# rubocop: `, Rubocop), =begin/=end \
            incl. at EOF without newline, CRLF, lone CR, BOM, tabs, \\v/\\f, heredocs and \
            interpolation lines, multi-line strings, __END__ in =begin and data, multibyte, \
            ISO-8859-1, invalid UTF-8, shebang/magic comments, csend, numbered/it params, \
            endless def; no autocorrect upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct InlineComment;

impl super::NativeCop for InlineComment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        Ok(Box::new(Configured {
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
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
        let mut offenses = Vec::new();
        for c in file.parse.comments() {
            let loc = c.location();
            let (b, mut e) = (loc.start() as usize, loc.end() as usize);
            let embdoc = c.type_() == CommentType::EmbDocComment;
            if !embdoc {
                let line_start = raw[..b]
                    .iter()
                    .rposition(|&x| x == b'\n')
                    .map_or(0, |i| i + 1);
                if comment_line(&raw[line_start..]) || directive(&raw[b..e]) {
                    continue;
                }
            } else if self.whitequark && raw[..e].last() != Some(&b'\n') {
                let idx = src.line_index();
                e = super::util::byte_at_char(src, idx.char_offset(e) + 2);
            }
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: b,
                end: e,
                ..Default::default()
            });
        }
        offenses
    }
}

/// `comment_line?(line)`: `/^\s*#/` on the comment's first line. The line
/// runs to the next LF; Ruby's `\s` is ASCII whitespace (CR included).
fn comment_line(line: &[u8]) -> bool {
    line.iter()
        .find(|&&ch| !matches!(ch, b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c'))
        == Some(&b'#')
}

/// `comment.text.match?(/\A# rubocop:(enable|disable|todo)/)`.
fn directive(text: &[u8]) -> bool {
    ["enable", "disable", "todo"]
        .iter()
        .any(|d| text.starts_with(format!("# rubocop:{d}").as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::{comment_line, directive};

    #[test]
    fn helpers() {
        assert!(comment_line(b"  # foo\nbar"));
        assert!(comment_line(b"\t\r# foo"));
        assert!(!comment_line(b"x # foo"));
        assert!(!comment_line(b"\n# foo"));
        assert!(directive(b"# rubocop:disable Foo"));
        assert!(directive(b"# rubocop:todo"));
        assert!(!directive(b"#rubocop:disable Foo"));
        assert!(!directive(b"# rubocop: disable Foo"));
    }
}
