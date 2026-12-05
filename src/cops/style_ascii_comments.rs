//! `Style/AsciiComments`, on Prism's comment list.
//!
//! Upstream (rubocop 1.92.3) walks `processed_source.comments` and, for each
//! comment whose text is not `ascii_only?` and has a non-ASCII character
//! (`scan(/[^[:ascii:]]/)`) outside `AllowedChars`, reports the first run of
//! non-ASCII characters (`match(/[^[:ascii:]]+/)`). The comment list maps
//! one to one: Parser's `#` comments and `=begin`/`=end` documents are
//! Prism's inline and embdoc comments, and neither counts `__END__` data.
//!
//! Upstream works on the buffer's text, so this port does too: the
//! comment's text re-encoded to UTF-8 (`SourceFile::text`), its characters
//! counted as upstream's character offsets (`LineIndex::char_offset`) and
//! mapped back to raw bytes (`util::byte_at_char`).
//!
//! Upstream quirks reproduced:
//!
//! * `AllowedChars` entries are compared with each single character as
//!   strings (`Array#-`), so an entry longer than one character never
//!   allows anything; `nil`/`false` allow nothing; a non-array value makes
//!   `Array#-` raise `TypeError` (left to the bridge).
//! * In a binary (`ASCII-8BIT`) source every byte is a character and none
//!   of the high ones equals a UTF-8 `AllowedChars` entry (`String#eql?`
//!   across incompatible encodings), so every non-ASCII byte is reported.

use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Style/AsciiComments";

const MSG: &str = "Use only ascii symbols in comments.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AsciiComments),
    notes: "0 diffs: spec corpus, 5 repos own and default config, full spec-suite difftest, AllowedChars variants (multi-char, nil, non-string), binary/EUC-JP/Shift_JIS/CRLF sources, =begin and __END__; no autocorrect",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct AsciiComments;

impl super::NativeCop for AsciiComments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['AllowedChars'] || []`
        let allowed = match cop_config.get("AllowedChars") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => Vec::new(),
            Some(Value::Array(items)) => items
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.clone()),
                    // Never equal to a one-character string.
                    _ => None,
                })
                .collect(),
            Some(other) => {
                return Err(format!(
                    "AllowedChars {other:?} is not an array (Array#- raises)"
                ));
            }
        };
        Ok(Box::new(Configured { allowed }))
    }
}

struct Configured {
    allowed: Vec<String>,
}

impl Configured {
    fn allowed(&self, c: char) -> bool {
        let mut buf = [0u8; 4];
        let s: &str = c.encode_utf8(&mut buf);
        self.allowed.iter().any(|a| a == s)
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let idx = src.line_index();
        let binary = src.encoding().is_binary();
        let mut offenses = Vec::new();
        for c in file.parse.comments() {
            let loc = c.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            let raw = &src.raw[b..e];
            if raw.is_ascii() {
                continue;
            }
            // (character index of the first non-ASCII run, its length)
            let run = if binary {
                // Every byte is a character; a CR of a CRLF is not one.
                let mut chars = raw
                    .iter()
                    .enumerate()
                    .filter(|&(i, &ch)| !(ch == b'\r' && raw.get(i + 1) == Some(&b'\n')))
                    .map(|(_, &ch)| ch);
                first_run(&mut chars, |ch| ch >= 0x80)
            } else {
                let text = src.text(b, e);
                if text.is_ascii() {
                    continue;
                }
                if text
                    .chars()
                    .filter(|ch| !ch.is_ascii())
                    .all(|ch| self.allowed(ch))
                {
                    continue;
                }
                first_run(&mut text.chars(), |ch| !ch.is_ascii())
            };
            let Some((start, len)) = run else { continue };
            let begin_pos = idx.char_offset(b) + start;
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: super::util::byte_at_char(src, begin_pos),
                end: super::util::byte_at_char(src, begin_pos + len),
                ..Default::default()
            });
        }
        offenses
    }
}

/// The character index and length of the first run of characters matching
/// `non_ascii` (`match(/[^[:ascii:]]+/)`).
fn first_run<T>(
    chars: &mut dyn Iterator<Item = T>,
    non_ascii: impl Fn(T) -> bool,
) -> Option<(usize, usize)> {
    let mut start = None;
    let mut len = 0;
    for (i, ch) in chars.enumerate() {
        if non_ascii(ch) {
            if start.is_none() {
                start = Some(i);
            }
            len += 1;
        } else if start.is_some() {
            break;
        }
    }
    start.map(|s| (s, len))
}
