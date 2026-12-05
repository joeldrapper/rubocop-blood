//! `Layout/EndOfLine`: line endings that do not match `EnforcedStyle`.
//!
//! A port of upstream's cop (rubocop 1.92.3), quirks included:
//!
//! * Lines are `processed_source.raw_source.each_line`: the file's bytes as
//!   read, split after each LF only. A lone CR does not end a line; a line
//!   ends with `"\r"` only when it is the last one and has no LF.
//! * Only lines up to the last token's line (`tokens.last.line`: the last
//!   token in stream order, not by position) are checked, or every
//!   `Buffer#source_lines` line when there are no tokens. So the lines after
//!   `__END__`, trailing blank lines and heredoc bodies lexed before their
//!   opening line's `tNL` are skipped, while a file with no tokens at all
//!   (only blank lines, or `__END__` first) is checked through its end.
//! * `native` is `lf` (upstream on Linux: `Platform.windows?` is false).
//! * `crlf` does not report a missing CR on the last checked line when that
//!   line has no LF either.
//! * Only the first offending line is reported. Its range is
//!   `source_range(buffer, line, 0, line.length)`: it starts at the line in
//!   the CRLF-normalised buffer but is as long as the raw line in characters.
//!   `Buffer#source=` forces `raw_source` (the same string object) to the
//!   magic comment's encoding, so its characters are the buffer's, except
//!   that the CR of a CRLF counts: the range of a CRLF line runs one
//!   character into the next line, or one past the end of the buffer.
//! * No correction (upstream's cop is not an `AutoCorrector`).

use crate::offense::{Offense, Severity};
use crate::source::SourceFile;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EndOfLine),
    status: super::Status::Verified,
    notes: "`native` is `lf`, as upstream on Linux.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/EndOfLine";
const MSG_DETECTED: &str = "Carriage return character detected.";
const MSG_MISSING: &str = "Carriage return character missing.";

pub struct EndOfLine;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Lf,
    Crlf,
}

struct Settings {
    /// The effective style (`native` resolved).
    style: Style,
}

impl super::NativeCop for EndOfLine {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some(s) => s,
            None => return Err("unsupported EnforcedStyle".into()),
        };
        let style = match name {
            "native" | "lf" => Style::Lf,
            "crlf" => Style::Crlf,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        Ok(Box::new(Settings { style }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        // No line can offend (and the tokens need not be lexed).
        if src.raw.is_empty() || (self.style == Style::Lf && !src.raw.contains(&b'\r')) {
            return vec![];
        }
        let tokens = file.tokens();
        let last_line = match tokens.as_slice().last() {
            Some(t) => tokens.line(t),
            None => src.line_count(),
        };
        check(src, self.style, last_line).into_iter().collect()
    }
}

/// `on_new_investigation` with the last checked line (1-based) known.
fn check(src: &SourceFile, style: Style, last_line: usize) -> Option<Offense> {
    let raw = &src.raw[..];
    let mut start = 0;
    let mut index = 0;
    while start < raw.len() && index < last_line {
        let end = raw[start..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(raw.len(), |p| start + p + 1);
        let line = &raw[start..end];
        if let Some(msg) = offense_message(style, line)
            && !(style == Style::Crlf && index == last_line - 1 && !line.ends_with(b"\n"))
        {
            // `line.length` counts the CR of a CRLF, which the buffer's
            // characters do not: the range runs one character further.
            let end = if line.ends_with(b"\r\n") {
                byte_at_char(src, src.line_index().char_offset(end) + 1)
            } else {
                end
            };
            return Some(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: msg.to_string(),
                begin: start,
                end,
                ..Default::default()
            });
        }
        start = end;
        index += 1;
    }
    None
}

fn offense_message(style: Style, line: &[u8]) -> Option<&'static str> {
    match style {
        Style::Lf => (line.ends_with(b"\r") || line.ends_with(b"\r\n")).then_some(MSG_DETECTED),
        Style::Crlf => (!line.ends_with(b"\r\n")).then_some(MSG_MISSING),
    }
}

/// The byte offset of the buffer character offset `chars`, on a character
/// boundary and before the CR of a CRLF, or past the end of the file as
/// `LineIndex::char_offset` counts overflow.
fn byte_at_char(src: &SourceFile, chars: usize) -> usize {
    let idx = src.line_index();
    let raw = &src.raw[..];
    let total = idx.char_offset(raw.len());
    if chars >= total {
        return raw.len() + (chars - total);
    }
    // First byte whose character offset exceeds `chars`; the one before it
    // is the last byte at `chars`, which starts a character.
    let (mut lo, mut hi) = (0, raw.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if idx.char_offset(mid) <= chars {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let b = lo - 1;
    if raw[b] == b'\n' && b > 0 && raw[b - 1] == b'\r' {
        b - 1
    } else {
        b
    }
}

#[cfg(test)]
mod tests;
