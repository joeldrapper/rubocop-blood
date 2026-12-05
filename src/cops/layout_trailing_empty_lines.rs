//! `Layout/TrailingEmptyLines`: trailing blank lines and the final newline.
//!
//! A port of upstream's cop (rubocop 1.92.3), which works on the buffer's
//! source (`Buffer#source`: CRLF read as LF, re-encoded to UTF-8), quirks
//! included:
//!
//! * `ends_in_end?` returns early when `__END__` occurs *anywhere* in the
//!   source (`/\s*__END__/` is unanchored): in a string, a comment or an
//!   identifier such as `__END__X`. Its second test (the text after the last
//!   token starting with `__END__`) can only hold when the first does, so
//!   tokens are never needed.
//! * A source ending in `"%\n\n"` is skipped (a `%` string delimited by
//!   newlines), whatever precedes the `%`.
//! * The trailing whitespace is `/\s*\Z/`: the maximal run of ASCII
//!   whitespace (`[ \t\n\v\f\r]`, a lone CR included) at the end; its LFs
//!   minus one are the blank lines.
//! * The offense starts one character into that run (at the end of the
//!   source when the run is empty), and the correction replaces the whole
//!   run with `"\n"` (`"\n\n"` for `final_blank_line`).

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use std::borrow::Cow;

pub const COP: super::Cop = super::Cop {
    native: Some(&TrailingEmptyLines),
    status: super::Status::Verified,
    notes: "Works on the buffer source (CRLF as LF). Quirk kept: any `__END__` anywhere in the source (string, comment) skips the file.",
};

pub const COP_NAME: &str = "Layout/TrailingEmptyLines";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    FinalNewline,
    FinalBlankLine,
}

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingEmptyLines;

struct Settings {
    style: Style,
}

impl super::NativeCop for TrailingEmptyLines {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(name) = cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) else {
            return Err("unsupported EnforcedStyle".into());
        };
        let style = match name {
            "final_newline" => Style::FinalNewline,
            "final_blank_line" => Style::FinalBlankLine,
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
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, self.style).into_iter().collect()
    }
}

/// Runs the cop over one file.
fn check(src: &SourceFile, style: Style) -> Option<Offense> {
    // `buffer.source`, with a map from its byte offsets back to `raw`.
    let (buf, map): (Cow<'_, [u8]>, Option<Vec<u32>>) = match src.buffer_source() {
        Some((b, m)) => (Cow::Owned(b), Some(m)),
        None => (Cow::Borrowed(&src.raw[..]), None),
    };
    let to_raw = |b: usize| map.as_ref().map_or(b, |m| m[b] as usize);

    if buf.is_empty() {
        return None;
    }
    // `ends_in_end?`: `buffer.source.match?(/\s*__END__/)`.
    if buf.windows(7).any(|w| w == b"__END__") {
        return None;
    }
    // `end_with_percent_blank_string?`
    if buf.ends_with(b"%\n\n") {
        return None;
    }

    // `buffer.source[/\s*\Z/]`: ASCII whitespace only, so byte lengths are
    // character lengths.
    let ws_len = buf
        .iter()
        .rev()
        .take_while(|&&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
        .count();
    let ws = &buf[buf.len() - ws_len..];
    let blank_lines = ws.iter().filter(|&&b| b == b'\n').count() as i64 - 1;
    let wanted_blank_lines = match style {
        Style::FinalNewline => 0,
        Style::FinalBlankLine => 1,
    };
    if blank_lines == wanted_blank_lines {
        return None;
    }

    let correct_begin = buf.len() - ws_len;
    let report_begin = if ws_len == 0 {
        correct_begin
    } else {
        correct_begin + 1
    };
    let end = src.raw.len();
    let replacement = match style {
        Style::FinalNewline => b"\n".to_vec(),
        Style::FinalBlankLine => b"\n\n".to_vec(),
    };
    Some(Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message: message(wanted_blank_lines, blank_lines),
        begin: to_raw(report_begin),
        end,
        correctable: true,
        edits: vec![Edit {
            begin: to_raw(correct_begin),
            end,
            replacement,
            replacement_json: None,
        }],
        ..Default::default()
    })
}

fn message(wanted_blank_lines: i64, blank_lines: i64) -> String {
    match blank_lines {
        -1 => "Final newline missing.".to_string(),
        0 => "Trailing blank line missing.".to_string(),
        _ => {
            let instead_of = if wanted_blank_lines == 0 {
                String::new()
            } else {
                format!("instead of {wanted_blank_lines} ")
            };
            format!("{blank_lines} trailing blank lines {instead_of}detected.")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// (message, begin, end, edit begin, replacement) of the offense.
    fn run(src: &[u8], style: Style) -> Option<(String, usize, usize, usize, Vec<u8>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.to_vec());
        check(&file, style).map(|o| {
            assert_eq!(o.edits.len(), 1);
            assert_eq!(o.edits[0].end, o.end);
            (
                o.message,
                o.begin,
                o.end,
                o.edits[0].begin,
                o.edits[0].replacement.clone(),
            )
        })
    }

    fn msg(src: &[u8], style: Style) -> Option<String> {
        run(src, style).map(|o| o.0)
    }

    #[test]
    fn final_newline() {
        let s = Style::FinalNewline;
        assert_eq!(msg(b"x = 0\n", s), None);
        assert_eq!(msg(b"", s), None);
        assert_eq!(
            run(b"x = 0", s),
            Some(("Final newline missing.".into(), 5, 5, 5, b"\n".to_vec()))
        );
        assert_eq!(
            run(b"x = 0\n\n\n\n", s),
            Some((
                "3 trailing blank lines detected.".into(),
                6,
                9,
                5,
                b"\n".to_vec()
            ))
        );
        assert_eq!(
            msg(b"x = 0\n\n  \n\n\n", s).as_deref(),
            Some("4 trailing blank lines detected.")
        );
    }

    #[test]
    fn final_blank_line() {
        let s = Style::FinalBlankLine;
        assert_eq!(msg(b"x = 0\n\n", s), None);
        assert_eq!(
            run(b"x = 0\n", s),
            Some((
                "Trailing blank line missing.".into(),
                6,
                6,
                5,
                b"\n\n".to_vec()
            ))
        );
        assert_eq!(
            msg(b"x = 0\n\n\n\n", s).as_deref(),
            Some("3 trailing blank lines instead of 1 detected.")
        );
        assert_eq!(msg(b"x = 0", s).as_deref(), Some("Final newline missing."));
    }

    #[test]
    fn skips() {
        let s = Style::FinalNewline;
        assert_eq!(msg(b"x = 0\n\n__END__\n\n", s), None);
        assert_eq!(msg(b"x = '__END__'\n\n\n", s), None);
        assert_eq!(msg(b"x = %\n\n", s), None);
    }

    #[test]
    fn crlf_maps_to_raw() {
        let s = Style::FinalNewline;
        // Buffer "x\n\n\n": ws at 1..4, report 2..4.
        assert_eq!(
            run(b"x\r\n\r\n\r\n", s),
            Some((
                "2 trailing blank lines detected.".into(),
                3,
                7,
                1,
                b"\n".to_vec()
            ))
        );
        assert_eq!(msg(b"x\r\n", s), None);
        // A lone CR is whitespace but no newline.
        assert_eq!(msg(b"x\r", s).as_deref(), Some("Final newline missing."));
    }
}
