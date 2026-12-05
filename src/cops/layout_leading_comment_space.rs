//! `Layout/LeadingCommentSpace` (rubocop 1.92.3).
//!
//! Upstream's `on_new_investigation` over `processed_source.comments`
//! ([`crate::directives::comments`], `=begin` blocks included: their text
//! starts with `=`, so the first regexp never matches them). A comment is
//! an offense when its text matches `\A(?!#\+\+|#--)(#+[^#\s=])` (`\s` is
//! ASCII) and none of the exemptions apply: a shebang or (in `config.ru`)
//! a `#\` rackup line on line 1, a shebang continuing an unreported shebang
//! on the previous line, and the `Allow*` options. The offense is the
//! comment's range and the correction `insert_after(#, ' ')`.

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::directives::comments;
use crate::offense::{Offense, Severity};
use std::borrow::Cow;
use std::collections::HashMap;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&LeadingCommentSpace),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (28), 10 repo dirs (648), each Allow* option alone, all together and non-boolean truthy values on 2 repos + edge files; edge cases (shebangs and shebang continuations incl. after a disabled offense, config.ru #\\, Gemfile vs Gemfile.rb/gems.rb/.gemspec, #: #[..] #| #$ #* #- #-- #++ #=, =begin, heredocs, __END__, CRLF, BOM, Latin-1, multibyte, tabs, \\v/\\f, it)",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/LeadingCommentSpace";
const MSG: &str = "Missing space after `#`.";

/// The native-cop hook.
pub struct LeadingCommentSpace;

/// The cop's options (`cop_config[...]`, Ruby truthiness).
pub struct Cfg {
    doxygen: bool,
    gemfile_ruby: bool,
    rbs_inline: bool,
    steep: bool,
    yard_separator: bool,
}

impl super::NativeCop for LeadingCommentSpace {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let opt = |key: &str| cop_config.get(key).is_some_and(|v| v.truthy());
        Ok(Box::new(Cfg {
            doxygen: opt("AllowDoxygenCommentStyle"),
            gemfile_ruby: opt("AllowGemfileRubyComment"),
            rbs_inline: opt("AllowRBSInlineAnnotation"),
            steep: opt("AllowSteepAnnotation"),
            yard_separator: opt("AllowYARDCommentBlockSeparator"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `/\A(?!#\+\+|#--)(#+[^#\s=])/`.
fn missing_space(text: &[u8]) -> bool {
    if text.starts_with(b"#++") || text.starts_with(b"#--") {
        return false;
    }
    let hashes = text.iter().take_while(|&&b| b == b'#').count();
    hashes > 0
        && text
            .get(hashes)
            .is_some_and(|&b| !matches!(b, b'=' | b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'))
}

/// `start_with?(/#:|#\[.+\]|#\|/)` (`.` is one character, never a newline).
fn rbs_inline_annotation(text: &[u8]) -> bool {
    if text.starts_with(b"#:") || text.starts_with(b"#|") {
        return true;
    }
    // `#[`, at least one character, then a `]` somewhere after it.
    // An inline comment has no newline, and `]` never ends a multibyte one.
    text.starts_with(b"#[") && text.len() > 3 && text[3..].contains(&b']')
}

/// The comment as the bytes upstream's regexp sees: Parser's buffer is
/// UTF-8, re-encoded from a magic comment's other encoding, so a multibyte
/// character there (Windows-31J `ゾ` is `83 5D`) never holds a `]` byte.
fn rbs_text<'t>(file: &FileContext<'_>, text: &'t [u8]) -> Cow<'t, [u8]> {
    let enc = file.source.encoding();
    if text.is_ascii() || enc.is_binary() || enc.name == "UTF-8" {
        return Cow::Borrowed(text);
    }
    Cow::Owned(file.source.decode_bytes(text).into_owned().into_bytes())
}

/// `match?(/\A#-\s*\z/)`.
fn yard_comment_block_separator(text: &[u8]) -> bool {
    text.strip_prefix(b"#-").is_some_and(|rest| {
        rest.iter()
            .all(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'))
    })
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw[..];
        let lines = file.source.line_index();
        let basename = file.path.file_name().map(|n| n.as_encoded_bytes());
        let config_ru = basename == Some(b"config.ru");
        let gemfile = basename == Some(b"Gemfile");
        let list = comments(file.parse);
        // `processed_source.comment_at_line`: the (last) comment starting on
        // each line, and whether it was reported (`current_offense_locations`).
        let mut at_line: HashMap<usize, (bool, bool)> = HashMap::new();
        let mut offenses = Vec::new();
        for c in &list {
            let text = c.text(src);
            let line0 = lines.line_of(c.begin);
            let shebang = text.starts_with(b"#!");
            let reported = missing_space(text)
                && !(line0 == 0 && (shebang || (config_ru && text.starts_with(b"#\\"))))
                && !(shebang
                    && (line0 == 0
                        || line0
                            .checked_sub(1)
                            .and_then(|l| at_line.get(&l))
                            .is_some_and(|&(prev_shebang, prev_reported)| {
                                prev_shebang && !prev_reported
                            })))
                && !(self.doxygen && text.starts_with(b"#*"))
                && !(self.gemfile_ruby && gemfile && text.starts_with(b"#ruby"))
                && !(self.rbs_inline && rbs_inline_annotation(&rbs_text(file, text)))
                && !(self.steep && (text.starts_with(b"#$") || text.starts_with(b"#:")))
                && !(self.yard_separator && yard_comment_block_separator(text));
            at_line.insert(line0, (shebang, reported));
            if !reported {
                continue;
            }
            let mut corrector = Corrector::new(src.len());
            if corrector.insert_after(c.begin, c.begin + 1, " ").is_err() {
                continue;
            }
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: c.begin,
                end: c.end,
                correctable: true,
                corrector: Some(corrector),
                ..Default::default()
            });
        }
        offenses
    }
}
