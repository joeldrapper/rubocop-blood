//! `Layout/LeadingCommentSpace`, on the file's comment list.
//!
//! Upstream (rubocop 1.92.3) never looks at tokens or nodes: it walks
//! `processed_source.comments` and checks each comment's `text` (the
//! buffer's text: re-encoded to UTF-8, so a multibyte character is one
//! character) against `/\A(?!#\+\+|#--)(#+[^#\s=])/`, i.e. one or more `#`
//! followed by a character that is neither Ruby's ASCII `\s` nor `=`, unless
//! the text starts with `#++` or `#--`. `=begin` comments never match.
//!
//! Exemptions, in upstream's order:
//!
//! * line 1: a `#!` shebang, or `#\` rackup options in a file named
//!   `config.ru`;
//! * a `#!` comment on line 1, or whose previous line's comment
//!   (`comment_at_line`) is a `#!` comment this cop did not report
//!   (`current_offense_locations`), so shebang chains are exempt;
//! * `AllowDoxygenCommentStyle`: `#*`;
//! * `AllowGemfileRubyComment`: `#ruby` in a file named `Gemfile`;
//! * `AllowRBSInlineAnnotation`: `/\A(?:#:|#\[.+\]|#\|)/`;
//! * `AllowSteepAnnotation`: `#$` or `#:`;
//! * `AllowYARDCommentBlockSeparator`: `/\A#-\s*\z/`.
//!
//! The correction is `corrector.insert_after` of a space after the `#` (a
//! wrap of the one-character range), built as a [`Corrector`].

use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::directives::comments;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::ParseResult;
use std::path::Path;

pub const COP_NAME: &str = "Layout/LeadingCommentSpace";
const MSG: &str = "Missing space after `#`.";

/// The native-cop hook ([`super::NativeCop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&LeadingCommentSpace),
    notes: "",
};

pub struct LeadingCommentSpace;

/// The cop with its configuration read (each `Allow*` as Ruby truthiness).
#[derive(Debug, Clone, Default)]
pub struct Settings {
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
        let flag = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        Ok(Box::new(Settings {
            doxygen: flag("AllowDoxygenCommentStyle"),
            gemfile_ruby: flag("AllowGemfileRubyComment"),
            rbs_inline: flag("AllowRBSInlineAnnotation"),
            steep: flag("AllowSteepAnnotation"),
            yard_separator: flag("AllowYARDCommentBlockSeparator"),
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, file.path, self)
    }
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `/\A(?!#\+\+|#--)(#+[^#\s=])/.match?(text)`.
fn missing_space(t: &str) -> bool {
    if !t.starts_with('#') || t.starts_with("#++") || t.starts_with("#--") {
        return false;
    }
    let rest = t.trim_start_matches('#');
    rest.bytes().next().is_some_and(|b| !is_space(b) && b != b'=')
}

fn shebang(t: &str) -> bool {
    t.starts_with("#!")
}

/// `File.basename(processed_source.file_path).eql?(name)`.
fn basename_is(path: &Path, name: &str) -> bool {
    path.file_name().is_some_and(|n| n == name)
}

/// `start_with?(/#:|#\[.+\]|#\|/)`: `.+` is at least one character before
/// a later `]` (the text has no newline).
fn rbs_inline_annotation(t: &str) -> bool {
    t.starts_with("#:")
        || t.starts_with("#|")
        || (t.starts_with("#[") && t.as_bytes()[2..].iter().skip(1).any(|&b| b == b']'))
}

/// `/\A#-\s*\z/`.
fn yard_separator(t: &str) -> bool {
    t.strip_prefix("#-")
        .is_some_and(|r| r.bytes().all(is_space))
}

pub fn check(source: &SourceFile, parse: &ParseResult<'_>, path: &Path, s: &Settings) -> Vec<Offense> {
    let list = comments(parse);
    if list.is_empty() {
        return vec![];
    }
    let idx = source.line_index();
    let rackup = basename_is(path, "config.ru");
    let gemfile = basename_is(path, "Gemfile");
    // Per comment: its 1-based line, whether its text is a shebang, and
    // whether this cop reported it.
    let mut seen: Vec<(usize, bool, bool)> = Vec::with_capacity(list.len());
    let mut offenses = vec![];
    for c in &list {
        let text = source.text(c.begin, c.end);
        let t: &str = &text;
        let line = idx.line_col(c.begin).0;
        let is_shebang = shebang(t);
        let report = missing_space(t)
            && !(line == 1 && (is_shebang || (rackup && t.starts_with("#\\"))))
            && !shebang_continuation(is_shebang, line, &seen)
            && !(s.doxygen && t.starts_with("#*"))
            && !(s.gemfile_ruby && gemfile && t.starts_with("#ruby"))
            && !(s.rbs_inline && rbs_inline_annotation(t))
            && !(s.steep && (t.starts_with("#$") || t.starts_with("#:")))
            && !(s.yard_separator && yard_separator(t));
        seen.push((line, is_shebang, report));
        if !report {
            continue;
        }
        let mut corrector = Corrector::new(source.raw.len());
        let mut o = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: c.begin,
            end: c.end,
            correctable: true,
            ..Default::default()
        };
        if corrector.insert_after(c.begin, c.begin + 1, " ").is_ok() {
            o.corrector = Some(corrector);
        }
        offenses.push(o);
    }
    offenses
}

/// `shebang_continuation?`: a shebang on line 1, or one whose previous
/// line's comment (`comment_at_line`, the last comment starting on that
/// line) is a shebang the cop did not report.
fn shebang_continuation(is_shebang: bool, line: usize, seen: &[(usize, bool, bool)]) -> bool {
    if !is_shebang {
        return false;
    }
    if line == 1 {
        return true;
    }
    seen.iter()
        .rev()
        .find(|&&(l, _, _)| l == line - 1)
        .is_some_and(|&(_, prev_shebang, prev_reported)| prev_shebang && !prev_reported)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run_at(path: &str, src: &str, s: &Settings) -> Vec<(usize, usize, String)> {
        let file = SourceFile::from_bytes(PathBuf::from(path), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        check(&file, &parse, Path::new(path), s)
            .into_iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (o.begin, o.end, String::from_utf8(fixed).unwrap())
            })
            .collect()
    }

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        run_at("t.rb", src, &Settings::default())
    }

    #[test]
    fn basic() {
        assert_eq!(run("#x\n"), vec![(0, 2, "# x\n".to_string())]);
        assert_eq!(run("##x\n"), vec![(0, 3, "# #x\n".to_string())]);
        assert!(run("# x\n#\n##\n#=x\n#++\n#--\n=begin\nx\n=end\n").is_empty());
        assert_eq!(run("#+x\n#-x\n").len(), 2);
        assert_eq!(run("#\u{e9}\n").len(), 1);
    }

    #[test]
    fn shebangs() {
        assert!(run("#!/usr/bin/env ruby\n#!x\n#!y\n").is_empty());
        assert_eq!(run("x\n#!a\n#!b\n").len(), 2);
        assert_eq!(run("#!a\nx\n#!b\n").len(), 1);
        assert_eq!(run("x = 1 #!a\n").len(), 1);
    }

    #[test]
    fn files() {
        let d = Settings::default();
        assert!(run_at("/a/config.ru", "#\\ -p 80\n", &d).is_empty());
        assert_eq!(run_at("/a/x.ru", "#\\ -p 80\n", &d).len(), 1);
        assert_eq!(run_at("/a/config.ru", "\n#\\ -p 80\n", &d).len(), 1);
        let g = Settings {
            gemfile_ruby: true,
            ..Default::default()
        };
        assert!(run_at("/a/Gemfile", "#ruby=2.7\n", &g).is_empty());
        assert_eq!(run_at("/a/Gemfile", "#ruby=2.7\n", &d).len(), 1);
        assert_eq!(run_at("/a/x.rb", "#ruby=2.7\n", &g).len(), 1);
    }

    #[test]
    fn options() {
        let all = Settings {
            doxygen: true,
            gemfile_ruby: false,
            rbs_inline: true,
            steep: true,
            yard_separator: true,
        };
        let src = "#**\n#: x\n#|x\n#[a]\n#$ x\n#-\n#-  \n";
        assert!(run_at("t.rb", src, &all).is_empty());
        assert_eq!(run(src).len(), 7);
        assert_eq!(run_at("t.rb", "#[]\n#[\n#-x\n", &all).len(), 3);
    }
}
