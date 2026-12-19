//! `Layout/TrailingWhitespace`: blanks at the end of a line.
//!
//! A port of upstream's line-based cop (rubocop 1.92.3):
//!
//! * The lines are `processed_source.lines`: `Buffer#source_lines` (CRLF
//!   read as LF, then `chomp!("\n")`, which also drops one CR before the LF
//!   or ending the file), cut at a `__END__` line at or after the last
//!   token's line. Only a source with a `__END__` line needs the tokens.
//! * A line is an offense when it ends with `[[:blank:]]`: a tab or a
//!   Unicode `Space_Separator` (space, NBSP, U+1680, U+2000..U+200A, U+202F,
//!   U+205F, U+3000) for UTF-8 text (sources in other encodings are
//!   transcoded to UTF-8 first), only space and tab for a binary
//!   (ASCII-8BIT) source. The offense is the trailing run of blanks.
//! * Heredoc bodies (`Heredoc` mixin, `str`/`dstr`/`xstr` nodes with
//!   `heredoc?`, body lines `heredoc_body.first_line...last_line`) are
//!   skipped with `AllowInHeredoc`; otherwise their correction keeps the
//!   heredoc's text where removing the blanks would change it: blanks that
//!   are the whole line and no wider than the body's indentation are
//!   removed, others are wrapped in `#{'...'}` (from the indentation on for
//!   a blank line), and a single-quoted heredoc gets no correction.
//!
//! In Prism the heredocs are the `StringNode`, `InterpolatedStringNode`,
//! `XStringNode` and `InterpolatedXStringNode`s whose opening starts with
//! `<<`. Their body starts at the line of the first part (Prism leaves out
//! the indentation before an interpolation starting a line, so the body
//! starts at that line's beginning) and ends where the closing delimiter's
//! line begins.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;

pub const COP_NAME: &str = "Layout/TrailingWhitespace";

const MSG: &str = "Trailing whitespace detected.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingWhitespace),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (27 offenses), rails/mastodon/discourse/sinatra/rubocop-rspec (137), AllowInHeredoc true/false on rails/discourse/sinatra, 53 edge files (CRLF, CR CR LF, BOM, U+3000/NBSP/U+2000..200A, binary/Latin-1/Shift_JIS, `__END__`, nested/multiple/quoted/xstr heredocs). `__END__\\r\\r\\n` matches upstream at TargetRubyVersion 2.7 (Parser: not a data marker) and 3.4 (Prism: a data marker) since PR #111",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingWhitespace;

struct Settings {
    /// `skip_heredoc?`: `cop_config.fetch('AllowInHeredoc', false)`.
    allow_in_heredoc: bool,
}

impl super::NativeCop for TrailingWhitespace {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Settings {
            allow_in_heredoc: cop_config.get("AllowInHeredoc").is_some_and(|v| v.truthy()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    /// `on_new_investigation`.
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let mut heredocs: Option<Vec<Heredoc>> = None;
        let mut offenses = vec![];
        for line0 in 0..lines_len(file) {
            // `line.match?(/[[:blank:]]\z/)`
            let Some((content, len)) = trailing_blanks(src, line0) else {
                continue;
            };
            // `process_line`
            let heredocs = heredocs.get_or_insert_with(|| extract_heredocs(file));
            let heredoc = find_heredoc(heredocs, line0);
            if self.allow_in_heredoc && heredoc.is_some() {
                continue;
            }
            // `offense_range`: columns `content...len` of the line.
            let begin = src.byte_at(line0, content);
            let end = src.byte_at(line0, len);
            let mut offense = Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin,
                end,
                ..Offense::default()
            };
            match heredoc {
                Some(h) => correct_in_heredoc(&mut offense, src, line0, content, len, h),
                None => remove(&mut offense),
            }
            offenses.push(offense);
        }
        offenses
    }
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one is
/// `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line.
fn lines_len(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let all = src.line_count();
    let data_marker = |ix: usize| src.line_bytes(ix).as_ref() == b"__END__";
    if !src.raw.windows(7).any(|w| w == b"__END__") || !(0..all).any(data_marker) {
        return all;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last_token_line..all)
        .find(|&ix| data_marker(ix))
        .unwrap_or(all)
}

/// `[[:blank:]]` for a character of a UTF-8 string.
fn blank(c: char) -> bool {
    matches!(
        c,
        '\t' | ' ' | '\u{a0}' | '\u{1680}' | '\u{2000}'
            ..='\u{200a}' | '\u{202f}' | '\u{205f}' | '\u{3000}'
    )
}

/// For a line ending with `[[:blank:]]`, the character length of the line
/// without its trailing blanks (`line.sub(/[[:blank:]]+\z/, '').length`)
/// and the line's length. A binary source's lines are bytes, where only
/// space and tab are blanks.
fn trailing_blanks(src: &SourceFile, line0: usize) -> Option<(usize, usize)> {
    if src.encoding().is_binary() {
        let line = src.line_bytes(line0);
        let k = line
            .iter()
            .rev()
            .take_while(|&&b| b == b' ' || b == b'\t')
            .count();
        return (k > 0).then(|| (line.len() - k, line.len()));
    }
    let line = src.line_text(line0);
    if !line.chars().next_back().is_some_and(blank) {
        return None;
    }
    let len = line.chars().count();
    let k = line.chars().rev().take_while(|&c| blank(c)).count();
    Some((len - k, len))
}

/// `corrector.remove(range)`.
fn remove(offense: &mut Offense) {
    offense.correctable = true;
    offense.edits = vec![Edit {
        begin: offense.begin,
        end: offense.end,
        replacement: vec![],
        replacement_json: None,
    }];
}

/// `process_line_in_heredoc`. `content` and `len` are the offense's
/// character columns on line `line0`.
fn correct_in_heredoc(
    offense: &mut Offense,
    src: &SourceFile,
    line0: usize,
    content: usize,
    len: usize,
    heredoc: &Heredoc,
) {
    let level = indent_level(&src.raw[heredoc.body_begin..heredoc.body_end]);
    // `whitespace_only?`: `range_with_surrounding_space` reaches a newline
    // on both sides. Only `[ \t]` and newlines are crossed, and the
    // character before the range is no blank, so the range must start the
    // line; a body line always has a newline after it.
    let whitespace_only = content == 0;
    // `whitespace_is_indentation?`: the range is all blanks.
    if whitespace_only && len - content <= level {
        remove(offense);
    } else if !heredoc.single_quoted {
        let begin = if whitespace_only {
            // `range_between(range.begin_pos + indent_level, range.end_pos)`
            src.byte_at(line0, level)
        } else {
            offense.begin
        };
        let mut corrector = Corrector::new(src.raw.len());
        corrector
            .wrap(begin, offense.end, "#{'", "'}")
            .expect("one wrap within the source");
        offense.correctable = true;
        offense.corrector = Some(corrector);
    }
    // Otherwise the corrector stays empty: no correction, `:unsupported`.
}

/// `Heredoc#indent_level(heredoc_body.source)`: the shortest leading `\s*`
/// of the body's lines, leaving out lines that are all whitespace (their
/// match reaches the newline). Counted in bytes, which are the characters
/// here (`\s` is ASCII); a CR before the LF is whitespace either way.
fn indent_level(body: &[u8]) -> usize {
    body.split_inclusive(|&b| b == b'\n')
        .filter_map(|line| {
            let n = line
                .iter()
                .take_while(|&&b| super::util::is_space(b))
                .count();
            (!line[..n].ends_with(b"\n")).then_some(n)
        })
        .min()
        .unwrap_or(0)
}

struct Heredoc {
    /// 0-based lines `heredoc_body.first_line - 1 ... last_line - 1`.
    first_line: usize,
    last_line: usize,
    /// `heredoc_body`: from the start of its first line to the start of
    /// the closing delimiter's line.
    body_begin: usize,
    body_end: usize,
    /// `static?`: `heredoc.source.end_with?("'")`, the opening `<<~'X'`.
    single_quoted: bool,
}

/// `find_heredoc`: the first heredoc, in `each_node` order, whose body holds
/// the line.
fn find_heredoc(heredocs: &[Heredoc], line0: usize) -> Option<&Heredoc> {
    heredocs
        .iter()
        .find(|h| h.first_line <= line0 && line0 < h.last_line)
}

/// `extract_heredocs(processed_source.ast)`, in `each_node` (pre-order)
/// order.
fn extract_heredocs(file: &super::FileContext<'_>) -> Vec<Heredoc> {
    let mut v = HeredocCollector {
        src: file.source,
        heredocs: vec![],
    };
    // The old walk's enter hooks: the string nodes it entered, in preorder.
    let nodes = file.nodes();
    for id in nodes.ids_of_any(&[
        Kind::StringNode,
        Kind::InterpolatedStringNode,
        Kind::XStringNode,
        Kind::InterpolatedXStringNode,
    ]) {
        if nodes.entered(id) {
            v.node(nodes.node(id));
        }
    }
    v.heredocs
}

struct HeredocCollector<'a> {
    src: &'a SourceFile,
    heredocs: Vec<Heredoc>,
}

impl HeredocCollector<'_> {
    /// `ast.each_node(:any_str)` with `node.heredoc?`.
    fn node(&mut self, node: &Node<'_>) {
        let (opening, first_part, closing) = if let Some(s) = node.as_string_node() {
            (
                s.opening_loc(),
                Some(s.content_loc().start()),
                s.closing_loc(),
            )
        } else if let Some(s) = node.as_interpolated_string_node() {
            let first = s.parts().iter().next().map(|p| p.location().start());
            (s.opening_loc(), first, s.closing_loc())
        } else if let Some(s) = node.as_x_string_node() {
            (
                Some(s.opening_loc()),
                Some(s.content_loc().start()),
                Some(s.closing_loc()),
            )
        } else if let Some(s) = node.as_interpolated_x_string_node() {
            let first = s.parts().iter().next().map(|p| p.location().start());
            (Some(s.opening_loc()), first, Some(s.closing_loc()))
        } else {
            return;
        };
        let (Some(opening), Some(closing)) = (opening, closing) else {
            return;
        };
        if !opening.as_slice().starts_with(b"<<") {
            return;
        }
        let idx = self.src.line_index();
        let body_end = idx.line_start(idx.line_of(closing.start() as usize));
        let first_line = first_part.map_or(body_end, |b| (b as usize).min(body_end));
        let first_line = idx.line_of(first_line);
        self.heredocs.push(Heredoc {
            first_line,
            last_line: idx.line_of(body_end),
            body_begin: idx.line_start(first_line),
            body_end,
            single_quoted: opening.as_slice().ends_with(b"'"),
        });
    }
}
