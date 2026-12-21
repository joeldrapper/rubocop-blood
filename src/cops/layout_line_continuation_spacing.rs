//! `Layout/LineContinuationSpacing`: the spacing before a line-ending
//! backslash (rubocop 1.92.3).
//!
//! A port of upstream's line scan, quirks included:
//!
//! * Lines come from `processed_source.raw_source.lines`, up to the last
//!   token's line (all lines when there are no tokens). The raw source
//!   keeps CRLF, and upstream's `\\$` needs the backslash right before the
//!   LF, so a CRLF line never matches.
//! * The offense column is `line.length - match.length - 1`, which assumes a
//!   line break after the match: on a last line without one the range is
//!   one character to the left (in practice only reachable in a comment,
//!   which is ignored anyway).
//! * Ignored ranges are the Parser AST's: percent arrays, strings and
//!   `dstr`s with a `begin` (whole expression), heredoc bodies
//!   (`heredoc_body`, from the first to the last child), the `str` children
//!   of `regexp` and `xstr` nodes, comments and `$\` globals. Symbols are
//!   not ignored. Under `parser_prism` those locations come from
//!   `Prism::Translation::Parser`, whose child splitting
//!   (`string_nodes_from_line_continuations`, `visit_heredoc`) is ported in
//!   [`line_continuation_children`] and [`heredoc_children`]: a squiggly
//!   heredoc part that dedents to nothing (a line holding only a line
//!   continuation) gives no child, so it can fall outside the body. Under
//!   `parser_whitequark` a heredoc body runs from its first line to the
//!   terminator and the `str` children cover the literal's string parts,
//!   except that a part made only of line continuations gives no `str`,
//!   and the next `str` starts at it (the lexer keeps the start of an
//!   empty buffer). A `<<~` xstr's `str`s follow the Parser gem's lexer
//!   and `Lexer::Dedenter`, which drops the ones that dedent to nothing.

use super::FileContext;
use super::nodes::Kind;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&LineContinuationSpacing),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default, rubocop spec suite (+ mini corpus for -a/-A), EnforcedStyle space/no_space on default repos at TargetRubyVersion 2.7 (Parser) and 3.4 (Prism), 16 corpus variants (848 files with line continuations rewritten to two spaces/no space/tab/CRLF, both styles, both target Rubies; 31760 offenses), edge cases (backslashes in str/dstr/dsym/regexp/xstr/%w/%i/%q/%s, heredocs incl. squiggly lines that dedent to nothing, comments, =begin, `$\\`, __END__, no-token files, no final newline, tabs/VT/FF, CRLF, UTF-8, ISO-8859-1, Shift_JIS 0x5C trail bytes); ignored ranges follow the Parser AST, with `Prism::Translation::Parser` string and heredoc child splitting ported for `parser_prism`",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/LineContinuationSpacing";
const MSG_NO_SPACE: &str = "Use zero spaces in front of backslash.";
const MSG_SPACE: &str = "Use one space in front of backslash.";

/// The native-cop hook.
pub struct LineContinuationSpacing;

/// The configured cop: `EnforcedStyle: no_space` when `no_space`.
pub struct Cfg {
    no_space: bool,
}

impl super::NativeCop for LineContinuationSpacing {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        match cop_config.str("EnforcedStyle") {
            Some("space") => Ok(Box::new(Cfg { no_space: false })),
            Some("no_space") => Ok(Box::new(Cfg { no_space: true })),
            other => Err(format!("unsupported EnforcedStyle {other:?}")),
        }
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self.no_space)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, no_space: bool) -> Vec<Offense> {
    let raw = &file.source.raw[..];
    if !raw.contains(&b'\\') {
        return vec![];
    }
    let idx = file.source.line_index();
    let tokens = file.tokens();
    let last_line = match tokens.as_slice().last() {
        Some(t) => tokens.line(t),
        None => file.source.line_count(),
    };
    let mut ignored: Option<Vec<(usize, usize)>> = None;
    let mut offenses = vec![];
    let nlines = idx.line_count();
    for line0 in 0..last_line.min(nlines) {
        let start = idx.line_start(line0);
        let next = if line0 + 1 < nlines {
            idx.line_start(line0 + 1)
        } else {
            raw.len()
        };
        let Some((begin, end)) = offensive_spacing(file, start, next, no_space) else {
            continue;
        };
        let ignored = ignored.get_or_insert_with(|| ignored_ranges(file));
        if ignored.iter().any(|&(b, e)| b <= begin && end <= e) {
            continue;
        }
        let replacement: &[u8] = if no_space { b"\\" } else { b" \\" };
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: (if no_space { MSG_NO_SPACE } else { MSG_SPACE }).to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
    offenses
}

/// Ruby's `\s`: ASCII whitespace.
fn ruby_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

/// Whether the byte at `i` starts a character as upstream counts them (not
/// a trail byte of a multi-byte character, not the CR of a CRLF).
fn char_start(file: &FileContext<'_>, i: usize) -> bool {
    let idx = file.source.line_index();
    idx.char_offset(i) != idx.char_offset(i + 1)
}

/// The byte range upstream reports for the raw line `start..next`
/// (`next` is past its LF, if any): `find_offensive_spacing`, placed with
/// `source_range(buffer, line, line.length - match.length - 1, match.length)`.
fn offensive_spacing(
    file: &FileContext<'_>,
    start: usize,
    next: usize,
    no_space: bool,
) -> Option<(usize, usize)> {
    let raw = &file.source.raw[..];
    let has_nl = next > start && raw[next - 1] == b'\n';
    let content_end = if has_nl { next - 1 } else { next };
    if content_end == start || raw[content_end - 1] != b'\\' {
        return None;
    }
    let bs = content_end - 1;
    if !char_start(file, bs) {
        return None;
    }
    let ws = raw[start..bs]
        .iter()
        .rev()
        .take_while(|&&b| ruby_space(b))
        .count();
    let matched = if no_space {
        ws >= 1
    } else {
        // `((?<!\s)|\s{2,})\\$`
        ws == 0 || ws >= 2
    };
    if !matched {
        return None;
    }
    let (mut begin, mut end) = (bs - ws, content_end);
    if !has_nl {
        // No line break to subtract: one character to the left.
        end = bs;
        begin = prev_char_start(file, begin);
    }
    Some((begin, end))
}

/// The start of the character before byte `i` (a CRLF is one character).
fn prev_char_start(file: &FileContext<'_>, i: usize) -> usize {
    let mut j = i.saturating_sub(1);
    while j > 0 && !char_start(file, j) {
        j -= 1;
    }
    j
}

/// `ignored_ranges`: literal ranges, comments and `$\` globals.
fn ignored_ranges(file: &FileContext<'_>) -> Vec<(usize, usize)> {
    let mut c = Collector {
        src: &file.source.raw,
        whitequark: file.config.parser_engine() == "parser_whitequark",
        ranges: vec![],
    };
    let nodes = file.nodes();
    for id in nodes.ids_of_any(&[
        Kind::StringNode,
        Kind::InterpolatedStringNode,
        Kind::XStringNode,
        Kind::InterpolatedXStringNode,
        Kind::RegularExpressionNode,
        Kind::MatchLastLineNode,
        Kind::InterpolatedRegularExpressionNode,
        Kind::InterpolatedMatchLastLineNode,
        Kind::ArrayNode,
        Kind::GlobalVariableReadNode,
    ]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_string_node() {
            c.visit_string_node(&n);
        } else if let Some(n) = node.as_interpolated_string_node() {
            c.visit_interpolated_string_node(&n);
        } else if let Some(n) = node.as_x_string_node() {
            c.visit_x_string_node(&n);
        } else if let Some(n) = node.as_interpolated_x_string_node() {
            c.visit_interpolated_x_string_node(&n);
        } else if let Some(n) = node.as_regular_expression_node() {
            c.visit_regular_expression_node(&n);
        } else if let Some(n) = node.as_match_last_line_node() {
            c.visit_match_last_line_node(&n);
        } else if let Some(n) = node.as_interpolated_regular_expression_node() {
            c.visit_interpolated_regular_expression_node(&n);
        } else if let Some(n) = node.as_interpolated_match_last_line_node() {
            c.visit_interpolated_match_last_line_node(&n);
        } else if let Some(n) = node.as_array_node() {
            c.visit_array_node(&n);
        } else if let Some(n) = node.as_global_variable_read_node() {
            c.visit_global_variable_read_node(&n);
        }
    }
    for comment in file.parse.comments() {
        c.ranges.push(span(&comment.location()));
    }
    c.ranges
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// A child node of a Parser string node: a `str` (with its value) or
/// anything else (an interpolation, a variable).
#[derive(Debug, Clone, PartialEq, Eq)]
struct Child {
    value: Option<Vec<u8>>,
    begin: usize,
    end: usize,
}

impl Child {
    fn str(value: Vec<u8>, begin: usize, end: usize) -> Child {
        Child {
            value: Some(value),
            begin,
            end,
        }
    }
}

/// A part of a Prism string-like node.
enum Part<'a> {
    Str {
        unescaped: Vec<u8>,
        content: &'a [u8],
        start: usize,
        end: usize,
    },
    /// Not a `StringNode`: `location` is the part's, `range` the range of
    /// the node Parser builds for it.
    Other {
        location: (usize, usize),
        range: (usize, usize),
    },
}

fn part<'a>(src: &'a [u8], node: &Node<'a>) -> Part<'a> {
    if let Some(s) = node.as_string_node() {
        let c = s.content_loc();
        return Part::Str {
            unescaped: s.unescaped().to_vec(),
            content: &src[c.start() as usize..c.end() as usize],
            start: c.start() as usize,
            end: c.end() as usize,
        };
    }
    let location = span(&node.location());
    let range = match node.as_embedded_variable_node() {
        Some(v) => span(&v.variable().location()),
        None => location,
    };
    Part::Other { location, range }
}

/// Ruby's `String#lines`.
fn lines(s: &[u8]) -> Vec<&[u8]> {
    s.split_inclusive(|&b| b == b'\n').collect()
}

/// `line[/(\\*)\r?\n$/, 1]&.length&.odd?`: a line continuation.
fn continued(line: &[u8]) -> bool {
    let Some(mut e) = line.len().checked_sub(1) else {
        return false;
    };
    if line[e] != b'\n' {
        return false;
    }
    if e > 0 && line[e - 1] == b'\r' {
        e -= 1;
    }
    line[..e].iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
}

/// `escaped_line[/(\\)*\n$/, 1]&.length&.odd?`: any backslash before the
/// line break (the group holds one repetition). Upstream lexes LF endings.
fn backslash_before_newline(line: &[u8]) -> bool {
    let Some(mut e) = line.len().checked_sub(1) else {
        return false;
    };
    if line[e] != b'\n' {
        return false;
    }
    if e > 0 && line[e - 1] == b'\r' {
        e -= 1;
    }
    e > 0 && line[e - 1] == b'\\'
}

/// `line.scan(/(\\*)n/).count { |(backslashes)| backslashes&.length&.odd? }`,
/// less one when `line.match?(/(?:\A|[^\\])(?:\\\\)*\\n\z/)` and positive.
fn escaped_newlines(line: &[u8]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < line.len() {
        if line[i] == b'\\' {
            let run = line[i..].iter().take_while(|&&b| b == b'\\').count();
            if line.get(i + run) == Some(&b'n') {
                if run % 2 == 1 {
                    count += 1;
                }
                i += run + 1;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    if count > 0 && line.last() == Some(&b'n') {
        let run = line[..line.len() - 1]
            .iter()
            .rev()
            .take_while(|&&b| b == b'\\')
            .count();
        if run % 2 == 1 {
            count -= 1;
        }
    }
    count
}

/// `Prism::Translation::Parser::Compiler#string_nodes_from_line_continuations`:
/// the `str` children Parser gets for one Prism string part.
fn line_continuation_children(
    unescaped: &[u8],
    escaped: &[u8],
    mut start: usize,
    opening: Option<&[u8]>,
) -> Vec<Child> {
    let unescaped = lines(unescaped);
    let escaped = lines(escaped);
    let opening = opening.unwrap_or(b"");
    let starts = |p: &[u8]| opening.starts_with(p);
    let percent_array = starts(b"%w") || starts(b"%W") || starts(b"%i") || starts(b"%I");
    let regex = opening == b"/" || starts(b"%r");
    let mut out = vec![];

    if opening.ends_with(b"'") || starts(b"%q") || starts(b"%s") || starts(b"%w") || starts(b"%i") {
        let mut current_length = 0;
        let mut current_line = vec![];
        for (index, escaped_line) in escaped.iter().enumerate() {
            current_length += escaped_line.len();
            current_line.extend_from_slice(unescaped.get(index).copied().unwrap_or(b""));
            if percent_array && backslash_before_newline(escaped_line) && index != escaped.len() - 1
            {
                continue;
            }
            out.push(Child::str(
                std::mem::take(&mut current_line),
                start,
                start + current_length,
            ));
            start += escaped_line.len();
            current_length = 0;
        }
        return out;
    }

    let mut escaped_lengths = vec![];
    let mut normalized_lengths: Vec<usize> = vec![];
    let mut do_next_tokens: Vec<bool> = vec![];
    let mut i = 0;
    while i < escaped.len() {
        // `chunk_while { |before, _| continued(before) }`
        let mut j = i + 1;
        while j < escaped.len() && continued(escaped[j - 1]) {
            j += 1;
        }
        let chunk = &escaped[i..j];
        let size: usize = chunk.iter().map(|l| l.len()).sum();
        escaped_lengths.push(size);
        let count: usize = if regex {
            0
        } else {
            chunk.iter().map(|l| escaped_newlines(l)).sum()
        };
        let extra = if percent_array { chunk.len() } else { 1 };
        normalized_lengths.extend(std::iter::repeat_n(0, count + extra));
        *normalized_lengths.last_mut().expect("extra >= 1") = size;
        do_next_tokens.extend(std::iter::repeat_n(false, count + extra));
        *do_next_tokens.last_mut().expect("extra >= 1") = true;
        i = j;
    }

    let mut current_line = vec![];
    let mut current_normalized_length = 0;
    let mut emitted = 0;
    for (index, unescaped_line) in unescaped.iter().enumerate() {
        current_line.extend_from_slice(unescaped_line);
        current_normalized_length += normalized_lengths.get(index).copied().unwrap_or(0);
        if do_next_tokens.get(index).copied().unwrap_or(false) {
            out.push(Child::str(
                std::mem::take(&mut current_line),
                start,
                start + current_normalized_length,
            ));
            start += escaped_lengths.get(emitted).copied().unwrap_or(0);
            current_normalized_length = 0;
            emitted += 1;
        }
    }
    out
}

/// `visit(part)` for a part that is not split by line continuations.
fn visit_part(part: &Part<'_>) -> Child {
    match *part {
        Part::Str {
            ref unescaped,
            start,
            end,
            ..
        } => Child::str(unescaped.clone(), start, end),
        Part::Other { range, .. } => Child {
            value: None,
            begin: range.0,
            end: range.1,
        },
    }
}

/// `string_nodes_from_interpolation`: the children of a non-heredoc
/// interpolated literal.
fn interpolation_children(parts: &[Part<'_>], opening: &[u8]) -> Vec<Child> {
    let mut out = vec![];
    for p in parts {
        match *p {
            Part::Str {
                ref unescaped,
                content,
                start,
                ..
            } if content.contains(&b'\n') => {
                out.extend(line_continuation_children(
                    unescaped,
                    content,
                    start,
                    Some(opening),
                ));
            }
            _ => out.push(visit_part(p)),
        }
    }
    out
}

/// `visit_heredoc`: the children Parser's heredoc node is composed from,
/// and whether the first one is the indentation `<<~` inserts (dropped from
/// the node afterwards, but part of its `heredoc_body`).
fn heredoc_children(src: &[u8], opening: &[u8], parts: &[Part<'_>]) -> (Vec<Child>, bool) {
    let mut children: Vec<Child> = vec![];
    let mut indented = false;
    if opening.starts_with(b"<<~")
        && let Some(Part::Other { location, .. }) = parts.first()
    {
        let line_start = src[..location.0]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |p| p + 1);
        // `Location#copy(start_offset:)` keeps the length.
        let begin = line_start;
        let end = line_start + (location.1 - location.0);
        children.push(Child::str(src[begin..end].to_vec(), begin, end));
        indented = true;
    }
    for p in parts {
        let pushing = match *p {
            Part::Str {
                ref unescaped,
                content,
                start,
                ..
            } if content.contains(&b'\n') => {
                line_continuation_children(unescaped, content, start, Some(opening))
            }
            _ => vec![visit_part(p)],
        };
        for child in pushing {
            match (&child.value, children.last_mut()) {
                (Some(v), _) if v.is_empty() => {}
                (Some(v), Some(last))
                    if last.value.as_ref().is_some_and(|lv| !lv.ends_with(b"\n")) =>
                {
                    last.value.as_mut().expect("str").extend_from_slice(v);
                    last.begin = last.begin.min(child.begin);
                    last.end = last.end.max(child.end);
                }
                _ => children.push(child),
            }
        }
    }
    (children, indented)
}

/// A `<<~` heredoc `str` value as the Parser gem's lexer builds it:
/// escapes decoded, but a line continuation kept as `\\\n`. The Parser
/// gem's buffer turns CRLF into LF before lexing.
fn parser_heredoc_value(raw: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(raw.len());
    let mut j = 0;
    while j < raw.len() {
        if raw[j..].starts_with(b"\r\n") {
            v.push(b'\n');
            j += 2;
        } else if raw[j] == b'\\' && raw.get(j + 1) == Some(&b'\n') {
            v.extend_from_slice(b"\\\n");
            j += 2;
        } else if raw[j..].starts_with(b"\\\r\n") {
            v.extend_from_slice(b"\\\n");
            j += 3;
        } else if raw[j] == b'\\' {
            j += decode_escape(raw, j, &mut v);
        } else {
            v.push(raw[j]);
            j += 1;
        }
    }
    v
}

/// Decodes the double-quoted escape at `raw[j]` (a backslash) into `out`,
/// as Ruby does, and returns its length.
fn decode_escape(raw: &[u8], j: usize, out: &mut Vec<u8>) -> usize {
    let Some(&c) = raw.get(j + 1) else {
        out.push(b'\\');
        return 1;
    };
    // Up to `max` digits in `radix` from `k`: (value, end).
    let digits = |k: usize, max: usize, radix: u32| {
        let mut value = 0u32;
        let mut e = k;
        while e < raw.len() && e < k + max {
            let Some(d) = (raw[e] as char).to_digit(radix) else {
                break;
            };
            value = value * radix + d;
            e += 1;
        }
        (value, e)
    };
    let push_char = |out: &mut Vec<u8>, cp: u32| {
        let ch = char::from_u32(cp).unwrap_or('x');
        out.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
    };
    let byte = match c {
        b'x' => {
            let (value, e) = digits(j + 2, 2, 16);
            out.push(value as u8);
            return e - j;
        }
        b'0'..=b'7' => {
            let (value, e) = digits(j + 1, 3, 8);
            out.push((value & 0xff) as u8);
            return e - j;
        }
        b'u' if raw.get(j + 2) == Some(&b'{') => {
            let mut k = j + 3;
            loop {
                while matches!(raw.get(k), Some(b' ' | b'\t')) {
                    k += 1;
                }
                if raw.get(k).is_none_or(|&b| b == b'}') {
                    return (k + 1).min(raw.len()) - j;
                }
                let (cp, e) = digits(k, 6, 16);
                if e == k {
                    return k - j;
                }
                push_char(out, cp);
                k = e;
            }
        }
        b'u' => {
            let (cp, e) = digits(j + 2, 4, 16);
            push_char(out, cp);
            return e - j;
        }
        b'c' => return control(raw, j, j + 2, out),
        b'C' if raw.get(j + 2) == Some(&b'-') => return control(raw, j, j + 3, out),
        b'M' if raw.get(j + 2) == Some(&b'-') => {
            let mut inner = vec![];
            let n = escaped_target(raw, j + 3, &mut inner);
            out.push(inner.first().map_or(0x80, |b| b | 0x80));
            return 3 + n;
        }
        b'a' => 7,
        b'b' => 8,
        b'e' => 0x1b,
        b'f' => 0x0c,
        b'n' => b'\n',
        b'r' => b'\r',
        b's' => b' ',
        b't' => b'\t',
        b'v' => 0x0b,
        _ => {
            // Any other character stands for itself.
            let len = match c {
                0xc0..=0xdf => 2,
                0xe0..=0xef => 3,
                0xf0..=0xf7 => 4,
                _ => 1,
            }
            .min(raw.len() - j - 1);
            out.extend_from_slice(&raw[j + 1..j + 1 + len]);
            return 1 + len;
        }
    };
    out.push(byte);
    2
}

/// The character a control or meta escape applies to, at `k`: decoded into
/// `out` if it is an escape itself. Returns its length.
fn escaped_target(raw: &[u8], k: usize, out: &mut Vec<u8>) -> usize {
    match raw.get(k) {
        Some(b'\\') => decode_escape(raw, k, out),
        Some(&b) => {
            out.push(b);
            1
        }
        None => 0,
    }
}

/// `\cX` or `\C-X` starting at `j`, its target at `k`.
fn control(raw: &[u8], j: usize, k: usize, out: &mut Vec<u8>) -> usize {
    let mut inner = vec![];
    let n = escaped_target(raw, k, &mut inner);
    out.push(match inner.first() {
        Some(b'?') => 0x7f,
        Some(b) => b & 0x9f,
        None => 0,
    });
    k + n - j
}

/// `Parser::Lexer::Dedenter#dedent`.
fn parser_dedent(string: &[u8], level: usize, at_line_begin: bool) -> Vec<u8> {
    // `String#split("\\\n")`, trailing empty fields removed.
    let mut lines: Vec<Vec<u8>> = vec![];
    let mut rest = string;
    while let Some(k) = rest.windows(2).position(|w| w == b"\\\n") {
        lines.push(rest[..k].to_vec());
        rest = &rest[k + 2..];
    }
    lines.push(rest.to_vec());
    while lines.last().is_some_and(Vec::is_empty) {
        lines.pop();
    }
    if lines.len() == 1 {
        lines = vec![string.to_vec()];
    }
    for line in lines.iter_mut().skip(usize::from(!at_line_begin)) {
        let (mut left, mut remove) = (level as isize, 0);
        for &c in line.iter() {
            if left <= 0 {
                break;
            }
            match c {
                b' ' => {
                    remove += 1;
                    left -= 1;
                }
                b'\t' if 8 * (remove / 8 + 1) <= level => {
                    remove += 1;
                    left -= 8;
                }
                _ => break,
            }
        }
        line.drain(..remove);
    }
    lines.concat()
}

/// Whether `content` is one or more line continuations (`\\` LF, or
/// `\\` CRLF, which the Parser gem's buffer reads as LF) and nothing else.
fn only_continuations(mut content: &[u8]) -> bool {
    if content.is_empty() {
        return false;
    }
    while !content.is_empty() {
        if content.starts_with(b"\\\n") {
            content = &content[2..];
        } else if content.starts_with(b"\\\r\n") {
            content = &content[3..];
        } else {
            return false;
        }
    }
    true
}

fn is_heredoc(opening: Option<&Location<'_>>) -> bool {
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// Collects `ignored_literal_ranges` and `output_record_separator_ranges`.
struct Collector<'s> {
    src: &'s [u8],
    whitequark: bool,
    ranges: Vec<(usize, usize)>,
}

impl<'s> Collector<'s> {
    fn line_start(&self, i: usize) -> usize {
        self.src[..i]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |p| p + 1)
    }

    /// `loc.heredoc_body` of a `str`/`dstr` heredoc.
    fn heredoc_body(&mut self, opening: &[u8], parts: &[Part<'_>], closing: usize) {
        if self.whitequark {
            let first = match parts.first() {
                Some(Part::Str { start, end, .. }) if start == end => return,
                Some(Part::Str { start, .. }) => *start,
                Some(Part::Other { location, .. }) => location.0,
                None => return,
            };
            let begin = self.line_start(first);
            if begin < closing {
                self.ranges.push((begin, closing));
            }
            return;
        }
        let (children, _) = heredoc_children(self.src, opening, parts);
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            self.ranges
                .push((first.begin.min(last.begin), first.end.max(last.end)));
        }
    }

    /// The `str` children of an `xstr` or `regexp`.
    fn str_children(&mut self, children: &[Child]) {
        for c in children {
            if c.value.is_some() {
                self.ranges.push((c.begin, c.end));
            }
        }
    }

    /// A plain (non-interpolated) regexp or xstring's content.
    fn plain_content(&mut self, opening: &[u8], unescaped: &[u8], content: Location<'_>) {
        let (start, end) = span(&content);
        if start == end {
            return;
        }
        let text = &self.src[start..end];
        if self.whitequark && only_continuations(text) {
            return;
        }
        if self.whitequark || !text.contains(&b'\n') {
            self.ranges.push((start, end));
            return;
        }
        let children = line_continuation_children(unescaped, text, start, Some(opening));
        self.str_children(&children);
    }

    fn interpolated(&mut self, opening: &[u8], parts: &[Part<'_>]) {
        if self.whitequark {
            self.whitequark_str_parts(parts);
            return;
        }
        let children = interpolation_children(parts, opening);
        self.str_children(&children);
    }

    /// The `str` children of a heredoc `xstr`.
    fn heredoc_xstr(&mut self, opening: &[u8], parts: &[Part<'_>]) {
        if self.whitequark {
            if opening.starts_with(b"<<~") {
                self.whitequark_squiggly_xstr(parts);
            } else {
                self.whitequark_str_parts(parts);
            }
            return;
        }
        let (children, indented) = heredoc_children(self.src, opening, parts);
        let skip = usize::from(indented);
        self.str_children(&children[skip.min(children.len())..]);
    }

    /// The Parser gem's `str` children of an interpolated regexp or xstr
    /// (and a non-squiggly heredoc xstr). Its lexer drops line
    /// continuations from these literals and emits no `str` for an empty
    /// buffer, but keeps the buffer's start, so the next `str` begins at
    /// the first dropped continuation, across any interpolation.
    fn whitequark_str_parts(&mut self, parts: &[Part<'_>]) {
        let mut pending = None;
        for p in parts {
            if let Part::Str {
                content,
                start,
                end,
                ..
            } = *p
            {
                if only_continuations(content) {
                    pending = pending.or(Some(start));
                } else if start < end {
                    self.ranges.push((pending.take().unwrap_or(start), end));
                }
            }
        }
    }

    /// The Parser gem's `str` children of a `<<~` xstr. Its lexer keeps a
    /// line continuation in the buffer and flushes it at each real line end
    /// and interpolation, takes the dedent level from the lines a real line
    /// end starts (`infer_indent_level`), and the builder drops each `str`
    /// that `Lexer::Dedenter` empties.
    fn whitequark_squiggly_xstr(&mut self, parts: &[Part<'_>]) {
        let (Some(first), Some(last)) = (parts.first(), parts.last()) else {
            return;
        };
        let bounds = |p: &Part<'_>| match *p {
            Part::Str { start, end, .. } => (start, end),
            Part::Other { location, .. } => location,
        };
        let others: Vec<(usize, usize)> = parts
            .iter()
            .filter(|p| matches!(p, Part::Other { .. }))
            .map(bounds)
            .collect();
        let src = self.src;
        let body_end = bounds(last).1;
        // (begin, end, an interpolation comes right before it)
        let mut segs: Vec<(usize, usize, bool)> = vec![];
        let mut seg_start = None;
        let mut interrupted = false;
        let mut level: Option<usize> = None;
        let (mut measuring, mut indent) = (true, 0);
        let mut i = self.line_start(bounds(first).0);
        while i < body_end {
            if let Some(&(_, oe)) = others.iter().find(|o| o.0 == i) {
                if measuring {
                    level = Some(level.map_or(indent, |l| l.min(indent)));
                    measuring = false;
                }
                if let Some(s) = seg_start.take() {
                    segs.push((s, i, interrupted));
                }
                interrupted = true;
                i = oe;
                continue;
            }
            seg_start.get_or_insert(i);
            let b = src[i];
            if measuring {
                let crlf = b == b'\r' && src[i..].iter().find(|&&c| c != b'\r') == Some(&b'\n');
                match b {
                    b' ' => indent += 1,
                    b'\t' => indent += 8 - indent % 8,
                    b'\n' => measuring = false,
                    _ if crlf => {}
                    _ => {
                        level = Some(level.map_or(indent, |l| l.min(indent)));
                        measuring = false;
                    }
                }
            }
            if b == b'\\' {
                i += if src[i + 1..].starts_with(b"\r\n") {
                    3
                } else {
                    2
                };
                continue;
            }
            i += 1;
            if b == b'\n' {
                segs.push((seg_start.take().unwrap_or(i - 1), i, interrupted));
                interrupted = false;
                (measuring, indent) = (true, 0);
            }
        }
        if let Some(s) = seg_start {
            segs.push((s, body_end.min(i), interrupted));
        }
        let mut at_line_begin = true;
        for (b, e, interrupted) in segs {
            if interrupted {
                at_line_begin = false;
            }
            let value = parser_heredoc_value(&src[b..e]);
            let value = match level {
                Some(level) => parser_dedent(&value, level, at_line_begin),
                None => value,
            };
            at_line_begin = value.ends_with(b"\n");
            if !value.is_empty() {
                self.ranges.push((b, e));
            }
        }
    }

    fn parts(&self, list: ruby_prism::NodeList<'s>) -> Vec<Part<'s>> {
        list.iter().map(|n| part(self.src, &n)).collect()
    }
}

impl<'pr> Collector<'pr> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        let opening = node.opening_loc();
        if is_heredoc(opening.as_ref()) {
            let c = node.content_loc();
            let parts = [Part::Str {
                unescaped: node.unescaped().to_vec(),
                content: &self.src[c.start() as usize..c.end() as usize],
                start: c.start() as usize,
                end: c.end() as usize,
            }];
            let closing = node
                .closing_loc()
                .map_or(c.end() as usize, |l| l.start() as usize);
            let opening = opening.expect("heredoc");
            self.heredoc_body(opening.as_slice(), &parts, closing);
        } else if opening.is_some() {
            self.ranges.push(span(&node.location()));
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        let opening = node.opening_loc();
        if is_heredoc(opening.as_ref()) {
            let parts = self.parts(node.parts());
            let closing = node
                .closing_loc()
                .map_or(node.location().end() as usize, |l| l.start() as usize);
            let opening = opening.expect("heredoc");
            self.heredoc_body(opening.as_slice(), &parts, closing);
        } else if opening.is_some() {
            self.ranges.push(span(&node.location()));
        }
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        let opening = node.opening_loc();
        if is_heredoc(Some(&opening)) {
            let c = node.content_loc();
            let parts = [Part::Str {
                unescaped: node.unescaped().to_vec(),
                content: &self.src[c.start() as usize..c.end() as usize],
                start: c.start() as usize,
                end: c.end() as usize,
            }];
            self.heredoc_xstr(opening.as_slice(), &parts);
        } else {
            self.plain_content(opening.as_slice(), node.unescaped(), node.content_loc());
        }
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let opening = node.opening_loc();
        let parts = self.parts(node.parts());
        if is_heredoc(Some(&opening)) {
            self.heredoc_xstr(opening.as_slice(), &parts);
        } else {
            self.interpolated(opening.as_slice(), &parts);
        }
    }

    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.plain_content(
            node.opening_loc().as_slice(),
            node.unescaped(),
            node.content_loc(),
        );
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.plain_content(
            node.opening_loc().as_slice(),
            node.unescaped(),
            node.content_loc(),
        );
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        let parts = self.parts(node.parts());
        self.interpolated(node.opening_loc().as_slice(), &parts);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        let parts = self.parts(node.parts());
        self.interpolated(node.opening_loc().as_slice(), &parts);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        if node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"%"))
        {
            self.ranges.push(span(&node.location()));
        }
    }

    fn visit_global_variable_read_node(&mut self, node: &ruby_prism::GlobalVariableReadNode<'pr>) {
        if node.location().as_slice() == b"$\\" {
            self.ranges.push(span(&node.location()));
        }
    }
}

#[cfg(test)]
mod tests;
