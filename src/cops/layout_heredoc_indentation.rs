//! `Layout/HeredocIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every heredoc `str`/`dstr`/`xstr`
//! (`Heredoc#on_str`): the indentation of its body (`loc.heredoc_body`)
//! against the opener line's indentation plus `IndentationWidth` for `<<~`,
//! and a zero body indentation (or an ActiveSupport `squish`) for `<<-`/`<<`.
//! No tokens are involved.
//!
//! The only engine-dependent part is where `loc.heredoc_body` starts and ends
//! (the join of the node's first and last parts):
//!
//! - `parser_whitequark`: the first part starts at the start of the body's
//!   first line, except that a leading `#@ivar`-style interpolation is a part
//!   of its own that starts after the `#`; the last part ends at the
//!   terminator line.
//! - `parser_prism` (Prism's translation layer, `visit_heredoc`): the parts
//!   are rebuilt from Prism's, splitting string parts at line breaks
//!   (`string_nodes_from_line_continuations`) and dropping empty `str`
//!   parts, so a squiggly body line holding only a line continuation does
//!   not count; a `<<~` heredoc whose first Prism part is an interpolation
//!   gets an opening part from the start of that line.
//!
//! `loc.heredoc_end` is the terminator line without its line break in both.
//! Texts are Parser's buffer's (CRLF as LF), lengths in characters.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/HeredocIndentation";

pub struct HeredocIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HeredocIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g08) and all 10 corpus variants (1431 offenses), -a/-A clean",
};

#[derive(Debug)]
struct Cfg {
    /// `Alignment#configured_indentation_width`.
    width: i64,
    /// `max_line_length`: `None` when `Layout/LineLength` is disabled.
    max_line_length: Option<i64>,
    /// `Layout/LineLength`'s `AllowHeredoc` is truthy.
    allow_heredoc: bool,
    /// `AllCops: ActiveSupportExtensionsEnabled`.
    active_support: bool,
    /// `ParserEngine: parser_prism` (else `parser_whitequark`).
    prism: bool,
}

impl super::NativeCop for HeredocIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(Value::Int(i)) if *i >= 0 => *i,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        let line_length = config.for_cop_owned("Layout/LineLength");
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            match line_length.get("Max") {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => Some(120),
                Some(Value::Int(i)) => Some(*i),
                Some(v) => return Err(format!("unsupported Layout/LineLength Max {}", v.to_s())),
            }
        } else {
            None
        };
        let allow_heredoc = line_length.get("AllowHeredoc").is_some_and(Value::truthy);
        let prism = match config.parser_engine().as_str() {
            "parser_whitequark" => false,
            "parser_prism" => true,
            e => return Err(format!("unsupported ParserEngine {e}")),
        };
        Ok(Box::new(Cfg {
            width,
            max_line_length,
            allow_heredoc,
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
            prism,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            squished: HashSet::new(),
            offending: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::CallNode,
            super::nodes::Kind::StringNode,
            super::nodes::Kind::InterpolatedStringNode,
            super::nodes::Kind::XStringNode,
            super::nodes::Kind::InterpolatedXStringNode,
        ]) {
            v.on_node(nodes.node(id));
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    /// Openers of heredocs that are the receiver of a `squish`/`squish!`
    /// `send` (`squish_method?(node.parent)`).
    squished: HashSet<usize>,
    /// `offending_heredoc_bodies`.
    offending: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A heredoc as upstream's cop reads it.
struct Heredoc<'pr> {
    opening: Location<'pr>,
    /// `loc.heredoc_body`, raw byte offsets.
    body: (usize, usize),
    /// `loc.heredoc_end`, raw byte offsets.
    end: (usize, usize),
}

/// A part of a Prism heredoc, as the translation layer visits it.
enum Part<'pr> {
    Str {
        start: usize,
        end: usize,
        content: &'pr [u8],
        unescaped: Vec<u8>,
    },
    /// An embedded variable (`#@x`): its Parser node is the variable.
    Var {
        start: usize,
        var_start: usize,
        end: usize,
    },
    /// Any other part (`#{...}`).
    Other { start: usize, end: usize },
}

impl Part<'_> {
    fn start(&self) -> usize {
        match *self {
            Part::Str { start, .. } | Part::Var { start, .. } | Part::Other { start, .. } => start,
        }
    }
}

fn part<'pr>(n: &Node<'pr>) -> Part<'pr> {
    let l = n.location();
    let (start, end) = (l.start() as usize, l.end() as usize);
    if let Some(s) = n.as_string_node() {
        let c = s.content_loc();
        Part::Str {
            start: c.start() as usize,
            end: c.end() as usize,
            content: c.as_slice(),
            unescaped: s.unescaped().to_vec(),
        }
    } else if let Some(v) = n.as_embedded_variable_node() {
        Part::Var {
            start,
            var_start: v.variable().location().start() as usize,
            end,
        }
    } else {
        Part::Other { start, end }
    }
}

/// Ruby's `String#lines`: split after each `\n`.
fn lines(s: &[u8]) -> Vec<&[u8]> {
    s.split_inclusive(|&b| b == b'\n').collect()
}

/// `line[/(\\*)\r?\n$/, 1]&.length&.odd?` for a line from [`lines`].
fn continued(line: &[u8]) -> bool {
    let Some(mut i) = line.len().checked_sub(1) else {
        return false;
    };
    if line[i] != b'\n' {
        return false;
    }
    if i > 0 && line[i - 1] == b'\r' {
        i -= 1;
    }
    let run = line[..i].iter().rev().take_while(|&&b| b == b'\\').count();
    run % 2 == 1
}

/// The `unescaped_lines_count` term of one escaped line: the `\n` escapes
/// (`scan(/(\\*)n/)` matches with an odd run), one fewer when the line ends
/// with one (`/(?:\A|[^\\])(?:\\\\)*\\n\z/`).
fn escaped_newlines(line: &[u8]) -> usize {
    let mut count = 0usize;
    let mut run = 0usize;
    for &b in line {
        if b == b'\\' {
            run += 1;
            continue;
        }
        if b == b'n' && run % 2 == 1 {
            count += 1;
        }
        run = 0;
    }
    // The line ends with `n` preceded by an odd backslash run.
    let ends = line.last() == Some(&b'n') && {
        let r = line[..line.len() - 1]
            .iter()
            .rev()
            .take_while(|&&b| b == b'\\')
            .count();
        r % 2 == 1
    };
    if ends && count > 0 {
        count -= 1;
    }
    count
}

/// The `(begin, end)` of each `str` the translation layer's
/// `string_nodes_from_line_continuations` makes of a string part, with
/// whether its value is empty.
fn line_pieces(
    unescaped: &[u8],
    escaped: &[u8],
    start: usize,
    non_interpolating: bool,
) -> Vec<(usize, usize, bool)> {
    let unescaped = lines(unescaped);
    let escaped = lines(escaped);
    let mut out = vec![];
    let mut start = start;
    if non_interpolating {
        for (i, e) in escaped.iter().enumerate() {
            let empty = unescaped.get(i).is_none_or(|u| u.is_empty());
            out.push((start, start + e.len(), empty));
            start += e.len();
        }
        return out;
    }
    let mut escaped_lengths = vec![];
    let mut normalized_lengths: Vec<usize> = vec![];
    let mut do_next: Vec<bool> = vec![];
    let mut i = 0;
    while i < escaped.len() {
        let mut j = i + 1;
        while j < escaped.len() && continued(escaped[j - 1]) {
            j += 1;
        }
        let chunk = &escaped[i..j];
        let len: usize = chunk.iter().map(|l| l.len()).sum();
        escaped_lengths.push(len);
        let count: usize = chunk.iter().map(|l| escaped_newlines(l)).sum();
        normalized_lengths.extend(std::iter::repeat_n(0, count + 1));
        *normalized_lengths.last_mut().expect("one") = len;
        do_next.extend(std::iter::repeat_n(false, count + 1));
        *do_next.last_mut().expect("one") = true;
        i = j;
    }
    let mut current = 0usize;
    let mut text_empty = true;
    let mut emitted = 0usize;
    for (index, u) in unescaped.iter().enumerate() {
        text_empty &= u.is_empty();
        current += normalized_lengths.get(index).copied().unwrap_or(0);
        if do_next.get(index).copied().unwrap_or(false) {
            out.push((start, start + current, text_empty));
            start += escaped_lengths.get(emitted).copied().unwrap_or(0);
            current = 0;
            text_empty = true;
            emitted += 1;
        }
    }
    out
}

/// The raw end of `loc.heredoc_end`: the terminator without its line break.
fn terminator_end(src: &[u8], start: usize, end: usize) -> usize {
    let mut e = end;
    while e > start && crate::cops::util::is_space(src[e - 1]) {
        e -= 1;
    }
    e
}

impl<'f> Checker<'_, 'f> {
    /// The heredoc's locations, if `node` is a heredoc.
    fn heredoc<'pr>(&self, node: &Node<'pr>) -> Option<Heredoc<'pr>> {
        let (opening, parts, closing): (Location<'pr>, Vec<Part<'pr>>, Location<'pr>) =
            if let Some(s) = node.as_string_node() {
                let c = s.content_loc();
                let p = Part::Str {
                    start: c.start() as usize,
                    end: c.end() as usize,
                    content: c.as_slice(),
                    unescaped: s.unescaped().to_vec(),
                };
                (s.opening_loc()?, vec![p], s.closing_loc()?)
            } else if let Some(s) = node.as_interpolated_string_node() {
                (
                    s.opening_loc()?,
                    s.parts().iter().map(|p| part(&p)).collect(),
                    s.closing_loc()?,
                )
            } else if let Some(s) = node.as_x_string_node() {
                let c = s.content_loc();
                let p = Part::Str {
                    start: c.start() as usize,
                    end: c.end() as usize,
                    content: c.as_slice(),
                    unescaped: s.unescaped().to_vec(),
                };
                (s.opening_loc(), vec![p], s.closing_loc())
            } else {
                let s = node.as_interpolated_x_string_node()?;
                (
                    s.opening_loc(),
                    s.parts().iter().map(|p| part(&p)).collect(),
                    s.closing_loc(),
                )
            };
        let open = opening.as_slice();
        if !open.starts_with(b"<<") {
            return None;
        }
        let src = self.file.source;
        let close_start = closing.start() as usize;
        let close_end = closing.end() as usize;
        let end = (
            close_start,
            terminator_end(&src.raw, close_start, close_end),
        );
        let ranges = if self.cfg.prism {
            self.prism_children(open, &parts)
        } else {
            whitequark_children(src, &parts, close_start)
        };
        let body = match ranges {
            Some((b, e)) => (b, e),
            None => (close_start, close_start),
        };
        Some(Heredoc { opening, body, end })
    }

    /// `join(children.first, children.last)` of the translation layer's
    /// `visit_heredoc`.
    fn prism_children(&self, open: &[u8], parts: &[Part<'_>]) -> Option<(usize, usize)> {
        let src = self.file.source;
        let non_interpolating = open.ends_with(b"'");
        let mut children: Vec<(usize, usize)> = vec![];
        if open.starts_with(b"<<~")
            && let Some(first) = parts.first()
            && !matches!(first, Part::Str { .. })
        {
            let s = first.start();
            children.push((crate::cops::util::line_start_of(src, s), s));
        }
        for p in parts {
            match p {
                Part::Str {
                    start,
                    end,
                    content,
                    unescaped,
                } => {
                    let (start, end) = (*start, *end);
                    if content.contains(&b'\n') {
                        for (b, e, empty) in
                            line_pieces(unescaped, content, start, non_interpolating)
                        {
                            if !empty {
                                children.push((b, e));
                            }
                        }
                    } else if !unescaped.is_empty() {
                        children.push((start, end));
                    }
                }
                Part::Var { var_start, end, .. } => children.push((*var_start, *end)),
                Part::Other { start, end } => children.push((*start, *end)),
            }
        }
        let first = children.first()?;
        let last = children.last()?;
        Some((first.0.min(last.0), first.1.max(last.1)))
    }

    fn on_heredoc(&mut self, node: &Node<'_>) {
        let Some(h) = self.heredoc(node) else {
            return;
        };
        let src = self.file.source;
        let body = src.text(h.body.0, h.body.1);
        if body
            .chars()
            .all(|c| matches!(c, '\0' | ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
        {
            return;
        }
        let body_indent_level = indent_level(&body) as i64;
        let open = h.opening.as_slice();
        let indent_type = match open.get(2) {
            Some(b'~') => Some('~'),
            Some(b'-') => Some('-'),
            _ => None,
        };
        let opener = h.opening.start() as usize;
        let base = self.base_indent_level(opener);
        let squish = self.cfg.active_support && self.squished.contains(&opener);
        if indent_type == Some('~') {
            if base + self.cfg.width == body_indent_level {
                return;
            }
        } else if !(body_indent_level == 0 || squish) {
            return;
        }
        if self.line_too_long(&body, base, body_indent_level) {
            return;
        }
        // register_offense
        let opener_end = h.opening.end() as usize;
        if self
            .offending
            .iter()
            .any(|&(b, e)| opener >= b && opener_end <= e)
        {
            return;
        }
        self.offending.push(h.body);
        let width = self.cfg.width;
        let message = match indent_type {
            Some('~') => format!("Use {width} spaces for indentation in a heredoc."),
            t => format!(
                "Use {width} spaces for indentation in a heredoc by using `<<~` instead of `{}`.",
                if t == Some('-') { "<<-" } else { "<<" }
            ),
        };
        let mut edits = vec![];
        if indent_type == Some('~') || squish {
            // adjust_squiggly
            edits.push(Edit {
                begin: h.body.0,
                end: h.body.1,
                replacement: indented_body(
                    &buffer_bytes(src, h.body),
                    body_indent_level as usize,
                    (base + width) as usize,
                ),
                replacement_json: None,
            });
            edits.push(Edit {
                begin: h.end.0,
                end: h.end.1,
                replacement: indented_end(&buffer_bytes(src, h.end), base as usize),
                replacement_json: None,
            });
        }
        if indent_type != Some('~') {
            // adjust_minus: `node.source.sub(/<<-?/, '<<~')`.
            let rest = opener + if indent_type == Some('-') { 3 } else { 2 };
            let mut r = b"<<~".to_vec();
            src.buffer_bytes(rest, opener_end, &mut r);
            edits.push(Edit {
                begin: opener,
                end: opener_end,
                replacement: r,
                replacement_json: None,
            });
        }
        // The corrector's flattened edits come in source order.
        edits.sort_by_key(|e| e.begin);
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            h.body.0,
            h.body.1,
            Some(edits),
        ));
    }

    /// `indent_level(processed_source.lines[line - 1])` for the opener's
    /// line.
    fn base_indent_level(&self, opener: usize) -> i64 {
        let src = self.file.source;
        let line = src.line_text(src.line_index().line_of(opener));
        indent_level(&line) as i64
    }

    /// `line_too_long?(node)`.
    fn line_too_long(&self, body: &str, base: i64, actual: i64) -> bool {
        let Some(max) = self.cfg.max_line_length else {
            return false;
        };
        if self.cfg.allow_heredoc {
            return false;
        }
        let increase = base + self.cfg.width - actual;
        // `lines.each_line.max_by { |line| line.chomp.size }.chomp`: the
        // first longest line.
        let mut longest: Option<usize> = None;
        for l in body.split_inclusive('\n') {
            let n = chomp(l).chars().count();
            if longest.is_none_or(|m| n > m) {
                longest = Some(n);
            }
        }
        longest.unwrap_or(0) as i64 + increase >= max
    }
}

/// `whitequark`'s `join(parts.first, parts.last)`.
fn whitequark_children(
    src: &crate::source::SourceFile,
    parts: &[Part<'_>],
    close_start: usize,
) -> Option<(usize, usize)> {
    let first = parts.first()?;
    let s = first.start();
    let line_start = crate::cops::util::line_start_of(src, s);
    let begin = match *first {
        Part::Var {
            start, var_start, ..
        } if start == line_start => var_start,
        Part::Str { start, end, .. } if start == end => return None,
        _ => line_start,
    };
    Some((begin, close_start))
}

/// Ruby's `String#chomp` (no argument).
fn chomp(s: &str) -> &str {
    if let Some(r) = s.strip_suffix("\r\n") {
        r
    } else if let Some(r) = s.strip_suffix('\n') {
        r
    } else {
        s.strip_suffix('\r').unwrap_or(s)
    }
}

/// `Heredoc#indent_level`: the smallest leading `\s*` of the lines whose
/// leading whitespace does not take the whole line through its `\n`.
fn indent_level(s: &str) -> usize {
    s.split_inclusive('\n')
        .filter_map(|line| {
            let ws = line
                .bytes()
                .take_while(|&b| crate::cops::util::is_space(b))
                .count();
            (!line[..ws].ends_with('\n')).then_some(ws)
        })
        .min()
        .unwrap_or(0)
}

/// The range's text as Parser's buffer has it (`SourceFile::buffer_bytes`:
/// re-encoded from the magic comment's encoding, CRLF as LF).
fn buffer_bytes(src: &crate::source::SourceFile, (begin, end): (usize, usize)) -> Vec<u8> {
    let mut out = Vec::with_capacity(end - begin);
    src.buffer_bytes(begin, end, &mut out);
    out
}

/// `body.gsub(/^[^\S\r\n]{level}/, ' ' * correct)`.
fn indented_body(body: &[u8], level: usize, correct: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(body.len() + 16);
    let mut at_line_start = true;
    let mut i = 0;
    while i < body.len() {
        if at_line_start {
            at_line_start = false;
            let ws = body[i..]
                .iter()
                .take(level)
                .take_while(|&&b| matches!(b, b' ' | b'\t' | 0x0b | 0x0c))
                .count();
            if ws == level {
                out.extend(std::iter::repeat_n(b' ', correct));
                i += level;
                continue;
            }
        }
        let b = body[i];
        out.push(b);
        if b == b'\n' {
            at_line_start = true;
        }
        i += 1;
    }
    out
}

/// `indented_end(node)`.
fn indented_end(end: &[u8], correct: usize) -> Vec<u8> {
    let level = end
        .iter()
        .take_while(|&&b| crate::cops::util::is_space(b))
        .count();
    if level < correct {
        let mut out = vec![b' '; correct];
        out.extend_from_slice(&end[level..]);
        out
    } else {
        end.to_vec()
    }
}

impl Checker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            // `(send _ {:squish :squish!})` with the heredoc as receiver.
            if let Some(r) = node.receiver()
                && matches!(node.name().as_slice(), b"squish" | b"squish!")
                && node.arguments().is_none()
                && !node
                    .block()
                    .is_some_and(|b| b.as_block_argument_node().is_some())
                && !node
                    .call_operator_loc()
                    .is_some_and(|l| l.as_slice() == b"&.")
                && self.heredoc(&r).is_some()
            {
                self.squished.insert(r.location().start() as usize);
            }
        } else if let Some(node) = node.as_string_node() {
            let node = &node;
            self.on_heredoc(&node.as_node());
        } else if let Some(node) = node.as_interpolated_string_node() {
            let node = &node;
            self.on_heredoc(&node.as_node());
        } else if let Some(node) = node.as_x_string_node() {
            let node = &node;
            self.on_heredoc(&node.as_node());
        } else if let Some(node) = node.as_interpolated_x_string_node() {
            let node = &node;
            self.on_heredoc(&node.as_node());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indent_level_skips_blank_lines() {
        assert_eq!(indent_level("    foo\n\n  bar\n"), 2);
        assert_eq!(indent_level("  \n"), 0);
        assert_eq!(indent_level(""), 0);
    }

    #[test]
    fn indented_body_replaces_exact_runs() {
        assert_eq!(indented_body(b"foo\n  bar\n", 0, 2), b"  foo\n    bar\n");
        assert_eq!(
            indented_body(b"    a\n \n  b\n", 2, 4),
            b"      a\n \n    b\n"
        );
    }

    #[test]
    fn line_pieces_drop_continuation_only_lines() {
        assert_eq!(line_pieces(b"", b"  \\\n", 0, false), vec![]);
        assert_eq!(
            line_pieces(b"foo \n", b"  foo \\\n", 4, false),
            vec![(4, 12, false)]
        );
    }
}
