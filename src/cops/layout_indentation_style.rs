//! `Layout/IndentationStyle`: tabs (or, with `EnforcedStyle: tabs`, spaces)
//! in indentation.
//!
//! A port of upstream's line-based cop (rubocop 1.92.3), quirks included:
//!
//! * Lines are `processed_source.lines`: `Buffer#source_lines` (CRLF as LF,
//!   one CR before the LF dropped by `chomp!`), cut at the first `__END__`
//!   line after the last token's line, so a data section is not checked but
//!   `=begin`/`=end` comments are.
//! * `spaces` matches `/\A\s*\t+/` (leading ASCII whitespace through its last
//!   tab: `" \tx"` reports both characters), `tabs` matches `/\A +/`.
//! * An offense is skipped when its range lies inside a string literal's
//!   range: `loc.expression` of a `str`/`dstr`/`xstr` with an opening
//!   delimiter, or `heredoc_body.join(heredoc_end.begin)` for a heredoc,
//!   which ends at the start of the terminator's line (`heredoc_end`
//!   includes its indentation), so the terminator's indentation is checked.
//!   Strings without a delimiter (`%w` elements, the parts of a `dstr`) and
//!   symbols and regexps are not literals here, so their lines are checked.
//! * The correction replaces the range: each tab by `IndentationWidth`
//!   spaces, or the spaces by `size / IndentationWidth` tabs (nothing when
//!   fewer spaces than the width).

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Visit};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&IndentationStyle),
    status: super::Status::Ported,
    notes: "An `IndentationWidth` (or `Layout/IndentationWidth` `Width`) that upstream's corrector raises on (negative, or 0 with `EnforcedStyle: tabs`) or that is not an integer runs in the bridge.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/IndentationStyle";

pub struct IndentationStyle;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Spaces,
    Tabs,
}

struct Configured {
    style: Style,
    /// `configured_indentation_width`.
    width: usize,
}

impl super::NativeCop for IndentationStyle {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyle") {
            Some("spaces") => Style::Spaces,
            Some("tabs") => Style::Tabs,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // Upstream's corrector raises on these (`' ' * -1`, `n / 0`), and
        // it runs whenever an offense is added.
        if width < 0 || (width == 0 && style == Style::Tabs) {
            return Err(format!("unsupported indentation width {width}"));
        }
        Ok(Box::new(Configured {
            style,
            width: width as usize,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let nlines = line_count(src, file);
        let idx = src.line_index();
        let mut ranges: Option<StringRanges> = None;
        let mut offenses = vec![];
        for line0 in 0..nlines {
            let line = src.line_bytes(line0);
            let Some(len) = self.find_offense(&line) else {
                continue;
            };
            let begin = idx.line_start(line0);
            let end = begin + len;
            let ranges =
                ranges.get_or_insert_with(|| StringRanges::new(&src.raw, &file.parse.node()));
            if ranges.contains(begin, end) {
                continue;
            }
            let text = &line[..len];
            let replacement = if text.contains(&b'\t') {
                // `autocorrect_lambda_for_tabs`
                let mut out = Vec::with_capacity(len * self.width.max(1));
                for &b in text {
                    if b == b'\t' {
                        out.resize(out.len() + self.width, b' ');
                    } else {
                        out.push(b);
                    }
                }
                out
            } else {
                // `autocorrect_lambda_for_spaces`: the range is all spaces.
                vec![b'\t'; len / self.width]
            };
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: match self.style {
                    Style::Spaces => "Tab detected in indentation.",
                    Style::Tabs => "Space detected in indentation.",
                }
                .to_string(),
                begin,
                end,
                correctable: true,
                edits: vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }],
                ..Default::default()
            });
        }
        offenses
    }
}

impl Configured {
    /// The length of the offense at the start of `line`, if any.
    fn find_offense(&self, line: &[u8]) -> Option<usize> {
        match self.style {
            // `/\A\s*\t+/`: the leading whitespace through its last tab.
            Style::Spaces => {
                let ws = line
                    .iter()
                    .take_while(|&&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
                    .count();
                line[..ws].iter().rposition(|&b| b == b'\t').map(|p| p + 1)
            }
            // `/\A +/`
            Style::Tabs => {
                let n = line.iter().take_while(|&&b| b == b' ').count();
                (n > 0).then_some(n)
            }
        }
    }
}

/// `processed_source.lines.size`: `Buffer#source_lines`, cut at the first
/// `__END__` line at or after index `tokens.last.line` (looked for only when
/// some line is `__END__`).
fn line_count(src: &SourceFile, file: &super::FileContext<'_>) -> usize {
    let all = src.line_count();
    let is_end = |ix: usize| src.line_bytes(ix).as_ref() == b"__END__";
    if !(0..all).any(is_end) {
        return all;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last_token_line..all).find(|&ix| is_end(ix)).unwrap_or(all)
}

/// `string_literal_ranges`, with `in_string_literal?` as [`Self::contains`].
struct StringRanges {
    /// (begin, end) sorted by begin.
    begins: Vec<usize>,
    /// The largest end among the ranges up to each index.
    max_ends: Vec<usize>,
}

impl StringRanges {
    fn new(src: &[u8], root: &ruby_prism::Node<'_>) -> StringRanges {
        let mut v = Collector {
            src,
            ranges: vec![],
        };
        v.visit(root);
        let mut ranges = v.ranges;
        ranges.sort_unstable();
        let mut max = 0;
        let max_ends = ranges
            .iter()
            .map(|&(_, e)| {
                max = max.max(e);
                max
            })
            .collect();
        StringRanges {
            begins: ranges.iter().map(|&(b, _)| b).collect(),
            max_ends,
        }
    }

    /// `ranges.any? { |range| range.contains?(tabs_range) }`.
    fn contains(&self, begin: usize, end: usize) -> bool {
        let n = self.begins.partition_point(|&b| b <= begin);
        n > 0 && self.max_ends[n - 1] >= end
    }
}

struct Collector<'s> {
    src: &'s [u8],
    ranges: Vec<(usize, usize)>,
}

impl Collector<'_> {
    /// One `str`/`dstr`/`xstr` node: Prism's node location, opening and
    /// closing, and where its content starts (for a heredoc's body).
    fn add(
        &mut self,
        loc: Location<'_>,
        opening: Option<Location<'_>>,
        content_start: Option<usize>,
        closing: Option<Location<'_>>,
    ) {
        // `str.loc?(:begin)` (a heredoc always has one).
        let Some(open) = opening else {
            return;
        };
        if open.as_slice().starts_with(b"<<") {
            let Some(close) = closing else {
                return;
            };
            // `heredoc_body.join(heredoc_end.begin)`: from the start of the
            // body's first line to the start of the terminator's line.
            let close_start = close.start() as usize;
            let first = content_start.unwrap_or(close_start);
            self.ranges.push((
                line_start(self.src, first),
                line_start(self.src, close_start),
            ));
        } else {
            self.ranges.push((loc.start() as usize, loc.end() as usize));
        }
    }
}

/// The start of the line holding byte `pos`.
fn line_start(src: &[u8], pos: usize) -> usize {
    src[..pos]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |p| p + 1)
}

impl<'pr> Visit<'pr> for Collector<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(
            node.location(),
            node.opening_loc(),
            Some(node.content_loc().start() as usize),
            node.closing_loc(),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        let first = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(
            node.location(),
            node.opening_loc(),
            first,
            node.closing_loc(),
        );
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(
            node.location(),
            Some(node.opening_loc()),
            Some(node.content_loc().start() as usize),
            Some(node.closing_loc()),
        );
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let first = node
            .parts()
            .iter()
            .next()
            .map(|p| p.location().start() as usize);
        self.add(
            node.location(),
            Some(node.opening_loc()),
            first,
            Some(node.closing_loc()),
        );
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

#[cfg(test)]
mod tests;
