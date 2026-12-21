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

use super::nodes::{Kind, NodeIndex};
use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Location;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&IndentationStyle),
    status: super::Status::Verified,
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, -a/-A on the repos (spaces default and tabs IndentationWidth 4) and the spec mini corpus; EnforcedStyle spaces/tabs on rails/discourse/mastodon (also tabs at TargetRubyVersion 3.4); IndentationWidth and Layout/IndentationWidth Width 0/1/2/4/8, precedence, false/nil fallback; edge files (mixed tabs/spaces, strings, heredocs, xstr, dsym, %W, =begin, __END__, CRLF, lone CR, BOM, Latin-1, Shift_JIS, binary, directives, &., numblock/it) at 2.7 and 3.4 with -a/-A. Widths upstream's corrector raises on (negative, 0 with tabs, NaN/Inf floats, strings, true, symbols, arrays, hashes) reproduce its exception natively; floats are truncated as String#* does. Integers above 1e6, bignums and floats outside 1e-3..1e6 (besides 0/NaN/Inf) go to the bridge",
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
    width: Width,
}

/// `configured_indentation_width`, as far as the corrector's arithmetic
/// cares.
#[derive(Clone, Debug)]
enum Width {
    Int(i64),
    Float(f64),
    /// Anything else truthy: `' ' * w` and `n / w` raise `TypeError`.
    Other {
        /// `rb_obj_class(w)` (`true` for `true`).
        class: String,
        /// What `Integer#/` names in its coercion error: `w.inspect` for
        /// a special constant, its class otherwise.
        coerced: String,
    },
}

/// An exception upstream's corrector raises: (class, message).
type RubyError = (&'static str, String);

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
        Ok(Box::new(Configured { style, width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
///
/// Widths whose arithmetic would need huge strings or Ruby's float
/// formatting in an error message (`float 1e+30 out of range of integer`)
/// run in the bridge.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<Width, String> {
    const MAX: f64 = 1_000_000.0;
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        let other = |class: &str, coerced: String| {
            Ok(Width::Other {
                class: class.to_string(),
                coerced,
            })
        };
        return match v {
            Value::Nil | Value::Bool(false) => continue,
            Value::Int(i) if *i <= MAX as i64 => Ok(Width::Int(*i)),
            Value::Float(f)
                if f.is_nan()
                    || f.is_infinite()
                    || *f == 0.0
                    || (1e-3..=MAX).contains(&f.abs()) =>
            {
                Ok(Width::Float(*f))
            }
            Value::Bool(true) => other("true", "true".into()),
            Value::Sym(_) => other("Symbol", v.inspect()),
            Value::Str(_) => other("String", "String".into()),
            Value::Regexp(_) => other("Regexp", "Regexp".into()),
            Value::Array(_) => other("Array", "Array".into()),
            Value::Hash(_) => other("Hash", "Hash".into()),
            other => Err(format!("unsupported indentation width {}", other.to_s())),
        };
    }
    Ok(Width::Int(2))
}

/// `Float` to `long` as `String#*` converts its argument (`NUM2LONG`),
/// for floats [`configured_indentation_width`] keeps in range.
fn float_to_long(f: f64) -> Result<i64, RubyError> {
    if f.is_nan() {
        Err(("RangeError", "float NaN out of range of integer".into()))
    } else if f.is_infinite() {
        let sign = if f < 0.0 { "-" } else { "" };
        Err((
            "RangeError",
            format!("float {sign}Inf out of range of integer"),
        ))
    } else {
        Ok(f.trunc() as i64)
    }
}

/// `String#*`'s check of its (converted) count.
fn repeat_count(n: i64) -> Result<usize, RubyError> {
    usize::try_from(n).map_err(|_| ("ArgumentError", "negative argument".to_string()))
}

impl Configured {
    /// The correction of an offense's text (`autocorrect`), or the
    /// exception upstream's corrector raises.
    fn replacement(&self, text: &[u8]) -> Result<Vec<u8>, RubyError> {
        if text.contains(&b'\t') {
            // `autocorrect_lambda_for_tabs`: `' ' * configured_indentation_width`.
            let n = match &self.width {
                Width::Int(i) => repeat_count(*i)?,
                Width::Float(f) => repeat_count(float_to_long(*f)?)?,
                Width::Other { class, .. } => {
                    return Err((
                        "TypeError",
                        format!("no implicit conversion of {class} into Integer"),
                    ));
                }
            };
            let mut out = Vec::with_capacity(text.len() * n.max(1));
            for &b in text {
                if b == b'\t' {
                    out.resize(out.len() + n, b' ');
                } else {
                    out.push(b);
                }
            }
            Ok(out)
        } else {
            // `autocorrect_lambda_for_spaces`: the range is all spaces, so
            // `"\t" * (match.size / configured_indentation_width)`.
            let size = text.len();
            let n = match &self.width {
                Width::Int(0) => return Err(("ZeroDivisionError", "divided by 0".into())),
                // `Integer#/` floors.
                Width::Int(i) => {
                    let (q, r) = (size as i64 / i, size as i64 % i);
                    if r != 0 && (r < 0) != (*i < 0) {
                        q - 1
                    } else {
                        q
                    }
                }
                Width::Float(f) => float_to_long(size as f64 / f)?,
                Width::Other { coerced, .. } => {
                    return Err((
                        "TypeError",
                        format!("{coerced} can't be coerced into Integer"),
                    ));
                }
            };
            Ok(vec![b'\t'; repeat_count(n)?])
        }
    }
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
            let ranges = ranges.get_or_insert_with(|| StringRanges::new(&src.raw, file.nodes()));
            if ranges.contains(begin, end) {
                continue;
            }
            let text = &line[..len];
            // `add_offense` runs the corrector block only on enabled lines;
            // an exception from it ends the investigation (it was raised in
            // `on_new_investigation`, which has no node), dropping this
            // offense.
            let replacement = match self.replacement(text) {
                Ok(r) => Some(r),
                Err((class, message)) if file.enabled_lines(COP_NAME, begin, end) => {
                    file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: None,
                        column: None,
                        class: class.into(),
                        message,
                    });
                    break;
                }
                Err(_) => None,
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
                edits: replacement
                    .map(|replacement| Edit {
                        begin,
                        end,
                        replacement,
                        replacement_json: None,
                    })
                    .into_iter()
                    .collect(),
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
    fn new(src: &[u8], nodes: &NodeIndex<'_>) -> StringRanges {
        let mut v = Collector {
            src,
            ranges: vec![],
        };
        for id in nodes.ids_of_any(&[
            Kind::StringNode,
            Kind::InterpolatedStringNode,
            Kind::XStringNode,
            Kind::InterpolatedXStringNode,
        ]) {
            v.check_node(nodes.node(id));
        }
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

impl Collector<'_> {
    fn check_node(&mut self, node: &ruby_prism::Node<'_>) {
        if let Some(node) = node.as_string_node() {
            self.add(
                node.location(),
                node.opening_loc(),
                Some(node.content_loc().start() as usize),
                node.closing_loc(),
            );
        } else if let Some(node) = node.as_interpolated_string_node() {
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
        } else if let Some(node) = node.as_x_string_node() {
            self.add(
                node.location(),
                Some(node.opening_loc()),
                Some(node.content_loc().start() as usize),
                Some(node.closing_loc()),
            );
        } else if let Some(node) = node.as_interpolated_x_string_node() {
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
        }
    }
}

#[cfg(test)]
mod tests;
