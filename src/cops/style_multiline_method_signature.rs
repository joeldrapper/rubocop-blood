//! `Style/MultilineMethodSignature`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a `def`/`defs` whose parameters are
//! parenthesized and whose closing parenthesis is on a later line than the
//! `def` keyword, unless a parameter spans lines or the collapsed signature
//! (`def` through `)`, every whitespace run squeezed to one space, starting
//! at the `def` keyword's column) would be longer than `Layout/LineLength`'s
//! `Max` (when that cop is enabled in the configuration).
//!
//! Parser's `args` children are Prism's parameters in source order; their
//! expression ranges agree (`mlhs` includes its parentheses, `optarg` its
//! default value). The correction makes upstream's calls in upstream's
//! order: when the `)` line starts with `)`, append that stripped line to
//! the joined parameters and remove the line whole (`range_by_whole_lines`
//! with its final newline); when the parameters (extended left over spaces,
//! tabs and then newlines) start below the `def` line, replace the text
//! between the keyword and `(` with a space and its stripped self; remove
//! the parameters; insert the joined parameters after `(`.

use crate::config::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/MultilineMethodSignature";

const MSG: &str = "Avoid multi-line method signatures.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineMethodSignature),
    notes: "Native offenses and autocorrect; 0 diffs on repos, spec suite, -a/-A (repos + mini corpus) and Layout/LineLength Max/Enabled configs (int, float, nil, false, disabled, pending).",
};

pub struct MultilineMethodSignature;

struct Configured {
    /// `max_line_length`: `nil` when `Layout/LineLength` is disabled.
    max_line_length: Option<f64>,
}

impl super::NativeCop for MultilineMethodSignature {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let mut max_line_length = None;
        if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            max_line_length = Some(match ll.get("Max") {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => 120.0,
                // Ruby compares an Integer width with an Integer or Float `Max`.
                Some(Value::Int(i)) => *i as f64,
                Some(Value::Float(f)) if f.is_finite() => *f,
                Some(other) => {
                    return Err(format!(
                        "unsupported Layout/LineLength Max {}",
                        other.inspect()
                    ));
                }
            });
        }
        Ok(Box::new(Configured { max_line_length }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            source: file.source,
            max_line_length: self.max_line_length,
            offenses: Vec::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor<'a> {
    source: &'a SourceFile,
    max_line_length: Option<f64>,
    offenses: Vec<Offense>,
}

/// Ruby's `String#strip` (whitespace and NUL at both ends).
fn ruby_strip(s: &str) -> &str {
    let ws = |c: char| matches!(c, '\0' | '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' ');
    s.trim_matches(ws)
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// The Parser `args` children of a def's parameters, in source order.
fn parameter_ranges(params: &ruby_prism::ParametersNode<'_>) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = Vec::new();
    out.extend(params.requireds().iter().map(|n| range(&n)));
    out.extend(params.optionals().iter().map(|n| range(&n)));
    if let Some(n) = params.rest() {
        out.push(range(&n));
    }
    out.extend(params.posts().iter().map(|n| range(&n)));
    out.extend(params.keywords().iter().map(|n| range(&n)));
    if let Some(n) = params.keyword_rest() {
        out.push(range(&n));
    }
    if let Some(n) = params.block() {
        let l = n.location();
        out.push((l.start() as usize, l.end() as usize));
    }
    out.sort();
    out
}

impl Visitor<'_> {
    fn line0(&self, byte: usize) -> usize {
        self.source.line_index().line_of(byte)
    }

    fn check(&mut self, node: &DefNode<'_>) {
        let Some(params) = node.parameters() else {
            return;
        };
        let args = parameter_ranges(&params);
        if args.is_empty() {
            return;
        }
        let (Some(lparen), Some(rparen)) = (node.lparen_loc(), node.rparen_loc()) else {
            return;
        };
        let (lp_b, lp_e) = (lparen.start() as usize, lparen.end() as usize);
        let (rp_b, rp_e) = (rparen.start() as usize, rparen.end() as usize);
        let loc = node.location();
        let (def_b, def_e) = (loc.start() as usize, loc.end() as usize);
        let opening_line = self.line0(def_b);
        let closing_line = self.line0(rp_e);
        if opening_line == closing_line {
            return;
        }
        if args.iter().any(|&(b, e)| self.line0(b) != self.line0(e)) {
            return;
        }
        if self.correction_exceeds_max_line_length(def_b, rp_e) {
            return;
        }
        let corrector = self.autocorrect(node, &args, (lp_b, lp_e), (rp_b, rp_e), opening_line);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: def_b,
            end: def_e,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    fn correction_exceeds_max_line_length(&self, def_b: usize, args_e: usize) -> bool {
        let Some(max) = self.max_line_length else {
            return false;
        };
        let column = self.source.line_index().line_col(def_b).1;
        let signature = self.source.text(def_b, args_e);
        // `gsub(/\s+/, ' ').length`
        let mut width = 0usize;
        let mut in_ws = false;
        for c in signature.chars() {
            let ws = matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r');
            if !(ws && in_ws) {
                width += 1;
            }
            in_ws = ws;
        }
        (column + width) as f64 > max
    }

    fn autocorrect(
        &self,
        node: &DefNode<'_>,
        args: &[(usize, usize)],
        lparen: (usize, usize),
        rparen: (usize, usize),
        opening_line: usize,
    ) -> Option<Corrector> {
        let raw = &self.source.raw;
        let mut corrector = Corrector::new(raw.len());
        let mut joined = args
            .iter()
            .map(|&(b, e)| self.source.text(b, e).into_owned())
            .collect::<Vec<_>>()
            .join(", ");
        let last_line0 = self.line0(rparen.1);
        let last_line_text = self.source.line_text(last_line0);
        let last_line_source = ruby_strip(&last_line_text);
        if last_line_source.starts_with(')') {
            joined.push_str(last_line_source);
            let (b, e) = self.whole_line_with_newline(self.line0(rparen.0));
            corrector.remove(b, e).ok()?;
        }
        // range_with_surrounding_space(arguments_range, side: :left)
        let mut begin = args[0].0;
        while begin > 0 && matches!(raw[begin - 1], b' ' | b'\t') {
            begin -= 1;
        }
        while begin > 0 && raw[begin - 1] == b'\n' {
            begin -= 1;
            // The CR of a CRLF is not a character of the buffer.
            if begin > 0 && raw[begin - 1] == b'\r' {
                begin -= 1;
            }
        }
        let end = args[args.len() - 1].1;
        if self.line0(begin) != opening_line {
            let kw_e = node.def_keyword_loc().end() as usize;
            let prefix = self.source.text(kw_e, lparen.0);
            let text = format!(" {}", ruby_strip(&prefix));
            corrector.replace(kw_e, lparen.0, text).ok()?;
        }
        corrector.remove(begin, end).ok()?;
        corrector.insert_after(lparen.0, lparen.1, joined).ok()?;
        Some(corrector)
    }

    /// `range_by_whole_lines(range, include_final_newline: true)` for a
    /// range on the 0-based line `line0`, in raw bytes: the line as
    /// `Buffer#source_line` has it, plus one buffer character.
    fn whole_line_with_newline(&self, line0: usize) -> (usize, usize) {
        let raw = &self.source.raw;
        let idx = self.source.line_index();
        let start = idx.line_start(line0);
        // The buffer turns CRLF into LF, so only the CR of the final CRLF
        // leaves the line; a lone CR stays in it.
        let end = if line0 + 1 < idx.line_count() {
            let mut e = idx.line_start(line0 + 1) - 1;
            if e > start && raw[e - 1] == b'\r' {
                e -= 1;
            }
            e
        } else {
            raw.len()
        };
        // One more character, clipped to the buffer.
        let next = if raw.get(end) == Some(&b'\r') && raw.get(end + 1) == Some(&b'\n') {
            end + 2
        } else {
            end + 1
        };
        (start, next.min(raw.len()))
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.check(node);
        ruby_prism::visit_def_node(self, node);
    }
}
