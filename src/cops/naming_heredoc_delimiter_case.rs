//! `Naming/HeredocDelimiterCase`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, `Heredoc` mixin) runs `on_heredoc` for every
//! `str`/`dstr`/`xstr` whose location is a `Parser::Source::Map::Heredoc`.
//! It flags `loc.heredoc_end` unless the stripped terminator already equals
//! its upcased (`uppercase`) or downcased (`lowercase`) form, or some line of
//! `loc.heredoc_body`, stripped, equals that corrected form. The corrector
//! replaces `loc.expression` (the opener, `<<~'sql'`) and `loc.heredoc_end`
//! with their case-mapped sources. Parser-vs-Prism mapping:
//!
//! * A heredoc `str`/`dstr`/`xstr` = a Prism StringNode,
//!   InterpolatedStringNode, XStringNode or InterpolatedXStringNode whose
//!   `opening_loc` starts with `<<`. The string parts inside a heredoc and
//!   the `dstr` Parser builds for adjacent-literal concatenation have no
//!   such opener, as they have no heredoc map in Parser.
//! * `loc.expression` = Prism's `opening_loc` (`<<-`, `<<~` or `<<`, quotes
//!   included).
//! * `loc.heredoc_end` = Prism's `closing_loc` without its line break: both
//!   start at the terminator line's start (leading whitespace included);
//!   Parser's range stops before the `\n` (and the `\r` of a CRLF, which its
//!   buffer drops).
//! * `loc.heredoc_body` = whole lines from the first body line to the
//!   terminator line. Prism's first part (or a StringNode's `content_loc`)
//!   lies on the first body line, though in a squiggly heredoc it can start
//!   after the dedented whitespace, so the body starts at that line's start;
//!   it ends where `closing_loc` starts. A nested heredoc's lines belong to
//!   the outer body, in both ASTs.
//! * `String#upcase`/`#downcase` are full Unicode case mappings applied char
//!   by char (Ruby has no final-sigma rule, so `char::to_lowercase`, not
//!   `str::to_lowercase`) on the UTF-8 text Parser's buffer holds (a
//!   Latin-1 or Shift_JIS file is transcoded, and upstream writes the
//!   corrected file back as UTF-8, which the runner reproduces). A binary
//!   (`# encoding: binary`) buffer keeps its raw bytes, and Ruby maps only
//!   their ASCII letters, so that case works on raw bytes. `String#strip`
//!   drops `\0` and `\s` at both ends.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Naming/HeredocDelimiterCase";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HeredocDelimiterCase),
    notes: "0 diffs: spec corpus; rails, mastodon, discourse, sinatra, rubocop-rspec with own and default config; EnforcedStyle lowercase on the default repos (10341 offenses); edge cases (nested, CRLF, xstr, Unicode case mapping, body-line match, binary/Latin-1/Shift_JIS/UTF-8 sources, both styles, report and -A); autocorrect -a/-A on rails, mastodon, discourse and -A on the rubocop spec suite",
};

pub struct HeredocDelimiterCase;

pub struct Cfg {
    uppercase: bool,
}

impl super::NativeCop for HeredocDelimiterCase {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`: leave that (and any other style) to the bridge.
        let style = cop_config.get("EnforcedStyle").map(|v| v.to_s());
        let supported = cop_config.strings("SupportedStyles");
        let uppercase = match style.as_deref() {
            Some(s @ ("uppercase" | "lowercase")) if supported.iter().any(|x| x == s) => {
                s == "uppercase"
            }
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Cfg { uppercase }))
    }

    // 0 diffs on difftest -a/-A (rails, mastodon, discourse), -A on the
    // rubocop spec suite, and the binary/Latin-1/Shift_JIS/UTF-8 edge files.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: file.source,
            offenses: vec![],
        };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    src: &'a SourceFile,
    offenses: Vec<Offense>,
}

/// Ruby's `String#strip`: `\0` and whitespace off both ends (all ASCII,
/// so the same on UTF-8 text and on a binary buffer's bytes).
fn ruby_strip(s: &[u8]) -> &[u8] {
    let ws = |b: &u8| matches!(b, b'\0' | b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r');
    let start = s.iter().position(|b| !ws(b)).unwrap_or(s.len());
    let end = s.iter().rposition(|b| !ws(b)).map_or(start, |e| e + 1);
    &s[start..end]
}

impl Walker<'_> {
    /// `Range#source` as bytes: the raw bytes of a binary (ASCII-8BIT)
    /// buffer, which Parser keeps as is, else the UTF-8 text Parser's buffer
    /// holds (transcoded, CRLF as LF).
    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        if self.src.encoding().is_binary() {
            self.src.raw[begin..end].to_vec()
        } else {
            self.src.text(begin, end).into_owned().into_bytes()
        }
    }

    /// `correct_delimiters`: `upcase` or `downcase`. On an ASCII-8BIT
    /// string Ruby maps only ASCII letters and keeps every other byte; on
    /// UTF-8 it applies the full Unicode mapping char by char.
    fn correct(&self, s: &[u8]) -> Vec<u8> {
        if self.src.encoding().is_binary() {
            return s
                .iter()
                .map(|b| {
                    if self.cfg.uppercase {
                        b.to_ascii_uppercase()
                    } else {
                        b.to_ascii_lowercase()
                    }
                })
                .collect();
        }
        let text = String::from_utf8_lossy(s);
        let mut out = String::with_capacity(s.len());
        for c in text.chars() {
            if self.cfg.uppercase {
                out.extend(c.to_uppercase());
            } else {
                out.extend(c.to_lowercase());
            }
        }
        out.into_bytes()
    }

    /// `on_heredoc` for a heredoc with opener `opening`, terminator line
    /// `closing` and first body byte `body_first`.
    fn on_heredoc(
        &mut self,
        opening: Location<'_>,
        closing: Option<Location<'_>>,
        body_first: usize,
    ) {
        let Some(closing) = closing else { return };
        let raw = &self.src.raw;
        let end_begin = closing.start() as usize;
        let mut end_end = closing.end() as usize;
        if end_end > end_begin && raw[end_end - 1] == b'\n' {
            end_end -= 1;
            if end_end > end_begin && raw[end_end - 1] == b'\r' {
                end_end -= 1;
            }
        }
        let end_source = self.source(end_begin, end_end);
        let delimiter = ruby_strip(&end_source);
        let corrected = self.correct(delimiter);
        if delimiter == corrected.as_slice() {
            return;
        }
        let body_begin = super::util::line_start_of(self.src, body_first.min(end_begin));
        let body = self.source(body_begin, end_begin);
        if body
            .split_inclusive(|&b| b == b'\n')
            .any(|line| ruby_strip(line) == corrected.as_slice())
        {
            return;
        }
        let (open_begin, open_end) = (opening.start() as usize, opening.end() as usize);
        let edits = vec![
            Edit {
                begin: open_begin,
                end: open_end,
                replacement: self.correct(&self.source(open_begin, open_end)),
                replacement_json: None,
            },
            Edit {
                begin: end_begin,
                end: end_end,
                replacement: self.correct(&end_source),
                replacement_json: None,
            },
        ];
        let message = format!(
            "Use {} heredoc delimiters.",
            if self.cfg.uppercase {
                "uppercase"
            } else {
                "lowercase"
            }
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            end_begin,
            end_end,
            Some(edits),
        ));
    }
}

fn heredoc_opening(opening: Option<Location<'_>>) -> Option<Location<'_>> {
    opening.filter(|o| o.as_slice().starts_with(b"<<"))
}

/// Where the first of `parts` starts (the closing's start when there are
/// none, i.e. an empty body).
fn first_part_start(parts: ruby_prism::NodeList<'_>, closing: &Option<Location<'_>>) -> usize {
    parts
        .iter()
        .next()
        .map(|p: Node<'_>| p.location().start() as usize)
        .or_else(|| closing.as_ref().map(|c| c.start() as usize))
        .unwrap_or(0)
}

impl Walker<'_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[
            Kind::StringNode,
            Kind::XStringNode,
            Kind::InterpolatedStringNode,
            Kind::InterpolatedXStringNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::StringNode => self.at_string(&node.as_string_node().unwrap()),
                Kind::XStringNode => self.at_x_string(&node.as_x_string_node().unwrap()),
                Kind::InterpolatedStringNode => {
                    self.at_interpolated_string(&node.as_interpolated_string_node().unwrap())
                }
                Kind::InterpolatedXStringNode => {
                    self.at_interpolated_x_string(&node.as_interpolated_x_string_node().unwrap())
                }
                _ => unreachable!(),
            }
        }
    }

    fn at_string(&mut self, node: &ruby_prism::StringNode<'_>) {
        if let Some(opening) = heredoc_opening(node.opening_loc()) {
            self.on_heredoc(
                opening,
                node.closing_loc(),
                node.content_loc().start() as usize,
            );
        }
    }

    fn at_x_string(&mut self, node: &ruby_prism::XStringNode<'_>) {
        if let Some(opening) = heredoc_opening(Some(node.opening_loc())) {
            self.on_heredoc(
                opening,
                Some(node.closing_loc()),
                node.content_loc().start() as usize,
            );
        }
    }

    fn at_interpolated_string(&mut self, node: &ruby_prism::InterpolatedStringNode<'_>) {
        if let Some(opening) = heredoc_opening(node.opening_loc()) {
            let closing = node.closing_loc();
            let first = first_part_start(node.parts(), &closing);
            self.on_heredoc(opening, closing, first);
        }
    }

    fn at_interpolated_x_string(&mut self, node: &ruby_prism::InterpolatedXStringNode<'_>) {
        if let Some(opening) = heredoc_opening(Some(node.opening_loc())) {
            let closing = Some(node.closing_loc());
            let first = first_part_start(node.parts(), &closing);
            self.on_heredoc(opening, closing, first);
        }
    }
}
