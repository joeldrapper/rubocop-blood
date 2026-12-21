//! `Layout/BeginEndAlignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `EndKeywordAlignment`,
//! `AlignmentCorrector.align_end`) needs no tokens. `on_kwbegin` runs for
//! every explicit `begin ... end` (Prism's `BeginNode` with a `begin`
//! keyword; the implicit `begin` of a `def`/block body with `rescue` has
//! none and is not a Parser `kwbegin`). The cop never calls `ignore_node`,
//! so `ignored_node?` is always false.
//!
//! The `start_of_line` range follows `layout_end_alignment.rs` (private
//! there); the correction is `alignment_corrector::align_end_into`, as in
//! `Layout/EndAlignment` and `Layout/DefEndAlignment`, built as a
//! [`crate::corrector::Corrector`] because the non-blank case is an
//! `insert_after` on the whole whitespace range.

use super::nodes::Kind;
use super::util::alignment_corrector;
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::LineIndex;
use ruby_prism::BeginNode;

pub const COP_NAME: &str = "Layout/BeginEndAlignment";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    StartOfLine,
    Begin,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    style: Style,
    /// `Layout/IndentationStyle: tabs`: `align_end` indents with one tab
    /// per column.
    tabs: bool,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BeginEndAlignment),
    notes: "0 diffs incl. edits, plain/-a/-A: spec corpus g01-g04 and 4 edge configs at Ruby 2.7, 3.3 and 3.4 (Prism), all 10 corpus variants; native autocorrect",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BeginEndAlignment;

impl super::NativeCop for BeginEndAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let (style, name) = match cop_config.str("EnforcedStyleAlignWith") {
            Some("start_of_line") => (Style::StartOfLine, "start_of_line"),
            Some("begin") => (Style::Begin, "begin"),
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyleAlignWith {:?}",
                    cop_config.get("EnforcedStyleAlignWith").map(|v| v.to_s())
                ));
            }
        };
        // `style` raises unless the style is in `SupportedStylesAlignWith`.
        if !cop_config
            .strings("SupportedStylesAlignWith")
            .iter()
            .any(|s| s == name)
        {
            return Err(format!("EnforcedStyleAlignWith {name} not supported"));
        }
        let tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings { style, tabs }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            src: &file.source.raw,
            idx: file.source.line_index(),
            cfg: self,
            offenses: Vec::new(),
        };
        let nodes = file.nodes();
        // The old walk saw `BeginNode`s in `visit_branch_node_enter`.
        for (id, node) in nodes.of(Kind::BeginNode) {
            if nodes.entered(id) {
                w.on_kwbegin(&node.as_begin_node().unwrap());
            }
        }
        w.offenses
    }
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    offenses: Vec<Offense>,
}

/// Ruby's `\s`.
fn ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

impl<'a> Walker<'a> {
    fn line(&self, byte: usize) -> usize {
        self.idx.line_of(byte)
    }

    fn col(&self, byte: usize) -> usize {
        self.idx.line_col(byte).1
    }

    /// `effective_column`: a BOM does not count on line 1.
    fn effective_col(&self, byte: usize) -> usize {
        let c = self.col(byte);
        if self.line(byte) == 0 && self.src.starts_with(b"\xEF\xBB\xBF") {
            c.wrapping_sub(1)
        } else {
            c
        }
    }

    /// `start_line_range`: the line `at` is on, from its first `\S` to
    /// where its trailing `\s*` begins.
    fn start_line_range(&self, at: usize) -> (usize, usize) {
        let ls = self.idx.line_start(self.line(at));
        let mut le = ls;
        while le < self.src.len() && self.src[le] != b'\n' {
            le += 1;
        }
        let mut b = ls;
        while b < le && ws(self.src[b]) {
            b += 1;
        }
        let mut e = le;
        while e > b && ws(self.src[e - 1]) {
            e -= 1;
        }
        (b, e)
    }

    fn on_kwbegin(&mut self, node: &BeginNode<'_>) {
        let Some(kw) = node.begin_keyword_loc() else {
            return;
        };
        let Some(end) = node.end_keyword_loc() else {
            return;
        };
        let kw = (kw.start() as usize, kw.end() as usize);
        let end = (end.start() as usize, end.end() as usize);
        // The node's source range begins at its `begin` keyword.
        let align = match self.cfg.style {
            Style::Begin => kw,
            Style::StartOfLine => self.start_line_range(kw.0),
        };
        if self.line(align.0) == self.line(end.0)
            || self.effective_col(align.0) == self.effective_col(end.0)
        {
            return;
        }
        // `format(MSG, ...)` of the range's source: a binary source's
        // non-ASCII bytes make it a formatted binary string.
        let source = self.source.quote(align.0, align.1);
        let message_state = source.state(State::FORMATTED_BINARY);
        let message = format!(
            "`end` at {}, {} is not aligned with `{}` at {}, {}.",
            self.line(end.0) + 1,
            self.col(end.0),
            source.text,
            self.line(align.0) + 1,
            self.col(align.0),
        );
        // `align_end` to the node (its `begin` keyword's column) or the
        // start-of-line range: `align.0` either way.
        let column = self.col(align.0);
        let indent = if self.cfg.tabs {
            vec![b'\t'; column]
        } else {
            vec![b' '; column]
        };
        let ls = self.idx.line_start(self.line(end.0));
        let corrector = alignment_corrector::corrector(self.src, |c| {
            alignment_corrector::align_end_into(c, self.src, ls, end.0, &indent)
        });
        // An empty corrector (replacing an empty prefix with nothing) makes
        // the offense `:unsupported`.
        let corrector = corrector.filter(|c| !c.is_empty());
        let correctable = corrector.is_some();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: end.0,
            end: end.1,
            correctable,
            corrector,
            ..Offense::default()
        });
    }
}
