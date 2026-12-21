//! `Layout/DefEndAlignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `EndKeywordAlignment`,
//! `AlignmentCorrector.align_end`) needs no tokens. What it needs from the
//! Parser AST, reconstructed here in one pre-order walk:
//!
//! * `on_send` runs for every Parser `send` (not `csend`). `def_modifier`
//!   follows the first Parser argument of receiver-less sends down to a
//!   `def`/`defs`. The first link is the visited call itself (a call with a
//!   literal block is still a `send` inside Parser's `block`); deeper links
//!   must be sends themselves, so a call with a literal block (a `block`
//!   node) breaks the chain, and a `&blk`-only call has a `block_pass` as
//!   its first argument, which is not a `def`.
//! * `each_descendant(:any_def).first` is always the `def` the chain
//!   reaches: the chain runs through first arguments of receiver-less
//!   sends, which a pre-order walk visits before anything else.
//! * The outermost modifier's `on_send` runs first and `ignore_node`s the
//!   `def` (unless it is single-line), so inner modifiers and `on_def` skip
//!   it. `outermost_def_modifier` therefore always finds that same send,
//!   and a `def` checked by `on_def` never has one.
//!
//! No `Alignment` mixin code is needed beyond `align_end` (whose
//! `using_tabs?` is a plain config read) and `effective_column`.

use super::nodes::Kind;
use super::util::alignment_corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::LineIndex;
use ruby_prism::{CallNode, DefNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/DefEndAlignment";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    StartOfLine,
    Def,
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
    native: Some(&DefEndAlignment),
    notes: "Verified 0 diffs: spec corpus (10 offenses), corpus src+default own config (0), corpus src under start_of_line, def (23), Prism 3.4 start_of_line, Prism 3.4 def+tabs+extended SupportedStyles+Severity (23); adversarial (modifier chains, csend/receiver, endless, line continuation, blocks/_1/it, heredocs, directives, CRLF, BOM, multibyte, binary, tabs; Ruby 2.7/3.3/3.4/4.0); -a/-A identical on spec corpus, adversarial, discourse and rails. Bridge: EnforcedStyleAlignWith not in SupportedStylesAlignWith (upstream raises).",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct DefEndAlignment;

impl super::NativeCop for DefEndAlignment {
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
        let style = match cop_config.str("EnforcedStyleAlignWith") {
            Some("start_of_line") => Style::StartOfLine,
            Some("def") => Style::Def,
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyleAlignWith {:?}",
                    cop_config.get("EnforcedStyleAlignWith").map(|v| v.to_s())
                ));
            }
        };
        // `supported_styles` is only read to validate the style; a narrowed
        // `SupportedStylesAlignWith` would make upstream raise.
        let supported = cop_config.strings("SupportedStylesAlignWith");
        let name = match style {
            Style::StartOfLine => "start_of_line",
            Style::Def => "def",
        };
        if !supported.iter().any(|s| s == name) {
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
            ignored: HashSet::new(),
            offenses: Vec::new(),
        };
        let nodes = file.nodes();
        // The old walk's `visit_branch_node_enter`: only the nodes the
        // visitor entered (not the `=~` call of a `MatchWriteNode`, a
        // typed field).
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::DefNode]) {
            if !nodes.entered(id) {
                continue;
            }
            let node = nodes.node(id);
            if let Some(c) = node.as_call_node() {
                w.on_send(&c);
            } else if let Some(d) = node.as_def_node() {
                w.on_def(&d);
            }
        }
        w.offenses
    }
}

/// `def_modifier`: the `def` reached through first arguments of
/// receiver-less sends. `top` is the visited call (Parser's `send` even when
/// it has a literal block).
fn def_modifier<'pr>(call: &CallNode<'pr>, top: bool) -> Option<DefNode<'pr>> {
    if call.receiver().is_some() || call.is_safe_navigation() {
        return None;
    }
    if !top && call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    let first = call.arguments()?.arguments().iter().next()?;
    if let Some(d) = first.as_def_node() {
        return Some(d);
    }
    def_modifier(&first.as_call_node()?, false)
}

struct Walker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    /// Start offsets of the `def`s claimed by a modifier (`ignore_node`).
    ignored: HashSet<usize>,
    offenses: Vec<Offense>,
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

    fn on_send(&mut self, call: &CallNode<'_>) {
        let Some(def) = def_modifier(call, true) else {
            return;
        };
        let dl = def.location();
        let (ds, de) = (dl.start() as usize, dl.end() as usize);
        if self.line(ds) == self.line(de) {
            return;
        }
        let kw = def.def_keyword_loc();
        let kw = (kw.start() as usize, kw.end() as usize);
        let send_start = call.location().start() as usize;
        let line_start = (send_start, kw.1);
        self.check(&def, kw, Some(line_start), send_start);
        self.ignored.insert(ds);
    }

    fn on_def(&mut self, def: &DefNode<'_>) {
        let kw = def.def_keyword_loc();
        let kw = (kw.start() as usize, kw.end() as usize);
        self.check(def, kw, None, kw.0);
    }

    /// `check_end_kw_alignment`; `line_start` is the `start_of_line` range
    /// when there is a modifier (otherwise the style's range is the
    /// keyword), `modifier_at` where the outermost modifier begins.
    fn check(
        &mut self,
        def: &DefNode<'_>,
        kw: (usize, usize),
        line_start: Option<(usize, usize)>,
        modifier_at: usize,
    ) {
        if self.ignored.contains(&(def.location().start() as usize)) {
            return;
        }
        let Some(end) = def.end_keyword_loc() else {
            return;
        };
        let end = (end.start() as usize, end.end() as usize);
        let align = match (self.cfg.style, line_start) {
            (Style::StartOfLine, Some(r)) => r,
            _ => kw,
        };
        if self.line(align.0) == self.line(end.0)
            || self.effective_col(align.0) == self.effective_col(end.0)
        {
            return;
        }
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
        // `align_end` to the outermost modifier (`start_of_line`) or the
        // `def` itself, whose source range begins at its keyword.
        let column = match self.cfg.style {
            Style::StartOfLine => self.col(modifier_at),
            Style::Def => self.col(kw.0),
        };
        let indent = if self.cfg.tabs {
            vec![b'\t'; column]
        } else {
            vec![b' '; column]
        };
        let ls = self.idx.line_start(self.line(end.0));
        // `whitespace.source.strip.empty?` (`strip` also drops NULs).
        let blank = self.src[ls..end.0]
            .iter()
            .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0));
        let edit = if blank {
            Edit {
                begin: ls,
                end: end.0,
                replacement: indent.clone(),
                replacement_json: None,
            }
        } else {
            let mut r = vec![b'\n'];
            r.extend_from_slice(&indent);
            Edit {
                begin: end.0,
                end: end.0,
                replacement: r,
                replacement_json: None,
            }
        };
        // Replacing an empty prefix with nothing leaves the corrector empty,
        // which makes the offense `:unsupported` (not correctable).
        let empty = edit.begin == edit.end && edit.replacement.is_empty();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin: end.0,
            end: end.1,
            correctable: !empty,
            edits: if empty { vec![] } else { vec![edit] },
            corrector: alignment_corrector::corrector(self.src, |c| {
                alignment_corrector::align_end_into(c, self.src, ls, end.0, &indent)
            }),
            ..Offense::default()
        });
    }
}
