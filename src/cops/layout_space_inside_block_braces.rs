//! `Layout/SpaceInsideBlockBraces` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream's `on_block`/`on_numblock`/`on_itblock` are Prism's `BlockNode`
//! of a `CallNode`, `SuperNode` or `ForwardingSuperNode` (Parser's block
//! range starts where that call starts) and `LambdaNode` (`-> {}` is a
//! Parser `block` of a `lambda` send). `node.arguments.loc.begin` for a
//! `block` is the `opening_loc` of Prism's `BlockParametersNode` (`|` or
//! `(`); a numbered or `it` block has none, in both ASTs.
//!
//! `single_line?`/`multiline?` are `BlockNode`'s: whether the braces share a
//! line (not the whole node, whose call may span lines).
//!
//! Positions are measured on the buffer's source, in which CRLF is LF:
//! `range_with_surrounding_space` (spaces and tabs, then newlines, never
//! spaces after a newline) steps over a CRLF as one newline, and `inner`'s
//! last line is taken from the CRLF-normalised text. Upstream's quirks are
//! kept: `inner_last_space_count` counts every space of the last non-empty
//! line of `inner` (`split("\n")` drops trailing empty lines), not its
//! indentation, and a "Space between { and | detected." correction removes
//! whatever lies between the brace and the pipe, comments included.
//!
//! Upstream includes `SurroundingSpace` but uses none of its methods (its
//! `space`/`no_space`/`offense` are its own), so the shared mixin is not
//! needed here.

use super::FileContext;
use super::util::{begins_its_line, byte_at_char, column, is_space};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::cell::OnceCell;
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideBlockBraces),
    status: super::Status::Verified,
    notes: "Blocks of calls, `super` and lambdas; `single_line?` is the braces' (`BlockNode`). \
            Measured on the CRLF-normalised buffer source. Upstream's `SurroundingSpace` \
            include is unused, so the shared mixin is not needed.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideBlockBraces";

/// The native-cop hook.
pub struct SpaceInsideBlockBraces;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    /// `EnforcedStyle: no_space` (otherwise `space`).
    pub no_space_style: bool,
    /// `EnforcedStyleForEmptyBraces: space` (otherwise `no_space`).
    pub empty_space: bool,
    /// `SpaceBeforeBlockParameters`, truthy.
    pub space_before_params: bool,
}

impl super::NativeCop for SpaceInsideBlockBraces {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` and `style_for_empty_braces`
        // raise on anything else (lazily; the bridge reproduces that).
        let style = cop_config.str("EnforcedStyle");
        let no_space_style = match style {
            Some("space") => false,
            Some("no_space") => true,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| Some(s.as_str()) == style)
        {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        let empty_space = match cop_config.str("EnforcedStyleForEmptyBraces") {
            Some("space") => true,
            Some("no_space") => false,
            _ => return Err("unknown EnforcedStyleForEmptyBraces".into()),
        };
        Ok(Box::new(Cfg {
            no_space_style,
            empty_space,
            space_before_params: cop_config
                .get("SpaceBeforeBlockParameters")
                .is_some_and(Value::truthy),
        }))
    }

    /// difftest `-a`/`-A` (rubocop specs, sinatra, rubocop-rspec): 0 diffs.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut v = Checker {
        file,
        cfg,
        src: &file.source.raw,
        comment_starts: OnceCell::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    let nodes = file.nodes();
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::CallNode,
        super::nodes::Kind::SuperNode,
        super::nodes::Kind::ForwardingSuperNode,
        super::nodes::Kind::LambdaNode,
    ]) {
        v.on_node(nodes.node(id));
    }
    v.offenses
}

const MSG_SPACE_MISSING_EMPTY: &str = "Space missing inside empty braces.";
const MSG_SPACE_EMPTY: &str = "Space inside empty braces detected.";
const MSG_PIPE_MISSING: &str = "Space between { and | missing.";
const MSG_PIPE_DETECTED: &str = "Space between { and | detected.";
const MSG_LEFT_MISSING: &str = "Space missing inside {.";
const MSG_LEFT_DETECTED: &str = "Space inside { detected.";
const MSG_RIGHT_MISSING: &str = "Space missing inside }.";
const MSG_RIGHT_DETECTED: &str = "Space inside } detected.";

/// A Parser block as `on_block` sees it.
struct Block {
    /// `node.source_range.begin_pos` (the call's or the lambda's).
    begin: usize,
    /// `node.loc.begin` / `node.loc.end`.
    lb: (usize, usize),
    rb: (usize, usize),
    body_nil: bool,
    /// `node.arguments.loc.begin` for a `block` (`|`, `(` or none).
    args_delimiter: Option<(usize, usize)>,
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    src: &'a [u8],
    comment_starts: OnceCell<HashSet<usize>>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Removes the CR of every CRLF (`buffer.source`).
fn normalize(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    for (i, &b) in raw.iter().enumerate() {
        if b == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            continue;
        }
        out.push(b);
    }
    out
}

/// `inner.split("\n").last.count(' ')`.
fn inner_last_space_count(inner: &[u8]) -> isize {
    let mut lines: Vec<&[u8]> = inner.split(|&b| b == b'\n').collect();
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    lines
        .last()
        .map_or(0, |l| l.iter().filter(|&&b| b == b' ').count()) as isize
}

/// `inner[/[^\n]*\z/].match?(/\A\s*\]\z/)`.
fn closing_bracket_on_own_line(inner: &[u8]) -> bool {
    let last = match inner.iter().rposition(|&b| b == b'\n') {
        Some(i) => &inner[i + 1..],
        None => inner,
    };
    last.last() == Some(&b']') && last[..last.len() - 1].iter().all(|&b| is_space(b))
}

impl Checker<'_, '_> {
    fn on_block(&mut self, b: &Block) {
        // node.keywords?
        if &self.src[b.lb.0..b.lb.1] == b"do" {
            return;
        }
        let idx = self.file.source.line_index();
        // `BlockNode#multiline?`: the braces are on different lines.
        let multiline = idx.line_of(b.lb.0) != idx.line_of(b.rb.0);
        if b.body_nil && multiline {
            return;
        }
        self.check_inside(b, multiline);
    }

    fn check_inside(&mut self, b: &Block, multiline: bool) {
        let (lb, rb) = (b.lb, b.rb);
        if lb.1 == rb.0 {
            if !self.cfg.empty_space {
                return;
            }
            self.offense(lb.0, rb.1, MSG_SPACE_MISSING_EMPTY);
            return;
        }
        let inner = normalize(&self.src[lb.1..rb.0]);
        if inner.iter().any(|&c| !is_space(c)) {
            self.braces_with_contents_inside(b, &inner, !multiline);
        } else if !self.cfg.empty_space {
            self.offense(lb.1, rb.0, MSG_SPACE_EMPTY);
        }
    }

    fn braces_with_contents_inside(&mut self, b: &Block, inner: &[u8], single_line: bool) {
        self.check_left_brace(inner, b.lb, b.args_delimiter);
        self.check_right_brace(b, inner, single_line);
    }

    fn check_left_brace(&mut self, inner: &[u8], lb: (usize, usize), args: Option<(usize, usize)>) {
        if !is_space(inner[0]) {
            self.no_space_inside_left_brace(lb, args);
        } else {
            self.space_inside_left_brace(lb, args);
        }
    }

    fn check_right_brace(&mut self, b: &Block, inner: &[u8], single_line: bool) {
        let (lb, rb) = (b.lb, b.rb);
        if single_line && !is_space(*inner.last().unwrap()) {
            self.no_space(rb.0 as isize, rb.1 as isize, MSG_RIGHT_MISSING);
            return;
        }
        let source = self.file.source;
        let col = column(source, b.begin) as isize;
        let idx = source.line_index();
        let multiline_block = idx.line_of(lb.0) != idx.line_of(rb.0);
        if multiline_block && self.aligned_braces(inner, rb, col, lb) {
            return;
        }
        self.space_inside_right_brace(inner, rb, col);
    }

    fn aligned_braces(
        &self,
        inner: &[u8],
        rb: (usize, usize),
        col: isize,
        lb: (usize, usize),
    ) -> bool {
        let source = self.file.source;
        col == column(source, rb.0) as isize
            || col == inner_last_space_count(inner)
            || (begins_its_line(source, rb.0) && {
                // left_brace.source_line[/\A\s*/].length
                let start = super::util::line_start_of(source, lb.0);
                let indent = self.src[start..]
                    .iter()
                    .take_while(|&&c| c != b'\n' && is_space(c))
                    .count();
                column(source, rb.0) == indent
            })
    }

    fn no_space_inside_left_brace(&mut self, lb: (usize, usize), args: Option<(usize, usize)>) {
        if let Some(args) = self.pipe(args) {
            if lb.1 == args.0 && self.cfg.space_before_params {
                self.offense(lb.0, args.1, MSG_PIPE_MISSING);
            }
        } else {
            // One character after the brace.
            let source = self.file.source;
            let next = byte_at_char(source, source.line_index().char_offset(lb.1) + 1);
            self.no_space(lb.1 as isize, next as isize, MSG_LEFT_MISSING);
        }
    }

    fn space_inside_left_brace(&mut self, lb: (usize, usize), args: Option<(usize, usize)>) {
        if let Some(args) = self.pipe(args) {
            if !self.cfg.space_before_params {
                self.offense(lb.1, args.0, MSG_PIPE_DETECTED);
            }
        } else {
            self.space_after_left_brace(lb);
        }
    }

    fn pipe(&self, args: Option<(usize, usize)>) -> Option<(usize, usize)> {
        args.filter(|a| &self.src[a.0..a.1] == b"|")
    }

    fn space_after_left_brace(&mut self, lb: (usize, usize)) {
        // range_with_surrounding_space(left_brace, side: :right)
        let src = self.src;
        let mut end = lb.1;
        while end < src.len() && matches!(src[end], b' ' | b'\t') {
            end += 1;
        }
        let mut newline = false;
        loop {
            if src.get(end) == Some(&b'\n') {
                end += 1;
            } else if src.get(end) == Some(&b'\r') && src.get(end + 1) == Some(&b'\n') {
                end += 2;
            } else {
                break;
            }
            newline = true;
        }
        if newline || self.comment_at(end) {
            return;
        }
        self.space(lb.1 as isize, end as isize, MSG_LEFT_DETECTED);
    }

    fn comment_at(&self, pos: usize) -> bool {
        self.comment_starts
            .get_or_init(|| {
                self.file
                    .parse
                    .comments()
                    .map(|c| c.location().start() as usize)
                    .collect()
            })
            .contains(&pos)
    }

    fn space_inside_right_brace(&mut self, inner: &[u8], rb: (usize, usize), col: isize) {
        // range_with_surrounding_space(right_brace, side: :left)
        let src = self.src;
        let mut begin = rb.0;
        while begin > 0 && matches!(src[begin - 1], b' ' | b'\t') {
            begin -= 1;
        }
        let mut newline = false;
        while begin > 0 && src[begin - 1] == b'\n' {
            begin -= 1;
            if begin > 0 && src[begin - 1] == b'\r' {
                begin -= 1;
            }
            newline = true;
        }
        let mut begin_pos = begin as isize;
        let mut end_pos = rb.0 as isize;
        if newline {
            begin_pos = end_pos - (column(self.file.source, rb.0) as isize - col);
        }
        if closing_bracket_on_own_line(inner) {
            end_pos -= 1;
            begin_pos = end_pos - (inner_last_space_count(inner) - col);
        }
        self.space(begin_pos, end_pos, MSG_RIGHT_DETECTED);
    }

    fn no_space(&mut self, begin: isize, end: isize, msg: &str) {
        if !self.cfg.no_space_style {
            self.offense_at(begin, end, msg);
        }
    }

    fn space(&mut self, begin: isize, end: isize, msg: &str) {
        if self.cfg.no_space_style {
            self.offense_at(begin, end, msg);
        }
    }

    fn offense_at(&mut self, begin: isize, end: isize, msg: &str) {
        if begin >= end {
            return;
        }
        self.offense(begin as usize, end as usize, msg);
    }

    fn offense(&mut self, begin: usize, end: usize, msg: &str) {
        if begin >= end || !self.seen.insert((begin, end)) {
            return;
        }
        let text = normalize(&self.src[begin..end]);
        let mut c = Corrector::new(self.src.len());
        let res = if text.iter().any(|&b| is_space(b)) {
            c.remove(begin, end)
        } else if text == b"{}" {
            c.replace(begin, end, "{ }")
        } else if text == b"{|" {
            c.replace(begin, end, "{ |")
        } else {
            c.insert_before(begin, end, " ")
        };
        // A single action on an empty corrector cannot clobber.
        debug_assert!(res.is_ok());
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }

    fn block_node(&mut self, call_begin: usize, block: Option<Node<'_>>) {
        let Some(block) = block.and_then(|b| b.as_block_node()) else {
            return;
        };
        self.on_block(&Block {
            begin: call_begin,
            lb: range(&block.opening_loc()),
            rb: range(&block.closing_loc()),
            body_nil: block.body().is_none(),
            args_delimiter: args_delimiter(block.parameters()),
        });
    }
}

/// `node.arguments.loc.begin if node.block_type?`.
fn args_delimiter(params: Option<Node<'_>>) -> Option<(usize, usize)> {
    params?
        .as_block_parameters_node()?
        .opening_loc()
        .map(|l| range(&l))
}

impl Checker<'_, '_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let node = &node;
            let b = node.location().start() as usize;
            self.block_node(b, node.block());
        } else if let Some(node) = node.as_super_node() {
            let node = &node;
            let b = node.location().start() as usize;
            self.block_node(b, node.block());
        } else if let Some(node) = node.as_forwarding_super_node() {
            let node = &node;
            let b = node.location().start() as usize;
            self.block_node(b, node.block().map(|b| b.as_node()));
        } else if let Some(node) = node.as_lambda_node() {
            let node = &node;
            self.on_block(&Block {
                begin: node.location().start() as usize,
                lb: range(&node.opening_loc()),
                rb: range(&node.closing_loc()),
                body_nil: node.body().is_none(),
                args_delimiter: args_delimiter(node.parameters()),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{closing_bracket_on_own_line, inner_last_space_count};

    #[test]
    fn inner_helpers() {
        assert_eq!(inner_last_space_count(b" a b \n  c d\n\n"), 3);
        assert_eq!(inner_last_space_count(b"x"), 0);
        assert!(closing_bracket_on_own_line(b"\n  [\n  ]"));
        assert!(!closing_bracket_on_own_line(b"\n  [\n  ] "));
    }
}
