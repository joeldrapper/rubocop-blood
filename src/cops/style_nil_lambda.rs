//! `Style/NilLambda`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_block` (plain `block`
//! nodes only: no `numblock`/`itblock`), on blocks that are
//! `lambda_or_proc?`:
//!
//! * `lambda?` is `BlockNode#lambda?`: the block's call is named `lambda`,
//!   whatever its receiver, `&.` or arguments, or a stabby lambda (Prism's
//!   `LambdaNode`);
//! * `proc?`: `(block (send nil? :proc) ...)` or `(block (send
//!   #global_const?(:Proc) :new) ...)`: no arguments, no `&.`.
//!
//! The body must be exactly `nil`, or `return nil` / `next nil` /
//! `break nil` (one `nil` argument; `return(nil)` is a `begin` in Parser),
//! and a `return` is only reported in a lambda. In Prism the body is a
//! `StatementsNode` with one statement (a `BeginNode` body is Parser's
//! `rescue`/`ensure`). The offense is the whole block; the message names a
//! lambda or a proc by `BlockNode#lambda?`.
//!
//! The correction (only `replace`/`remove`, so `edits`):
//! * a block whose opening and closing are on one line: the body with the
//!   surrounding space (`range_with_surrounding_space`) becomes `''` for
//!   braces, `' '` for `do`/`end`;
//! * a body alone on its lines: those whole lines, with the final newline;
//! * otherwise the body with the spaces on its right (when it begins its
//!   line) or on its left, without newlines.

use super::nodes::{Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, LambdaNode, Location, Node};

pub const COP_NAME: &str = "Style/NilLambda";
pub const COP: super::Cop = super::Cop {
    native: Some(&NilLambda),
    status: super::Status::Verified,
    notes: "zero diffs (offenses and -a/-A): spec corpus, 5 repos src/default, rubocop spec suite (--only) and its mini corpus; no options; edge cases at 2.7 (Parser) and 3.4 (Prism): lambda/stabby/proc/Proc.new/::Proc.new with receivers, &., arguments, numblock/it blocks, return/next/break nil, rescue/ensure bodies, kwbegin, nesting, interpolation, heredocs, comments, directives, CRLF, BOM, Latin-1, Shift_JIS, binary, __END__, no final newline",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NilLambda;

impl super::NativeCop for NilLambda {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes())
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut finder = Finder {
        source,
        offenses: vec![],
    };
    finder.walk(nodes);
    finder.offenses
}

struct Finder<'s> {
    source: &'s SourceFile,
    offenses: Vec<Offense>,
}

/// `proc?` on the block's `send`: `proc` or `Proc.new`/`::Proc.new`,
/// without arguments or `&.`.
fn is_proc_send(call: &CallNode<'_>) -> bool {
    if call.arguments().is_some() || call.is_safe_navigation() {
        return false;
    }
    let name = call.name().as_slice();
    match call.receiver() {
        None => name == b"proc",
        Some(r) => name == b"new" && super::util::is_global_const(&r, &[b"Proc"]),
    }
}

/// What `nil_return?` matched: whether the body is a `return`.
enum NilReturn {
    Nil,
    Return,
    Jump,
}

/// `nil_return?` on the Parser body: `{ ({return next break} nil) (nil) }`.
fn nil_return(body: Option<Node<'_>>) -> Option<(NilReturn, Location<'_>)> {
    let stmts = body?.as_statements_node()?.body();
    if stmts.len() != 1 {
        return None;
    }
    let stmt = stmts.iter().next()?;
    let lone_nil = |args: Option<ruby_prism::ArgumentsNode<'_>>| {
        args.is_some_and(|a| {
            let a = a.arguments();
            a.len() == 1 && a.iter().next().is_some_and(|n| n.as_nil_node().is_some())
        })
    };
    let kind = if stmt.as_nil_node().is_some() {
        NilReturn::Nil
    } else if let Some(r) = stmt.as_return_node() {
        if !lone_nil(r.arguments()) {
            return None;
        }
        NilReturn::Return
    } else if let Some(n) = stmt.as_next_node() {
        if !lone_nil(n.arguments()) {
            return None;
        }
        NilReturn::Jump
    } else {
        let b = stmt.as_break_node()?;
        if !lone_nil(b.arguments()) {
            return None;
        }
        NilReturn::Jump
    };
    Some((kind, stmt.location()))
}

impl Finder<'_> {
    /// `on_block` for a `lambda_or_proc?` block. `opening`/`closing` are
    /// `loc.begin`/`loc.end`, `(begin, end)` the block's range.
    fn check_block(
        &mut self,
        lambda: bool,
        body: Option<Node<'_>>,
        opening: &Location<'_>,
        closing: &Location<'_>,
        begin: usize,
        end: usize,
    ) {
        let Some((kind, body)) = nil_return(body) else {
            return;
        };
        if matches!(kind, NilReturn::Return) && !lambda {
            return;
        }
        let message = format!(
            "Use an empty {} instead of always returning nil.",
            if lambda { "lambda" } else { "proc" }
        );
        let edit = self.correction(opening, closing, &body);
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    fn correction(
        &self,
        opening: &Location<'_>,
        closing: &Location<'_>,
        body: &Location<'_>,
    ) -> Edit {
        let src = &self.source.raw;
        let (b, e) = (body.start() as usize, body.end() as usize);
        let idx = self.source.line_index();
        let single_line =
            idx.line_of(opening.start() as usize) == idx.line_of(closing.start() as usize);
        if single_line {
            let braces = closing.as_slice() == b"}";
            let (start, stop) = surrounding_space(src, b, e, true, true, true);
            return Edit {
                begin: start,
                end: stop,
                replacement: if braces { vec![] } else { b" ".to_vec() },
                replacement_json: None,
            };
        }
        if own_lines(self.source, b, e) {
            return super::util::whole_lines_removal(src, b, e);
        }
        let right = super::util::begins_its_line(self.source, b);
        let (start, stop) = surrounding_space(src, b, e, !right, right, false);
        Edit {
            begin: start,
            end: stop,
            replacement: vec![],
            replacement_json: None,
        }
    }
}

/// `range_with_surrounding_space` (no continuations, no `\s` whitespace):
/// spaces and tabs, then newlines when `newlines`, on the chosen sides.
fn surrounding_space(
    src: &[u8],
    begin: usize,
    end: usize,
    left: bool,
    right: bool,
    newlines: bool,
) -> (usize, usize) {
    let mut start = begin;
    if left {
        while start > 0 && matches!(src[start - 1], b' ' | b'\t') {
            start -= 1;
        }
        if newlines {
            loop {
                if start > 0 && src[start - 1] == b'\n' {
                    start -= 1;
                    // Parser's buffer has no `\r` before the `\n`.
                    if start > 0 && src[start - 1] == b'\r' {
                        start -= 1;
                    }
                } else {
                    break;
                }
            }
        }
    }
    let mut stop = end;
    if right {
        while stop < src.len() && matches!(src[stop], b' ' | b'\t') {
            stop += 1;
        }
        if newlines {
            loop {
                if stop < src.len() && src[stop] == b'\n' {
                    stop += 1;
                } else if stop + 1 < src.len() && src[stop] == b'\r' && src[stop + 1] == b'\n' {
                    stop += 2;
                } else {
                    break;
                }
            }
        }
    }
    (start, stop)
}

/// `own_lines?`: the body's whole lines, `strip`ped, are just the body.
fn own_lines(source: &SourceFile, begin: usize, end: usize) -> bool {
    let src = &source.raw;
    let start = super::util::line_start_of(source, begin);
    let stop = super::util::line_end_of(src, end);
    let is_strip = |b: &u8| matches!(*b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0);
    let line = &src[start..stop.max(end)];
    let first = line.iter().position(|b| !is_strip(b)).unwrap_or(line.len());
    let last = line
        .iter()
        .rposition(|b| !is_strip(b))
        .map_or(first, |i| i + 1);
    line[first..last.max(first)] == src[begin..end]
}

impl Finder<'_> {
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::LambdaNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                self.on_call(&node);
            } else if let Some(node) = node.as_lambda_node() {
                self.on_lambda(&node);
            }
        }
    }

    fn on_call(&mut self, node: &CallNode<'_>) {
        let block = super::util::literal_block(node)
            .filter(|b| super::util::block_kind(b) == super::util::BlockKind::Block);
        if let Some(block) = block {
            let lambda = node.name().as_slice() == b"lambda";
            if lambda || is_proc_send(node) {
                let loc = node.location();
                self.check_block(
                    lambda,
                    block.body(),
                    &block.opening_loc(),
                    &block.closing_loc(),
                    loc.start() as usize,
                    loc.end() as usize,
                );
            }
        }
    }

    fn on_lambda(&mut self, node: &LambdaNode<'_>) {
        let numbered = node.parameters().is_some_and(|p| {
            p.as_numbered_parameters_node().is_some() || p.as_it_parameters_node().is_some()
        });
        if !numbered {
            let loc = node.location();
            self.check_block(
                true,
                node.body(),
                &node.opening_loc(),
                &node.closing_loc(),
                loc.start() as usize,
                loc.end() as usize,
            );
        }
    }
}
