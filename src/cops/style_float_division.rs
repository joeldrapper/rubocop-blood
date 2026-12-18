//! `Style/FloatDivision`, matched on Prism's AST.
//!
//! Upstream's `on_send` sees every Parser `send` of `/` (not `csend`): a
//! Prism `CallNode` named `/` without `&.`, whose Parser range leaves out a
//! literal block. Its `first_argument` is the first Prism argument, or the
//! `&blk` block argument (an argument in Parser). The operands' `receiver`
//! is `Node#receiver` (`{(send $_ ...) (any_block (call $_ ...) ...)}`, plus
//! `SendNode`/`DefNode#receiver`): a Prism call's receiver, with or without
//! a block, or a `def`'s singleton. `to_f_method?` is `(send !nil? :to_f)`:
//! a `to_f` call with a receiver, no `&.`, no arguments and no block. A call
//! without arguments (`a./()`) raises `NoMethodError` from
//! `node.first_argument.receiver`, unless the receiver side already matched
//! `regexp_last_match?`; that is reproduced as a cop error.

use super::nodes::NodeIndex;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node};

pub const COP_NAME: &str = "Style/FloatDivision";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FloatDivision),
    notes: "zero diffs: spec corpus and 5 repos (src + default) under the default \
            config and under each EnforcedStyle (left_coerce, right_coerce, \
            single_coerce, fdiv; fdiv and left_coerce also at TargetRubyVersion 3.4); \
            an edge corpus (comments incl. =begin, heredocs, CRLF, disable comments, \
            csend, numblock/itblock, Regexp.last_match/nth_ref forms, block-pass, \
            splat and `...` arguments, iso-8859-1) under each style; -a and -A \
            output identical under each style, including upstream's unbalanced \
            `.fdiv(&b))` correction; `a./()` raises NoMethodError as upstream does",
};

pub struct FloatDivision;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    LeftCoerce,
    RightCoerce,
    SingleCoerce,
    Fdiv,
}

impl Style {
    fn message(self) -> &'static str {
        match self {
            Style::LeftCoerce => "Prefer using `.to_f` on the left side.",
            Style::RightCoerce => "Prefer using `.to_f` on the right side.",
            Style::SingleCoerce => "Prefer using `.to_f` on one side only.",
            Style::Fdiv => "Prefer using `fdiv` for float divisions.",
        }
    }
}

struct Configured {
    style: Style,
    correction_safe: bool,
}

impl super::NativeCop for FloatDivision {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::SingleCoerce,
            Some(v) => match v.as_str() {
                Some("left_coerce") => Style::LeftCoerce,
                Some("right_coerce") => Style::RightCoerce,
                Some("single_coerce") => Style::SingleCoerce,
                Some("fdiv") => Style::Fdiv,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            correction_safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enabled = |b: usize, e: usize| file.enabled_lines(COP_NAME, b, e);
        let comments: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let mut v = Checker {
            cfg: self,
            source: file.source,
            comments,
            enabled: &enabled,
            offenses: vec![],
            errors: vec![],
        };
        v.run(file.nodes());
        for e in v.errors {
            file.cop_error(e);
        }
        v.offenses
    }
}

struct Checker<'a> {
    cfg: &'a Configured,
    source: &'a crate::source::SourceFile,
    /// Every comment's byte range.
    comments: Vec<(usize, usize)>,
    /// `enabled_lines?` for an offense range.
    enabled: &'a dyn Fn(usize, usize) -> bool,
    offenses: Vec<Offense>,
    errors: Vec<super::CopError>,
}

fn start(n: &Node<'_>) -> usize {
    n.location().start() as usize
}

fn end(n: &Node<'_>) -> usize {
    n.location().end() as usize
}

/// `Range#join` of two positions.
fn join(a: usize, b: usize) -> (usize, usize) {
    (a.min(b), a.max(b))
}

/// The receiver upstream's `node.receiver` gives for an operand.
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(c) = node.as_call_node() {
        return c.receiver();
    }
    if let Some(d) = node.as_def_node() {
        return d.receiver();
    }
    None
}

/// `regexp_last_match?`: `(send (const {nil? cbase} :Regexp) :last_match
/// int)` or `(:nth_ref _)`.
fn regexp_last_match(node: Option<&Node<'_>>) -> bool {
    let Some(node) = node else {
        return false;
    };
    if node.as_numbered_reference_read_node().is_some() {
        return true;
    }
    let Some(c) = node.as_call_node() else {
        return false;
    };
    if c.name().as_slice() != b"last_match" || c.is_safe_navigation() || c.block().is_some() {
        return false;
    }
    if !c
        .receiver()
        .is_some_and(|r| super::util::is_global_const(&r, &[b"Regexp"]))
    {
        return false;
    }
    let Some(args) = c.arguments() else {
        return false;
    };
    let args: Vec<Node<'_>> = args.arguments().iter().collect();
    args.len() == 1
        && (args[0].as_integer_node().is_some() || args[0].as_source_line_node().is_some())
}

/// `to_f_method?`: `(send !nil? :to_f)`.
fn to_f_method<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    (c.name().as_slice() == b"to_f"
        && c.receiver().is_some()
        && !c.is_safe_navigation()
        && c.arguments().is_none()
        && c.block().is_none())
    .then_some(c)
}

/// `node.send_type? && node.method?(:to_f)`.
fn send_named_to_f(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.name().as_slice() == b"to_f"
            && !c.is_safe_navigation()
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

/// The range `remove_to_f_method` removes: from the end of the receiver to
/// the end of the selector.
fn to_f_removal(call: &CallNode<'_>) -> Option<(usize, usize)> {
    let recv = call.receiver()?;
    let sel = call.message_loc()?;
    Some(join(end(&recv), sel.end() as usize))
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"/" || node.is_safe_navigation() {
            return;
        }
        let Some(recv) = node.receiver() else {
            return;
        };
        let arg: Option<Node<'_>> = match node.arguments() {
            Some(a) => a.arguments().iter().next(),
            None => node
                .block()
                .filter(|b| b.as_block_argument_node().is_some()),
        };
        // `offense_condition?`
        if regexp_last_match(parser_receiver(&recv).as_ref()) {
            return;
        }
        let Some(arg) = arg else {
            let at = node.location().start() as usize;
            self.errors.push(super::CopError {
                cop: COP_NAME,
                line: Some(super::util::line0(self.source, at) as u64 + 1),
                column: Some(super::util::column(self.source, at) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `receiver' for nil".into(),
            });
            return;
        };
        if regexp_last_match(parser_receiver(&arg).as_ref()) {
            return;
        }
        // The patterns (`(send _ :/ _)`) take exactly one Parser argument.
        let arg_count = node.arguments().map_or(0, |a| a.arguments().len())
            + usize::from(
                node.block()
                    .is_some_and(|b| b.as_block_argument_node().is_some()),
            );
        if arg_count != 1 {
            return;
        }
        let recv_to_f = to_f_method(&recv);
        let arg_to_f = to_f_method(&arg);
        let style = self.cfg.style;
        let offense = match style {
            Style::LeftCoerce => arg_to_f.is_some(),
            Style::RightCoerce => recv_to_f.is_some(),
            Style::SingleCoerce => recv_to_f.is_some() && arg_to_f.is_some(),
            Style::Fdiv => recv_to_f.is_some() || arg_to_f.is_some(),
        };
        if !offense || self.comment_before_to_f(&recv, &arg, &recv_to_f, &arg_to_f) {
            return;
        }
        let (begin, end_) = super::util::send_range(node);
        let corrector = if (self.enabled)(begin, end_) {
            match self.correction(&recv, &arg, &recv_to_f, &arg_to_f) {
                Ok(c) => Some(c),
                Err(()) => {
                    self.errors.push(super::CopError {
                        cop: COP_NAME,
                        line: Some(super::util::line0(self.source, begin) as u64 + 1),
                        column: Some(super::util::column(self.source, begin) as u64),
                        class: "Parser::ClobberingError".into(),
                        message: "Parser::Source::TreeRewriter detected clobbering".into(),
                    });
                    return;
                }
            }
        } else {
            None
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: style.message().to_string(),
            begin,
            end: end_,
            correctable: true,
            corrector,
            correction_safe: self.cfg.correction_safe,
            ..Offense::default()
        });
    }

    /// `comment_before_to_f?`.
    fn comment_before_to_f(
        &self,
        recv: &Node<'_>,
        arg: &Node<'_>,
        recv_to_f: &Option<CallNode<'_>>,
        arg_to_f: &Option<CallNode<'_>>,
    ) -> bool {
        let style = self.cfg.style;
        if style == Style::Fdiv && self.comment_in_range(join(end(recv), start(arg))) {
            return true;
        }
        let losing: &[&Option<CallNode<'_>>] = match style {
            Style::LeftCoerce | Style::SingleCoerce => &[arg_to_f],
            Style::RightCoerce => &[recv_to_f],
            Style::Fdiv => &[recv_to_f, arg_to_f],
        };
        losing.iter().any(|operand| {
            let Some(c) = operand else {
                return false;
            };
            let (Some(r), Some(sel)) = (c.receiver(), c.message_loc()) else {
                return false;
            };
            self.comment_in_range(join(end(&r), sel.start() as usize))
        })
    }

    /// `comment_in_range?`: a comment lies within the range.
    fn comment_in_range(&self, (b, e): (usize, usize)) -> bool {
        self.comments.iter().any(|&(cb, ce)| cb >= b && ce <= e)
    }

    /// The corrector block of `on_send`.
    fn correction(
        &self,
        recv: &Node<'_>,
        arg: &Node<'_>,
        recv_to_f: &Option<CallNode<'_>>,
        arg_to_f: &Option<CallNode<'_>>,
    ) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.source.raw.len());
        let remove = |c: &mut Corrector, call: &Option<CallNode<'_>>| -> Result<(), ()> {
            let (b, e) = call.as_ref().and_then(to_f_removal).ok_or(())?;
            c.remove(b, e).map_err(|_| ())
        };
        let add = |c: &mut Corrector, node: &Node<'_>| -> Result<(), ()> {
            if send_named_to_f(node) {
                return Ok(());
            }
            c.insert_after(start(node), end(node), ".to_f")
                .map_err(|_| ())
        };
        match self.cfg.style {
            Style::LeftCoerce | Style::SingleCoerce => {
                add(&mut c, recv)?;
                remove(&mut c, arg_to_f)?;
            }
            Style::RightCoerce => {
                remove(&mut c, recv_to_f)?;
                add(&mut c, arg)?;
            }
            Style::Fdiv => {
                if recv_to_f.is_some() {
                    remove(&mut c, recv_to_f)?;
                }
                let parenthesized = arg.as_parentheses_node().is_some();
                let (b, e) = join(end(recv), start(arg));
                c.replace(b, e, if parenthesized { ".fdiv" } else { ".fdiv(" })
                    .map_err(|_| ())?;
                if arg_to_f.is_some() {
                    remove(&mut c, arg_to_f)?;
                }
                if !parenthesized {
                    c.insert_after(start(arg), end(arg), ")").map_err(|_| ())?;
                }
            }
        }
        Ok(c)
    }
}

impl Checker<'_> {
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for (_, node) in nodes.calls() {
            self.on_send(&node);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;

    fn run(src: &str, style: Style) -> (Vec<(String, String)>, Vec<String>) {
        let source =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let cfg = Configured {
            style,
            correction_safe: false,
        };
        let comments = result
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let enabled = |_: usize, _: usize| true;
        let mut v = Checker {
            cfg: &cfg,
            source: &source,
            comments,
            enabled: &enabled,
            offenses: vec![],
            errors: vec![],
        };
        v.run(&NodeIndex::build(&result.node()));
        let offenses = v
            .offenses
            .iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect();
        let errors = v
            .errors
            .iter()
            .map(|e| format!("{}:{} {}", e.line.unwrap(), e.column.unwrap(), e.message))
            .collect();
        (offenses, errors)
    }

    fn one(src: &str, style: Style) -> Option<String> {
        let (o, _) = run(src, style);
        assert!(o.len() <= 1);
        o.into_iter().next().map(|(_, fixed)| fixed)
    }

    #[test]
    fn single_coerce() {
        let s = Style::SingleCoerce;
        assert_eq!(one("a.to_f / b.to_f", s).as_deref(), Some("a.to_f / b"));
        assert_eq!(one("a.to_f / b", s), None);
        assert_eq!(one("a / b.to_f", s), None);
        assert_eq!(one("$1.to_f / b.to_f", s), None);
        assert_eq!(one("a.to_f / Regexp.last_match(1).to_f", s), None);
        assert_eq!(one("a.to_f / ::Regexp.last_match(-1).to_f", s), None);
        assert_eq!(one("a.to_f / Regexp.last_match(__LINE__).to_f", s), None);
        assert!(one("a.to_f / Regexp.last_match(1) { }.to_f", s).is_some());
        assert_eq!(one("a&.to_f / b.to_f", s), None);
        assert_eq!(one("a.to_f&./(b.to_f)", s), None);
        assert_eq!(one("a.to_f / b # c\n  .to_f", s), None);
    }

    #[test]
    fn left_and_right() {
        assert_eq!(
            one("a / b.to_f", Style::LeftCoerce).as_deref(),
            Some("a.to_f / b")
        );
        assert_eq!(
            one("to_f / b.to_f", Style::LeftCoerce).as_deref(),
            Some("to_f / b")
        );
        assert_eq!(
            one("a.to_f / b", Style::RightCoerce).as_deref(),
            Some("a / b.to_f")
        );
        assert_eq!(
            one("a.to_f / b&.to_f", Style::RightCoerce).as_deref(),
            Some("a / b&.to_f.to_f")
        );
        assert_eq!(one("$1.foo { } / b.to_f", Style::LeftCoerce), None);
    }

    #[test]
    fn fdiv() {
        let f = Style::Fdiv;
        assert_eq!(one("a.to_f / b", f).as_deref(), Some("a.fdiv(b)"));
        assert_eq!(one("a / b.to_f", f).as_deref(), Some("a.fdiv(b)"));
        assert_eq!(one("a.to_f / (b)", f).as_deref(), Some("a.fdiv(b)"));
        assert_eq!(one("a.to_f./(&b)", f).as_deref(), Some("a.fdiv(&b))"));
        assert_eq!(one("a.to_f / # c\n b", f), None);
        assert_eq!(one("a.to_f./(b, c)", f), None);
        assert_eq!(one("a.to_f./(b, &c)", f), None);
    }

    #[test]
    fn missing_argument_raises() {
        let (o, e) = run("x\n a./()\n$1.to_f./()", Style::SingleCoerce);
        assert!(o.is_empty());
        assert_eq!(e, vec!["2:1 undefined method `receiver' for nil"]);
    }
}
