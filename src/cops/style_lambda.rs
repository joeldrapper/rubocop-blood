//! `Style/Lambda`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every lambda `block`/`numblock`/
//! `itblock`: `lambda { ... }` (a Prism `CallNode` named `lambda` with a
//! literal `BlockNode`) and `-> { ... }` (a Prism `LambdaNode`). RuboCop's
//! builder does not emit `lambda` nodes, so `->` is `(send nil :lambda)` with
//! the selector `->`; the cop compares the send node's source with `lambda`
//! and `->`, so a receiver, arguments or parentheses make it no lambda here.
//!
//! Parser shapes this relies on:
//!
//! * `multiline?` compares the lines of the opening (`{`/`do`) and the
//!   closing (`}`/`end`).
//! * Parser emits `numblock` from target Ruby 2.7 and `itblock` from 3.4;
//!   their `arguments` are `[]`. Below those versions `_1`/`it` are plain
//!   calls and the block has empty arguments without delimiters.
//! * A block's `args` (no `procarg0`, no `emit_lambda`) are the Prism
//!   `BlockParametersNode` (`|...|`, `(...)` or bare `x, y` for `-> x, y`),
//!   its children the parameters in source order (an `ImplicitRestNode` of
//!   `|a,|` is not one) followed by the block-locals (`shadowarg`).
//! * `in_pattern?` walks Prism ancestors; `StatementsNode` and
//!   `ParenthesesNode` are (part of) Parser `begin`s, a pattern type.
//! * `arg_to_unparenthesized_call?` wants a `send` parent (not `csend`): a
//!   `CallNode`, or the index send inside `x[...] op= v` / a masgn target,
//!   with the lambda (or its `pair`'s hash) among the arguments. The `=~`
//!   call of a `MatchWriteNode` (Parser `match_with_lvasgn`) is not on the
//!   ancestor stack, so it is never that parent.
//! * `rescue_or_ensure_clause?`: a body with `rescue`/`ensure` clauses is a
//!   Prism `BeginNode` without `begin`; a modifier `rescue` is a
//!   `RescueModifierNode` (Parser `rescue` with a modifier `resbody`).
//! * The corrector block runs only on enabled lines (`add_offense`), and it
//!   ignores the corrected lambda's arguments: a lambda inside them (a
//!   default value) gets no correction.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, LambdaNode, Node, Visit};

pub const COP_NAME: &str = "Style/Lambda";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Lambda),
    notes: "0 diffs (offenses, -a, -A) on repos, full spec suite and mini spec corpus; all 3 EnforcedStyles, \
            SpaceInsideParens space/compact/no_space x SpaceInLambdaLiteral both styles (and disabled), \
            Ruby 2.6/2.7/3.4, parser_prism/parser_whitequark, edge files; fixed `in -> {} if guard` \
            and whitequark `- 1` default-value folding",
};

const LITERAL_MESSAGE: &str = "Use the `-> { ... }` lambda literal syntax for %s lambdas.";
const METHOD_MESSAGE: &str = "Use the `lambda` method for %s lambdas.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    LineCountDependent,
    Lambda,
    Literal,
}

/// The native-cop hook ([`super::NativeCop`]).
pub struct Lambda;

struct Configured {
    style: Style,
    /// `space_inside_parens?`.
    space_inside_parens: bool,
    /// `space_in_lambda_literal_required?`.
    space_in_lambda_literal: bool,
    /// Parser emits `numblock` (target Ruby 2.7+) and `itblock` (3.4+).
    numblock: bool,
    itblock: bool,
    /// `ParserEngine` is parser_whitequark (sign folding, see
    /// [`operator_expression`]).
    whitequark: bool,
}

impl super::NativeCop for Lambda {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyle") {
            Some("line_count_dependent") => Style::LineCountDependent,
            Some("lambda") => Style::Lambda,
            Some("literal") => Style::Literal,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let other_style = |cop: &str| -> Option<String> {
            if !config.cop_enabled_in_config(cop) {
                return None;
            }
            config
                .for_cop_owned(cop)
                .str("EnforcedStyle")
                .map(str::to_string)
        };
        let space_inside_parens = matches!(
            other_style("Layout/SpaceInsideParens").as_deref(),
            Some("space" | "compact")
        );
        let space_in_lambda_literal =
            other_style("Layout/SpaceInLambdaLiteral").as_deref() == Some("require_space");
        let ruby = config.target_ruby_version();
        Ok(Box::new(Configured {
            style,
            space_inside_parens,
            space_in_lambda_literal,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    /// `-a`/`-A` difftests: 0 diffs on the corpus and the cop's spec dirs.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(self, file.source, &file.parse.node(), &|line0| {
            file.enabled_line(COP_NAME, line0)
        })
    }
}

fn check(
    cfg: &Configured,
    source: &SourceFile,
    root: &Node<'_>,
    enabled_line: &dyn Fn(usize) -> bool,
) -> Vec<Offense> {
    let mut finder = Finder {
        cfg,
        source,
        enabled_line,
        stack: vec![],
        ignored: vec![],
        offenses: vec![],
    };
    finder.visit(root);
    finder.offenses
}

/// Parser's block flavour.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Block,
    Numblock,
    Itblock,
}

/// One child of a Parser `args` node.
struct Arg<'pr> {
    node: Node<'pr>,
    shadow: bool,
}

/// A Parser `args` node with a source range (`empty_and_without_delimiters?`
/// is false).
struct Args<'pr> {
    range: (usize, usize),
    open: Option<(usize, usize)>,
    close: Option<(usize, usize)>,
    children: Vec<Arg<'pr>>,
}

/// A lambda `block`/`numblock`/`itblock` as upstream sees it.
struct Blk<'pr> {
    /// The Prism node of the whole block (`CallNode` or `LambdaNode`).
    range: (usize, usize),
    /// `->` (`lambda_literal?`).
    literal: bool,
    /// The send node (`->` or `lambda`).
    send: (usize, usize),
    /// `loc.begin` / `loc.end`.
    begin: (usize, usize),
    end: (usize, usize),
    kind: Kind,
    /// The `args` of a `block`; `None` when it has no source range (or for
    /// numblocks/itblocks, whose `arguments` is `[]`).
    args: Option<Args<'pr>>,
    body: Option<Node<'pr>>,
}

impl Blk<'_> {
    /// `arguments?` (`!arguments.empty?`).
    fn has_arguments(&self) -> bool {
        self.args.as_ref().is_some_and(|a| !a.children.is_empty())
    }
}

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> (usize, usize) {
    loc(&n.location())
}

fn same_node(a: &Node<'_>, b: &Node<'_>) -> bool {
    node_range(a) == node_range(b) && std::mem::discriminant(a) == std::mem::discriminant(b)
}

struct Finder<'a, 'pr> {
    cfg: &'a Configured,
    source: &'a SourceFile,
    enabled_line: &'a dyn Fn(usize) -> bool,
    /// Prism ancestors of the node being visited, itself included (nodes a
    /// parent visits as typed fields, like `ArgumentsNode`, are left out).
    stack: Vec<Node<'pr>>,
    /// Ranges of ignored `args` nodes (`ignore_node(node.arguments)`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Finder<'_, 'pr> {
    fn text(&self, (b, e): (usize, usize)) -> String {
        self.source.text(b, e).into_owned()
    }

    fn line(&self, byte: usize) -> usize {
        self.source.line_index().line_of(byte)
    }

    fn kind_of(&self, params: Option<&Node<'pr>>) -> Kind {
        match params {
            Some(p) if p.as_numbered_parameters_node().is_some() && self.cfg.numblock => {
                Kind::Numblock
            }
            Some(p) if p.as_it_parameters_node().is_some() && self.cfg.itblock => Kind::Itblock,
            _ => Kind::Block,
        }
    }

    fn args_of(&self, params: Option<Node<'pr>>) -> Option<Args<'pr>> {
        let bp = params?.as_block_parameters_node()?;
        let mut children: Vec<Arg<'pr>> = vec![];
        if let Some(ps) = bp.parameters() {
            let mut regular: Vec<Node<'pr>> = vec![];
            regular.extend(ps.requireds().iter());
            regular.extend(ps.optionals().iter());
            if let Some(r) = ps.rest().filter(|r| r.as_implicit_rest_node().is_none()) {
                regular.push(r);
            }
            regular.extend(ps.posts().iter());
            regular.extend(ps.keywords().iter());
            if let Some(k) = ps.keyword_rest() {
                regular.push(k);
            }
            if let Some(b) = ps.block() {
                regular.push(b);
            }
            regular.sort_by_key(|n| n.location().start());
            children.extend(regular.into_iter().map(|node| Arg {
                node,
                shadow: false,
            }));
        }
        children.extend(bp.locals().iter().map(|node| Arg { node, shadow: true }));
        Some(Args {
            range: loc(&bp.location()),
            open: bp.opening_loc().map(|l| loc(&l)),
            close: bp.closing_loc().map(|l| loc(&l)),
            children,
        })
    }

    fn lambda_literal(&self, node: &LambdaNode<'pr>) -> Blk<'pr> {
        let params = node.parameters();
        let kind = self.kind_of(params.as_ref());
        Blk {
            range: loc(&node.location()),
            literal: true,
            send: loc(&node.operator_loc()),
            begin: loc(&node.opening_loc()),
            end: loc(&node.closing_loc()),
            kind,
            args: if kind == Kind::Block {
                self.args_of(params)
            } else {
                None
            },
            body: node.body(),
        }
    }

    /// `lambda { ... }` whose send node's source is exactly `lambda`.
    fn lambda_method(&self, node: &CallNode<'pr>) -> Option<Blk<'pr>> {
        if node.name().as_slice() != b"lambda" {
            return None;
        }
        let block = node.block()?.as_block_node()?;
        let send = super::util::send_range(node);
        if &self.source.raw[send.0..send.1] != b"lambda" {
            return None;
        }
        let params = block.parameters();
        let kind = self.kind_of(params.as_ref());
        Some(Blk {
            range: loc(&node.location()),
            literal: false,
            send,
            begin: loc(&block.opening_loc()),
            end: loc(&block.closing_loc()),
            kind,
            args: if kind == Kind::Block {
                self.args_of(params)
            } else {
                None
            },
            body: block.body(),
        })
    }

    /// `on_block` for a lambda; `ancestors` are the block's Prism ancestors.
    fn on_block(&mut self, blk: Blk<'pr>, ancestors: &[Node<'pr>]) {
        let multiline = self.line(blk.begin.0) != self.line(blk.end.0);
        let selector = if blk.literal { "->" } else { "lambda" };
        let offending = match (self.cfg.style, multiline) {
            (Style::Lambda, _) => "->",
            (Style::Literal, _) => "lambda",
            (Style::LineCountDependent, false) => "lambda",
            (Style::LineCountDependent, true) => "->",
        };
        if selector != offending {
            return;
        }
        if self.uncorrectable_lambda_literal(&blk, ancestors) {
            return;
        }
        let modifier = match self.cfg.style {
            Style::LineCountDependent if multiline => "multiline",
            Style::LineCountDependent => "single line",
            _ => "all",
        };
        let message = if blk.literal {
            METHOD_MESSAGE
        } else {
            LITERAL_MESSAGE
        }
        .replace("%s", modifier);
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            blk.send.0,
            blk.send.1,
            None,
        );
        if (self.enabled_line)(self.line(blk.send.0)) && !self.in_ignored(&blk) {
            let mut c = Corrector::new(self.source.raw.len());
            let ok = if blk.literal {
                self.literal_to_method(&mut c, &blk, ancestors)
            } else {
                self.method_to_literal(&mut c, &blk)
            };
            if blk.has_arguments() {
                self.ignored.push(blk.args.as_ref().unwrap().range);
            }
            if ok.is_ok() && !c.is_empty() {
                o.correctable = true;
                o.corrector = Some(c);
            }
        }
        self.offenses.push(o);
    }

    /// `node.each_ancestor.any? { |ancestor| ignored_node?(ancestor) }`.
    fn in_ignored(&self, blk: &Blk<'_>) -> bool {
        self.ignored
            .iter()
            .any(|&(b, e)| b <= blk.range.0 && blk.range.1 <= e)
    }

    fn uncorrectable_lambda_literal(&self, blk: &Blk<'pr>, ancestors: &[Node<'pr>]) -> bool {
        if !blk.literal {
            return false;
        }
        if in_pattern(blk, ancestors) {
            return true;
        }
        if !rescue_or_ensure_clause(blk.body.as_ref()) {
            return false;
        }
        self.replace_delimiters(blk, ancestors)
    }

    /// `LambdaLiteralToMethodCorrector#replace_delimiters?`.
    fn replace_delimiters(&self, blk: &Blk<'pr>, ancestors: &[Node<'pr>]) -> bool {
        &self.source.raw[blk.end.0..blk.end.1] != b"}"
            && arg_to_unparenthesized_call(blk.range, ancestors)
    }

    /// `LambdaLiteralToMethodCorrector#call`.
    fn literal_to_method(
        &self,
        c: &mut Corrector,
        blk: &Blk<'pr>,
        ancestors: &[Node<'pr>],
    ) -> Result<(), crate::corrector::CorrectorError> {
        let (s0, s1) = blk.send;
        let (b0, b1) = blk.begin;
        let args = blk.args.as_ref();
        // remove_unparenthesized_whitespace
        let unparenthesized = args.filter(|a| {
            !a.children.is_empty() && !a.open.is_some_and(|o| &self.source.raw[o.0..o.1] == b"(")
        });
        if let Some(a) = unparenthesized {
            c.remove(s1, a.range.0)?;
            if b0 - a.range.1 > 1 {
                c.replace(a.range.1, b0, " ")?;
            }
        }
        if blk.kind == Kind::Block {
            let needs_space = (args.and_then(|a| a.close).map(|r| r.1) == Some(b0)
                && args.and_then(|a| a.open).map(|r| r.0) == Some(s1))
                || b0 == s1;
            if needs_space {
                c.insert_before(b0, b1, " ")?;
            }
            if let Some(a) = args {
                c.remove(a.range.0, a.range.1)?;
            }
        }
        c.replace(s0, s1, "lambda")?;
        if self.replace_delimiters(blk, ancestors) {
            // `separating_space?`: the character after `do`.
            let next = self.source.raw.get(b0 + 2).copied();
            if !next.is_some_and(super::util::is_space) {
                c.insert_after(b0, b1, " ")?;
            }
            c.replace(b0, b1, "{")?;
            c.replace(blk.end.0, blk.end.1, "}")?;
        }
        if let Some(a) = args.filter(|a| !a.children.is_empty()) {
            let s = self.arg_string(a, true);
            c.insert_after(b0, b1, format!(" |{s}|"))?;
        }
        Ok(())
    }

    /// `autocorrect_method_to_literal`.
    fn method_to_literal(
        &self,
        c: &mut Corrector,
        blk: &Blk<'pr>,
    ) -> Result<(), crate::corrector::CorrectorError> {
        let (s0, s1) = blk.send;
        c.replace(s0, s1, "->")?;
        let Some(a) = blk.args.as_ref().filter(|a| !a.children.is_empty()) else {
            return Ok(());
        };
        let mut s = self.arg_string(a, false);
        if self.cfg.space_inside_parens {
            s = format!(" {s} ");
        }
        s = format!("({s})");
        if self.cfg.space_in_lambda_literal {
            s = format!(" {s}");
        }
        c.insert_after(s0, s1, s)?;
        // `node.loc.begin.end.join(node.arguments.loc.end)`.
        let close_end = a.close.map_or(a.range.1, |r| r.1);
        c.remove(blk.begin.1, close_end)?;
        Ok(())
    }

    /// `lambda_arg_string`: regular arguments joined with `, `, then the
    /// shadow arguments after `; `. `wrap_defaults` is the literal-to-method
    /// corrector's `argument_source`.
    fn arg_string(&self, a: &Args<'pr>, wrap_defaults: bool) -> String {
        let regular: Vec<String> = a
            .children
            .iter()
            .filter(|c| !c.shadow)
            .map(|c| {
                if wrap_defaults {
                    self.argument_source(&c.node)
                } else {
                    self.text(node_range(&c.node))
                }
            })
            .collect();
        let shadow: Vec<String> = a
            .children
            .iter()
            .filter(|c| c.shadow)
            .map(|c| self.text(node_range(&c.node)))
            .collect();
        let mut s = regular.join(", ");
        if !shadow.is_empty() {
            s.push_str("; ");
            s.push_str(&shadow.join(", "));
        }
        s
    }

    fn argument_source(&self, arg: &Node<'pr>) -> String {
        let value = if let Some(o) = arg.as_optional_parameter_node() {
            o.value()
        } else if let Some(o) = arg.as_optional_keyword_parameter_node() {
            o.value()
        } else {
            return self.text(node_range(arg));
        };
        if !operator_expression(&value, self.cfg.whitequark) {
            return self.text(node_range(arg));
        }
        let (a0, _) = node_range(arg);
        let (v0, v1) = node_range(&value);
        format!("{}({})", self.text((a0, v0)), self.text((v0, v1)))
    }

    /// Runs `on_block` with the Prism ancestors of `node` (`node` itself
    /// left out when it is on the stack).
    fn check_block(&mut self, blk: Blk<'pr>, node: &Node<'pr>) {
        let stack = std::mem::take(&mut self.stack);
        let n = match stack.last() {
            Some(l) if same_node(l, node) => stack.len() - 1,
            _ => stack.len(),
        };
        self.on_block(blk, &stack[..n]);
        self.stack = stack;
    }
}

/// `operator_expression?` of `LambdaLiteralToMethodCorrector`.
/// `whitequark`: parser_whitequark folds a sign, whitespace and an unsigned
/// numeric literal into one literal (`- 1`, and `- 1.abs` is
/// `(send (int -1) :abs)`), while Prism keeps the `-@`/`+@` call.
fn operator_expression(node: &Node<'_>, whitequark: bool) -> bool {
    if whitequark && let Some(operand) = folded_operand(node) {
        // `- 1 ** 2` is the unary `-@` in both parsers.
        return match operand.as_call_node() {
            Some(c) if c.name().as_slice() == b"**" => true,
            Some(_) => operator_expression(&operand, true),
            None => false,
        };
    }
    if node.as_range_node().is_some()
        || node.as_if_node().is_some()
        || node.as_unless_node().is_some()
        || node.as_and_node().is_some()
        || node.as_or_node().is_some()
    {
        return true;
    }
    let Some(call) = node.as_call_node() else {
        return false;
    };
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        // A Parser `block`, not a call.
        return false;
    }
    let name = call.name();
    let name = name.as_slice();
    super::util::operator_method(name) && name != b"[]"
}

/// The operand of a Prism sign call `-@`/`+@` (`- 1`, `- 1.abs`) that
/// starts with an unsigned numeric literal: Parser's node under
/// parser_whitequark, the sign folded into that literal.
fn folded_operand<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let call = node.as_call_node()?;
    if !matches!(call.name().as_slice(), b"-@" | b"+@")
        || call.call_operator_loc().is_some()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    let operand = call.receiver()?;
    let start = operand.location().start();
    (start > call.location().start()
        && operand
            .location()
            .as_slice()
            .first()
            .is_some_and(u8::is_ascii_digit))
    .then_some(operand)
}

/// `rescue_or_ensure_clause?(node.body)`.
fn rescue_or_ensure_clause(body: Option<&Node<'_>>) -> bool {
    let Some(b) = body.and_then(|b| b.as_begin_node()) else {
        return false;
    };
    b.begin_keyword_loc().is_none() && (b.ensure_clause().is_some() || b.rescue_clause().is_some())
}

/// `PatternMatchingHelp#in_pattern?` for a `->` block.
fn in_pattern(blk: &Blk<'_>, ancestors: &[Node<'_>]) -> bool {
    let mut child = blk.range;
    for (i, anc) in ancestors.iter().enumerate().rev() {
        let pattern = match anc {
            // `in pattern if guard`: Prism's `InNode` pattern is the guard's
            // `IfNode`/`UnlessNode` with the pattern as its statements;
            // Parser's `in_pattern` holds the pattern itself.
            Node::IfNode { .. } | Node::UnlessNode { .. } => {
                let statements = match anc {
                    Node::IfNode { .. } => anc.as_if_node().unwrap().statements(),
                    _ => anc.as_unless_node().unwrap().statements(),
                };
                let guarded = i > 0
                    && ancestors[i - 1]
                        .as_in_node()
                        .is_some_and(|n| node_range(&n.pattern()) == node_range(anc))
                    && statements.is_some_and(|s| node_range(&s.as_node()) == child);
                if !guarded {
                    return false;
                }
                child = node_range(anc);
                continue;
            }
            Node::InNode { .. } => anc.as_in_node().unwrap().pattern(),
            Node::MatchRequiredNode { .. } => anc.as_match_required_node().unwrap().pattern(),
            Node::MatchPredicateNode { .. } => anc.as_match_predicate_node().unwrap().pattern(),
            Node::StatementsNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::ArrayPatternNode { .. }
            | Node::FindPatternNode { .. }
            | Node::HashPatternNode { .. }
            | Node::AlternationPatternNode { .. }
            | Node::CapturePatternNode { .. }
            | Node::AssocNode { .. } => {
                child = node_range(anc);
                continue;
            }
            _ => return false,
        };
        return node_range(&pattern) == child;
    }
    false
}

/// `arg_to_unparenthesized_call?` for the lambda at `lambda` with these
/// Prism ancestors.
fn arg_to_unparenthesized_call(lambda: (usize, usize), ancestors: &[Node<'_>]) -> bool {
    let mut up = ancestors
        .iter()
        .rev()
        .filter(|n| n.as_statements_node().is_none());
    let Some(mut parent) = up.next() else {
        return false;
    };
    let mut current = lambda;
    let mut current_is_hash = false;
    if parent.as_assoc_node().is_some() {
        let Some(hash) = up.next() else {
            return false;
        };
        current = node_range(hash);
        current_is_hash = true;
        let Some(p) = up.next() else {
            return false;
        };
        parent = p;
    }
    let is_current = |x: &Node<'_>| {
        node_range(x) == current
            && if current_is_hash {
                x.as_hash_node().is_some() || x.as_keyword_hash_node().is_some()
            } else {
                x.as_lambda_node().is_some()
            }
    };
    // `parent&.send_type?` and not `parenthesized_call?`.
    let args = if let Some(c) = parent.as_call_node() {
        if c.is_safe_navigation() || c.opening_loc().is_some_and(|o| o.as_slice() == b"(") {
            return false;
        }
        c.arguments()
    } else if let Some(n) = parent.as_index_or_write_node() {
        (!n.is_safe_navigation()).then(|| n.arguments()).flatten()
    } else if let Some(n) = parent.as_index_and_write_node() {
        (!n.is_safe_navigation()).then(|| n.arguments()).flatten()
    } else if let Some(n) = parent.as_index_operator_write_node() {
        (!n.is_safe_navigation()).then(|| n.arguments()).flatten()
    } else if let Some(n) = parent.as_index_target_node() {
        (!n.is_safe_navigation()).then(|| n.arguments()).flatten()
    } else {
        return false;
    };
    // `current_node.sibling_index > 1`: an argument, not the receiver.
    args.is_some_and(|a| a.arguments().iter().any(|x| is_current(&x)))
}

impl<'pr> Visit<'pr> for Finder<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let blk = self.lambda_literal(node);
        self.check_block(blk, &node.as_node());
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(blk) = self.lambda_method(node) {
            self.check_block(blk, &node.as_node());
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg(style: Style) -> Configured {
        Configured {
            style,
            space_inside_parens: false,
            space_in_lambda_literal: false,
            numblock: true,
            itblock: false,
            whitequark: false,
        }
    }

    /// (offense text, message, corrected source) for `src`.
    fn run(style: Style, src: &str) -> (Vec<(String, String)>, String) {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let offs = check(&cfg(style), &file, &result.node(), &|_| true);
        let mut all = Corrector::new(src.len());
        for o in &offs {
            if let Some(c) = &o.corrector {
                all.merge(c).unwrap();
            }
        }
        let found = offs
            .iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message.clone()))
            .collect();
        (
            found,
            String::from_utf8(all.rewrite(src.as_bytes())).unwrap(),
        )
    }

    #[test]
    fn line_count_dependent() {
        let (offs, fixed) = run(Style::LineCountDependent, "f = lambda { |x, y| x }\n");
        assert_eq!(
            offs,
            vec![(
                "lambda".to_string(),
                "Use the `-> { ... }` lambda literal syntax for single line lambdas.".to_string()
            )]
        );
        assert_eq!(fixed, "f = ->(x, y) { x }\n");
        let (_, fixed) = run(
            Style::LineCountDependent,
            "foo ->(a = 1 + 2) do\n  a\nend\n",
        );
        assert_eq!(fixed, "foo lambda { |a = (1 + 2)|\n  a\n}\n");
    }

    #[test]
    fn uncorrectable_rescue_in_unparenthesized_call() {
        let src = "foo -> do\n  a\nrescue\n  b\nend\n";
        assert!(run(Style::LineCountDependent, src).0.is_empty());
        let src = "foo(-> do\n  a\nrescue\n  b\nend)\n";
        assert_eq!(run(Style::LineCountDependent, src).0.len(), 1);
    }

    #[test]
    fn nested_in_corrected_arguments_is_not_corrected() {
        let src = "lambda { |a = lambda { |b| b }| a }\n";
        let (offs, fixed) = run(Style::Literal, src);
        assert_eq!(offs.len(), 2);
        assert_eq!(fixed, "->(a = lambda { |b| b }) { a }\n");
    }

    #[test]
    fn pattern_lambdas_are_skipped() {
        let src = "case x\nin -> do\n  1\nend\n  2\nend\n";
        assert!(run(Style::Lambda, src).0.is_empty());
        let src = "case x\nin -> { 1 } if y\n  2\nin -> { 1 } unless y\n  2\nend\n";
        assert!(run(Style::Lambda, src).0.is_empty());
        let src = "case x\nin 1 if -> { 1 }\n  2\nend\n";
        assert_eq!(run(Style::Lambda, src).0.len(), 1);
    }
}
