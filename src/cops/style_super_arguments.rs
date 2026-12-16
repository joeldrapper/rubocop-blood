//! `Style/SuperArguments`, matched on Prism's AST.
//!
//! Upstream's `on_super` looks at every Parser `super` node (a `super` with
//! arguments or parentheses: Prism's `SuperNode`), finds the enclosing
//! `def`/`defs` by walking its ancestors (giving up at a block unless the
//! block's send node holds the `super`, or a `super` equal to it), and
//! compares the call's arguments one by one with `def_node.arguments
//! .argument_list`.
//!
//! Shapes reconstructed from Prism:
//!
//! - `argument_list` is `each_descendant(:argument)` of the `args` node, so it
//!   also holds the parameters of blocks, lambdas and defs inside default
//!   values, in pre-order; `**nil` (`kwnilarg`) is not in it.
//! - Parser's `super` node ends before a literal block, which is the block's
//!   send node there; a `super` whose parent is a block (it has a literal
//!   block, or it is the block's whole body) treats the def's block
//!   parameter as forwarded.
//! - "A super equal to it" is `AST::Node#==` (type and children), compared
//!   with the shared Parser serialization (`util::parser_sexp`).
//! - A block parameter counts as reassigned when the def holds an `lvasgn`
//!   of its name anywhere (assignments, operator assignments, multiple
//!   assignment targets, `for` variables, `rescue => var`), not pattern
//!   captures or named regexp captures (`match_var`/`match_with_lvasgn`).
//! - The block-pass name is Parser's `block_pass.children.first.children
//!   .first`: an `lvar`'s name, a `sym`'s value (`super(&:block)` matches
//!   `&block`), and `nil` for `foo`, `Foo`, `self`, `nil`, ... (which match
//!   an anonymous `&`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    BlockLocalVariableNode, CallNode, DefNode, ForwardingSuperNode, InNode, LambdaNode,
    LocalVariableAndWriteNode, LocalVariableOperatorWriteNode, LocalVariableOrWriteNode,
    LocalVariableTargetNode, LocalVariableWriteNode, MatchPredicateNode, MatchRequiredNode,
    MatchWriteNode, Node, ParametersNode, PinnedExpressionNode, SuperNode, Visit,
};

pub const COP_NAME: &str = "Style/SuperArguments";

const MSG: &str = "Call `super` without arguments and parentheses when the signature is identical.";
const MSG_INLINE_BLOCK: &str = "Call `super` without arguments and parentheses when all \
                                positional and keyword arguments are forwarded.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SuperArguments),
    notes: "0 diffs incl. -a/-A corrections (pending cop, run with --only; no options): spec corpus (g01-g03), 5 repos src/default, rubocop spec suite, edge cases at TargetRubyVersion 2.7 and 3.4 (anonymous `*`/`**`/`&`/`...` and leading-arg `...`, shorthand hashes, literal/numblock/itblock blocks on super, super in blocks/lambdas/define_method/instance_exec, nested super blocks, block-arg reassignment via ||=/+=/for/rescue/patterns, mlhs params, endless defs, heredoc args, CRLF, Latin-1, Shift_JIS, binary)",
};

pub struct SuperArguments;

struct Configured;

impl super::NativeCop for SuperArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, &file.parse.node())
    }
}

pub fn check(src: &[u8], root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        frames: vec![],
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

/// A Parser `def`/`block` ancestor that `find_def_node` stops at.
enum Frame<'pr> {
    Def(Node<'pr>),
    /// A literal block: the call it belongs to (`CallNode`, `SuperNode` or
    /// `ForwardingSuperNode`), and the range of its body when the body is a
    /// single statement (that statement's Parser parent is the block).
    Block {
        call: Node<'pr>,
        sole: Option<(usize, usize)>,
    },
    /// A lambda: its send node (`(lambda)`) never holds a `super`.
    Lambda,
}

/// An element of Parser's `argument_list`.
#[derive(Debug, PartialEq)]
enum DefArg<'pr> {
    /// `arg`, `optarg`.
    Arg(&'pr [u8]),
    Rest(Option<&'pr [u8]>),
    /// `kwarg`, `kwoptarg`.
    Kw(&'pr [u8]),
    KwRest(Option<&'pr [u8]>),
    Block(Option<&'pr [u8]>),
    Forward,
    Shadow,
}

/// What `block_pass.children.first.children.first` is.
#[derive(Debug, PartialEq)]
enum BlockPassName {
    /// `&` (the block pass has no child).
    Anonymous,
    Name(Vec<u8>),
    /// A child without children, or whose first child is `nil`.
    Nil,
    Other,
}

/// A `super` argument after `preprocess_super_args`.
#[derive(Debug, PartialEq)]
enum SuperArg<'pr> {
    Lvar(&'pr [u8]),
    /// `*lvar` (`Some`), `*expr` (`None`).
    Splat(Option<&'pr [u8]>),
    ForwardedRest,
    /// A pair `name: name` whose value is that local variable (`Some`).
    Pair(Option<&'pr [u8]>),
    KwSplat(Option<&'pr [u8]>),
    ForwardedKwRest,
    BlockPass(BlockPassName),
    ForwardedArgs,
    Other,
}

struct Checker<'s, 'pr> {
    src: &'s [u8],
    frames: Vec<Frame<'pr>>,
    offenses: Vec<Offense>,
}

/// The Parser children of a `super` node (its literal block excluded),
/// serialized for `AST::Node#==`.
fn signature(src: &[u8], node: &SuperNode<'_>) -> Vec<Vec<u8>> {
    super::util::parser_args(node.arguments(), node.block())
        .iter()
        .map(|n| super::util::parser_sexp(src, n))
        .collect()
}

/// Collects the signatures of the `super` nodes below a node.
struct SuperFinder<'s> {
    src: &'s [u8],
    sigs: Vec<Vec<Vec<u8>>>,
}

impl<'pr> Visit<'pr> for SuperFinder<'_> {
    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.sigs.push(signature(self.src, node));
        ruby_prism::visit_super_node(self, node);
    }
}

impl<'s, 'pr> Checker<'s, 'pr> {
    /// Whether the send node of the block of `call` holds a `super` equal
    /// to `sig` (`block_sends_to_super?`).
    fn send_node_has_super(&self, call: &Node<'pr>, sig: &[Vec<u8>]) -> bool {
        let mut finder = SuperFinder {
            src: self.src,
            sigs: vec![],
        };
        if let Some(c) = call.as_call_node() {
            if let Some(r) = c.receiver() {
                finder.visit(&r);
            }
            if let Some(a) = c.arguments() {
                finder.visit_arguments_node(&a);
            }
        } else if let Some(s) = call.as_super_node() {
            finder.sigs.push(signature(self.src, &s));
            if let Some(a) = s.arguments() {
                finder.visit_arguments_node(&a);
            }
        }
        finder.sigs.iter().any(|s| s.as_slice() == sig)
    }

    /// `find_def_node`.
    fn find_def(&self, sig: &[Vec<u8>]) -> Option<DefNode<'pr>> {
        for frame in self.frames.iter().rev() {
            match frame {
                Frame::Def(def) => return def.as_def_node(),
                Frame::Lambda => return None,
                Frame::Block { call, .. } => {
                    if !self.send_node_has_super(call, sig) {
                        return None;
                    }
                }
            }
        }
        None
    }

    fn on_super(&mut self, node: &SuperNode<'pr>) {
        let sig = signature(self.src, node);
        let Some(def) = self.find_def(&sig) else {
            return;
        };
        let params = def.parameters();
        if let Some(p) = &params
            && p.requireds()
                .iter()
                .chain(p.posts().iter())
                .any(|n| n.as_multi_target_node().is_some())
        {
            return;
        }
        let mut collector = ArgCollector { out: vec![] };
        if let Some(p) = &params {
            collector.visit_parameters_node(p);
        }
        let def_args = collector.out;
        let super_args = super_args(node);

        let loc = node.location();
        let begin = loc.start() as usize;
        // `block_sends_to_super?(super_node)`: the parent is a block, which
        // (as the def was found through it) sends to this `super`.
        let block_sends = node.block().is_some_and(|b| b.as_block_node().is_some())
            || matches!(
                self.frames.last(),
                Some(Frame::Block { sole: Some((b, e)), .. })
                    if *b == begin && *e == loc.end() as usize
            );

        let has_blockarg = def_args.iter().any(|a| matches!(a, DefArg::Block(_)));
        let def_size = def_args.len() - usize::from(has_blockarg && block_sends);
        if def_size != super_args.len() {
            return;
        }
        let identical = def_args.iter().enumerate().all(|(i, def_arg)| {
            arg_same(def_arg, super_args.get(i), block_sends, || def.as_node())
        });
        if !identical {
            return;
        }
        let message = if def_args.len() == super_args.len() {
            MSG
        } else {
            MSG_INLINE_BLOCK
        };
        let end = super_end(node);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: b"super".to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// The end of Parser's `super` node: before a literal block.
fn super_end(node: &SuperNode<'_>) -> usize {
    if let Some(r) = node.rparen_loc() {
        return r.end() as usize;
    }
    if let Some(b) = node.block()
        && b.as_block_argument_node().is_some()
    {
        return b.location().end() as usize;
    }
    if let Some(a) = node.arguments() {
        return a.location().end() as usize;
    }
    node.keyword_loc().end() as usize
}

/// `arguments_identical?` for one pair of the zip.
fn arg_same<'pr>(
    def_arg: &DefArg<'_>,
    super_arg: Option<&SuperArg<'_>>,
    block_sends: bool,
    def: impl FnOnce() -> Node<'pr>,
) -> bool {
    match def_arg {
        DefArg::Arg(n) => matches!(super_arg, Some(SuperArg::Lvar(m)) if m == n),
        DefArg::Rest(n) => match super_arg {
            Some(SuperArg::ForwardedRest) => n.is_none(),
            Some(SuperArg::Splat(Some(m))) => *n == Some(*m),
            _ => false,
        },
        DefArg::Kw(n) => matches!(super_arg, Some(SuperArg::Pair(Some(m))) if m == n),
        DefArg::KwRest(n) => match super_arg {
            Some(SuperArg::ForwardedKwRest) => n.is_none(),
            Some(SuperArg::KwSplat(Some(m))) => *n == Some(*m),
            _ => false,
        },
        DefArg::Block(n) => {
            if block_sends {
                return true;
            }
            match super_arg {
                Some(SuperArg::BlockPass(BlockPassName::Anonymous)) => n.is_none(),
                Some(SuperArg::BlockPass(BlockPassName::Nil)) => n.is_none(),
                Some(SuperArg::BlockPass(BlockPassName::Name(m))) => {
                    *n == Some(m.as_slice()) && !block_reassigned(&def(), m)
                }
                _ => false,
            }
        }
        DefArg::Forward => matches!(super_arg, Some(SuperArg::ForwardedArgs)),
        DefArg::Shadow => false,
    }
}

/// `preprocess_super_args(super_node.arguments)`.
fn super_args<'pr>(node: &SuperNode<'pr>) -> Vec<SuperArg<'pr>> {
    let mut out = vec![];
    if let Some(args) = node.arguments() {
        for arg in args.arguments().iter() {
            if let Some(hash) = arg.as_keyword_hash_node() {
                for el in hash.elements().iter() {
                    out.push(hash_element(&el));
                }
            } else if let Some(splat) = arg.as_splat_node() {
                out.push(match splat.expression() {
                    None => SuperArg::ForwardedRest,
                    Some(e) => SuperArg::Splat(lvar_name(&e)),
                });
            } else if arg.as_forwarding_arguments_node().is_some() {
                out.push(SuperArg::ForwardedArgs);
            } else if let Some(name) = lvar_name(&arg) {
                out.push(SuperArg::Lvar(name));
            } else {
                out.push(SuperArg::Other);
            }
        }
    }
    if let Some(b) = node.block()
        && let Some(pass) = b.as_block_argument_node()
    {
        out.push(SuperArg::BlockPass(match pass.expression() {
            None => BlockPassName::Anonymous,
            Some(e) => block_pass_name(&e),
        }));
    }
    out
}

fn lvar_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    node.as_local_variable_read_node()
        .map(|l| l.name().as_slice())
}

/// An element of an unbraced hash argument: `pair`, `kwsplat` or
/// `forwarded_kwrestarg`.
fn hash_element<'pr>(el: &Node<'pr>) -> SuperArg<'pr> {
    if let Some(splat) = el.as_assoc_splat_node() {
        return match splat.value() {
            None => SuperArg::ForwardedKwRest,
            Some(v) => SuperArg::KwSplat(lvar_name(&v)),
        };
    }
    let Some(assoc) = el.as_assoc_node() else {
        return SuperArg::Other;
    };
    // `sym_node.source == lvar_node.source`: a plain label (`name:`) whose
    // value is the local variable of that name, written out or shorthand.
    let value = assoc.value();
    let value = match value.as_implicit_node() {
        Some(i) => i.value(),
        None => value,
    };
    let same = assoc.key().as_symbol_node().and_then(|sym| {
        let label =
            sym.opening_loc().is_none() && sym.closing_loc().is_some_and(|c| c.as_slice() == b":");
        let name = lvar_name(&value)?;
        (label && sym.content_loc().as_slice() == name).then_some(name)
    });
    SuperArg::Pair(same)
}

/// Parser's `block_pass.children.first.children.first` for a block pass
/// with an argument.
fn block_pass_name(node: &Node<'_>) -> BlockPassName {
    match node {
        Node::LocalVariableReadNode { .. } => {
            BlockPassName::Name(lvar_name(node).unwrap_or_default().to_vec())
        }
        Node::SymbolNode { .. } => {
            let sym = node.as_symbol_node().unwrap();
            BlockPassName::Name(sym.unescaped().to_vec())
        }
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            if call.receiver().is_none() && call.block().is_none() {
                BlockPassName::Nil
            } else {
                BlockPassName::Other
            }
        }
        Node::ConstantReadNode { .. }
        | Node::SelfNode { .. }
        | Node::NilNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. } => BlockPassName::Nil,
        Node::ForwardingSuperNode { .. } => {
            if node.as_forwarding_super_node().unwrap().block().is_none() {
                BlockPassName::Nil
            } else {
                BlockPassName::Other
            }
        }
        Node::YieldNode { .. } => {
            if node.as_yield_node().unwrap().arguments().is_none() {
                BlockPassName::Nil
            } else {
                BlockPassName::Other
            }
        }
        Node::ArrayNode { .. } if node.as_array_node().unwrap().elements().is_empty() => {
            BlockPassName::Nil
        }
        Node::HashNode { .. } if node.as_hash_node().unwrap().elements().is_empty() => {
            BlockPassName::Nil
        }
        Node::ParenthesesNode { .. } if node.as_parentheses_node().unwrap().body().is_none() => {
            BlockPassName::Nil
        }
        _ => BlockPassName::Other,
    }
}

/// Collects Parser's `argument_list` from a `ParametersNode`.
struct ArgCollector<'pr> {
    out: Vec<DefArg<'pr>>,
}

impl<'pr> ArgCollector<'pr> {
    /// A required parameter, or a destructuring one (`mlhs`) below a
    /// default value.
    fn required(&mut self, node: &Node<'pr>) {
        if let Some(r) = node.as_required_parameter_node() {
            self.out.push(DefArg::Arg(r.name().as_slice()));
        } else if let Some(m) = node.as_multi_target_node() {
            for n in m.lefts().iter() {
                self.required(&n);
            }
            if let Some(rest) = m.rest()
                && let Some(splat) = rest.as_splat_node()
            {
                let name = splat
                    .expression()
                    .and_then(|e| e.as_required_parameter_node())
                    .map(|r| r.name().as_slice());
                self.out.push(DefArg::Rest(name));
            }
            for n in m.rights().iter() {
                self.required(&n);
            }
        }
    }
}

impl<'pr> Visit<'pr> for ArgCollector<'pr> {
    fn visit_parameters_node(&mut self, node: &ParametersNode<'pr>) {
        for n in node.requireds().iter() {
            self.required(&n);
        }
        for n in node.optionals().iter() {
            if let Some(o) = n.as_optional_parameter_node() {
                self.out.push(DefArg::Arg(o.name().as_slice()));
                self.visit(&o.value());
            }
        }
        if let Some(rest) = node.rest()
            && let Some(r) = rest.as_rest_parameter_node()
        {
            self.out.push(DefArg::Rest(r.name().map(|n| n.as_slice())));
        }
        for n in node.posts().iter() {
            self.required(&n);
        }
        for n in node.keywords().iter() {
            if let Some(k) = n.as_required_keyword_parameter_node() {
                self.out.push(DefArg::Kw(k.name().as_slice()));
            } else if let Some(k) = n.as_optional_keyword_parameter_node() {
                self.out.push(DefArg::Kw(k.name().as_slice()));
                self.visit(&k.value());
            }
        }
        if let Some(kr) = node.keyword_rest() {
            if let Some(k) = kr.as_keyword_rest_parameter_node() {
                self.out
                    .push(DefArg::KwRest(k.name().map(|n| n.as_slice())));
            } else if kr.as_forwarding_parameter_node().is_some() {
                self.out.push(DefArg::Forward);
            }
        }
        if let Some(b) = node.block()
            && let Some(b) = b.as_block_parameter_node()
        {
            self.out.push(DefArg::Block(b.name().map(|n| n.as_slice())));
        }
    }

    fn visit_block_local_variable_node(&mut self, _node: &BlockLocalVariableNode<'pr>) {
        self.out.push(DefArg::Shadow);
    }
}

/// `block_reassigned?`: an `lvasgn` of `name` anywhere in the def.
fn block_reassigned(def: &Node<'_>, name: &[u8]) -> bool {
    let mut finder = Reassigned {
        name,
        in_pattern: false,
        found: false,
    };
    finder.visit(def);
    finder.found
}

struct Reassigned<'n> {
    name: &'n [u8],
    /// Inside a pattern, where captures are `match_var`s.
    in_pattern: bool,
    found: bool,
}

impl Reassigned<'_> {
    fn pattern<'pr>(&mut self, pattern: &Node<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(pattern);
        self.in_pattern = saved;
    }
}

impl<'pr> Visit<'pr> for Reassigned<'_> {
    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.found |= node.name().as_slice() == self.name;
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.found |= node.name().as_slice() == self.name;
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        self.found |= node.name().as_slice() == self.name;
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        self.found |= node.name().as_slice() == self.name;
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        self.found |= !self.in_pattern && node.name().as_slice() == self.name;
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // Named captures: `match_with_lvasgn` has no `lvasgn` children.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.pattern(&node.pattern());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        ruby_prism::visit_pinned_expression_node(self, node);
        self.in_pattern = saved;
    }
}

/// The range of a block body that is a single statement.
fn sole_statement(block: &Node<'_>) -> Option<(usize, usize)> {
    let body = block.as_block_node()?.body()?;
    let stmts = body.as_statements_node()?;
    let list = stmts.body();
    if list.len() != 1 {
        return None;
    }
    let only = list.iter().next()?;
    let l = only.location();
    Some((l.start() as usize, l.end() as usize))
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.frames.push(Frame::Def(node.as_node()));
        ruby_prism::visit_def_node(self, node);
        self.frames.pop();
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.frames.push(Frame::Lambda);
        ruby_prism::visit_lambda_node(self, node);
        self.frames.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let Some(block) = node.block().filter(|b| b.as_block_node().is_some()) else {
            ruby_prism::visit_call_node(self, node);
            return;
        };
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        self.frames.push(Frame::Block {
            call: node.as_node(),
            sole: sole_statement(&block),
        });
        self.visit(&block);
        self.frames.pop();
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.on_super(node);
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(block) = node.block() {
            let literal = block.as_block_node().is_some();
            if literal {
                self.frames.push(Frame::Block {
                    call: node.as_node(),
                    sole: sole_statement(&block),
                });
            }
            self.visit(&block);
            if literal {
                self.frames.pop();
            }
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let Some(block) = node.block() else {
            return;
        };
        self.frames.push(Frame::Block {
            call: node.as_node(),
            sole: sole_statement(&block.as_node()),
        });
        self.visit_block_node(&block);
        self.frames.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(offense source, message is the inline-block one)` for each offense.
    fn run(src: &str) -> Vec<(String, bool)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offenses = check(src.as_bytes(), &result.node());
        offenses.sort_by_key(|o| o.begin);
        offenses
            .into_iter()
            .map(|o| {
                assert_eq!(o.edits.len(), 1);
                (
                    src[o.begin..o.end].to_string(),
                    o.message == MSG_INLINE_BLOCK,
                )
            })
            .collect()
    }

    fn hits(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(s, _)| s).collect()
    }

    #[test]
    fn parameter_kinds() {
        assert_eq!(hits("def m(a, b = 1) = super(a, b)"), ["super(a, b)"]);
        assert_eq!(
            hits("def m(*a, **k, &b)\n  super(*a, **k, &b)\nend"),
            ["super(*a, **k, &b)"]
        );
        assert_eq!(
            hits("def m(a:, b: 1)\n  super(a: a, b:)\nend"),
            ["super(a: a, b:)"]
        );
        assert_eq!(
            hits("def m(*, **, &) = super(*, **, &)"),
            ["super(*, **, &)"]
        );
        assert_eq!(hits("def m(...) = super(...)"), ["super(...)"]);
        assert_eq!(hits("def m(a, ...) = super(a, ...)"), ["super(a, ...)"]);
        assert_eq!(hits("def m = super()"), ["super()"]);
        assert_eq!(hits("def m(**nil) = super()"), ["super()"]);
        assert_eq!(hits("def self.m(a)\n  super a\nend"), ["super a"]);
        assert!(hits("def m(a, b) = super(b, a)").is_empty());
        assert!(hits("def m(a, b) = super(a)").is_empty());
        assert!(hits("def m(a) = super(a, 1)").is_empty());
        assert!(hits("def m(a:) = super(\"a\": a)").is_empty());
        assert!(hits("def m(a:) = super(:a => a)").is_empty());
        assert!(hits("def m(a:) = super({ a: a })").is_empty());
        assert!(hits("def m(a, *) = super(a)").is_empty());
        assert!(hits("def m((a, b)) = super(a, b)").is_empty());
        assert!(hits("def m(a)\n  b = 1\n  super(b)\nend").is_empty());
        // Positional reassignment is not checked upstream.
        assert_eq!(hits("def m(a)\n  a = 1\n  super(a)\nend"), ["super(a)"]);
    }

    #[test]
    fn blocks() {
        assert_eq!(
            run("def m(a, &b)\n  super(a) { x }\nend"),
            [("super(a)".to_string(), true)]
        );
        assert_eq!(
            run("def m(a)\n  super(a) do\n  end\nend"),
            [("super(a)".to_string(), false)]
        );
        assert!(hits("def m(a, &b)\n  super(a)\nend").is_empty());
        assert!(hits("def m(&b)\n  b ||= proc {}\n  super(&b)\nend").is_empty());
        assert!(hits("def m(&b)\n  x, b = 1\n  super(&b)\nend").is_empty());
        assert_eq!(
            hits("def m(&b)\n  /(?<b>.)/ =~ s\n  super(&b)\nend"),
            ["super(&b)"]
        );
        assert_eq!(
            hits("def m(&b)\n  case 1\n  in b then 1\n  end\n  super(&b)\nend"),
            ["super(&b)"]
        );
        assert_eq!(hits("def m(&b) = super(&:b)"), ["super(&:b)"]);
        assert_eq!(hits("def m(&) = super(&foo)"), ["super(&foo)"]);
        assert!(hits("def m(&) = super(&foo.bar)").is_empty());
    }

    #[test]
    fn enclosing_def() {
        assert!(hits("def m(a)\n  foo { super(a) }\nend").is_empty());
        assert!(hits("def m(a)\n  -> { super(a) }\nend").is_empty());
        assert!(hits("def m(a)\n  define_method(:x) { super(a) }\nend").is_empty());
        assert_eq!(hits("def m(a)\n  foo(super(a)) { }\nend"), ["super(a)"]);
        assert_eq!(hits("def m(a)\n  super(a).each { }\nend"), ["super(a)"]);
        // The block's send node holds an equal `super`.
        assert_eq!(
            hits("def m(a)\n  super(a) { super(a) }\nend"),
            ["super(a)", "super(a)"]
        );
        assert_eq!(hits("def m(a)\n  def n(b) = super(b)\nend"), ["super(b)"]);
        assert!(hits("def m(a)\n  def n(b) = super(a)\nend").is_empty());
        // `a` is a method call in the singleton class body.
        assert!(hits("def m(a)\n  class << self\n    super(a)\n  end\nend").is_empty());
        assert_eq!(
            hits("def m\n  class << self\n    super()\n  end\nend"),
            ["super()"]
        );
        assert!(hits("def m(a, &b)\n  foo { super(a) { } }\nend").is_empty());
        assert_eq!(
            run("def m(a, &b)\n  super(a) { super(a) }\nend"),
            [
                ("super(a)".to_string(), true),
                ("super(a)".to_string(), true)
            ]
        );
        assert_eq!(
            run("def m(a, &b)\n  super(a) { 1; super(a) }\nend"),
            [("super(a)".to_string(), true)]
        );
        assert!(hits("def m(a)\n  foo do\n    super(a)\n  rescue\n  end\nend").is_empty());
        // `super(:a => a)` and `super(a: a)` are equal Parser nodes, so the
        // inner `super` reaches the def through the outer one's block.
        assert_eq!(
            hits("def m(a:)\n  super(:a => a) { super(a: a) }\nend"),
            ["super(a: a)"]
        );
        assert!(hits("def m(a:)\n  super(:a => b) { super(a: a) }\nend").is_empty());
        assert!(hits("super(a)").is_empty());
    }

    #[test]
    fn argument_list_descends_into_defaults() {
        // `argument_list` is [a, x, b]: `x` comes from the default value.
        assert!(hits("def m(a = proc { |x| }, b) = super(a, b)").is_empty());
        assert_eq!(
            hits("def m(a = proc { |x| }, b)\n  x = 1\n  super(a, x, b)\nend"),
            ["super(a, x, b)"]
        );
        assert!(hits("def m(a = proc { |x; y| }) = super(a, x, y)").is_empty());
        assert_eq!(hits("def m(a = proc { _1 }) = super(a)"), ["super(a)"]);
    }
}
