//! `Gemspec/AttributeAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_new_investigation` over the whole file:
//!
//! * the assignments are `GemspecHelp#assignment_method_declarations` that
//!   are `assignment_method?`, keyed by method name without the trailing
//!   `=` (`spec.authors = ...` is `authors`, `spec[0] = ...` is `[]`);
//! * the indexed assignments are
//!   `GemspecHelp#indexed_assignment_method_declarations`
//!   (`spec.metadata['k'] = v`), keyed by the inner method name
//!   (`metadata`);
//! * every indexed assignment whose key is also an assignment's key gets an
//!   offense on the whole `send` (not correctable, `convention`).
//!
//! Neither search is limited to the `Gem::Specification.new` block: the
//! receiver is any Parser `lvar` named like the *first* gemspec block's
//! variable anywhere in the file, or any `lvar` named `_1` or `it`. How the
//! Parser shapes map onto Prism is documented on [`gemspec_help`], which is
//! shared with the other `Gemspec` cops that include `GemspecHelp`.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::Node;
use std::collections::HashSet;

pub const COP_NAME: &str = "Gemspec/AttributeAssignment";

const MSG: &str = "Use consistent style for Gemspec attributes assignment.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AttributeAssignment),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest --only), fixtures at TargetRubyVersion 2.6/2.7/3.3/3.4 (every Parser literal? key kind incl. dstr/xstr/dsym/%w/regexp/ranges/rational/imaginary/__FILE__/__ENCODING__/spaced `- 1`, keyword-hash and &blk index args, csend, masgn/for/rescue/splat targets, op-assign reads, comparison methods, disable directives, heredoc key/value, `_1`/`it` blocks and a local named `it`, first-gemspec-block variable only, non-matching block params, `|s,|`), custom Include, CRLF, magic-encoding and invalid UTF-8 (emacs output incl. errors), blank file; no autocorrect upstream; exports the `GemspecHelp` mixin as `gemspec_help`",
};

pub struct AttributeAssignment;

struct Cfg {
    help: gemspec_help::Options,
}

impl super::NativeCop for AttributeAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            help: gemspec_help::Options::from_config(config),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        // `GemspecHelp::new`: the first `Gem::Specification.new` block.
        let help = gemspec_help::GemspecHelp {
            options: self.help,
            block_var: nodes
                .calls()
                .find_map(|(_, c)| gemspec_help::gem_specification_call(&c))
                .map(|g| g.block_var),
        };
        // `assignment_method_declarations(root)` (as `SendSearch` collects
        // them), keyed by method name.
        let mut assigned: HashSet<&[u8]> = HashSet::new();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallTargetNode,
            Kind::IndexTargetNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
        ]) {
            let node = nodes.node(id);
            let (receiver, safe_nav, name): (Option<Node<'_>>, bool, &[u8]) =
                if let Some(n) = node.as_call_node() {
                    (n.receiver(), n.is_safe_navigation(), n.name().as_slice())
                } else if let Some(n) = node.as_call_target_node() {
                    (
                        Some(n.receiver()),
                        n.is_safe_navigation(),
                        n.name().as_slice(),
                    )
                } else if let Some(n) = node.as_index_target_node() {
                    (Some(n.receiver()), false, b"[]=")
                } else if let Some(n) = node.as_call_operator_write_node() {
                    (
                        n.receiver(),
                        n.is_safe_navigation(),
                        n.read_name().as_slice(),
                    )
                } else if let Some(n) = node.as_call_or_write_node() {
                    (
                        n.receiver(),
                        n.is_safe_navigation(),
                        n.read_name().as_slice(),
                    )
                } else if let Some(n) = node.as_call_and_write_node() {
                    (
                        n.receiver(),
                        n.is_safe_navigation(),
                        n.read_name().as_slice(),
                    )
                } else if let Some(n) = node.as_index_operator_write_node() {
                    (n.receiver(), n.is_safe_navigation(), b"[]")
                } else if let Some(n) = node.as_index_or_write_node() {
                    (n.receiver(), n.is_safe_navigation(), b"[]")
                } else if let Some(n) = node.as_index_and_write_node() {
                    (n.receiver(), n.is_safe_navigation(), b"[]")
                } else {
                    continue;
                };
            if safe_nav
                || !receiver.is_some_and(|r| help.spec_receiver(&r))
                || !gemspec_help::is_assignment_method(name)
            {
                continue;
            }
            assigned.insert(name.strip_suffix(b"=").unwrap_or(name));
        }
        if assigned.is_empty() {
            return vec![];
        }
        // `indexed_assignment_method_declarations(root)`.
        nodes
            .calls()
            .filter_map(|(_, c)| help.indexed_assignment(&c))
            .filter(|ia| assigned.contains(ia.attribute))
            .map(|ia| {
                offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.to_string(),
                    ia.begin,
                    ia.end,
                    None,
                )
            })
            .collect()
    }
}

/// `RuboCop::Cop::GemspecHelp` (rubocop 1.92.3, `cop/mixin/gemspec_help.rb`)
/// on Prism's AST, for every `Gemspec` cop that includes it
/// (`AttributeAssignment`, `DependencyVersion`, `DuplicatedAssignment`,
/// `RequireMFA`, `RubyVersionGlobalsUsage`).
///
/// # API
///
/// | upstream | here |
/// |---|---|
/// | `gem_specification?(node)` (matcher) | [`gem_specification`] / [`gem_specification_call`] |
/// | `gem_specification(node)` (search, yields the block variable) | [`gem_specifications`] |
/// | `match_block_variable_name?(name)` | [`GemspecHelp::match_block_variable_name`] |
/// | `(lvar {#match_block_variable_name? :_1 :it})` | [`GemspecHelp::spec_receiver`] |
/// | `assignment_method_declarations(node)` | [`GemspecHelp::assignment_method_declarations`] |
/// | `indexed_assignment_method_declarations(node)` | [`GemspecHelp::indexed_assignment_method_declarations`] |
/// | `MethodIdentifierPredicates#assignment_method?` | [`is_assignment_method`] |
/// | `Node#literal?` | [`is_literal`] |
///
/// The searches take any Prism node and search it and its descendants in
/// Prism's visit order, which is Parser's pre-order (`each_node`) for these
/// shapes. To search from a Parser `block` node (`RequireMFA#on_block`), pass
/// the `CallNode` that carries the `BlockNode`.
///
/// Upstream quirks to keep in mind:
///
/// * `match_block_variable_name?` compares with the block variable of the
///   **first** `Gem::Specification.new` block in the file
///   (`gem_specification(processed_source.ast)` returns at the first
///   yield), whatever block the receiver is in, or outside any block; with
///   no such block it is false.
/// * `gem_specification(processed_source.ast)` *without* a block (as
///   `RubyVersionGlobalsUsage` calls it) returns an enumerator, which is
///   always truthy: it does not mean "the file has a gemspec block".
/// * `DuplicatedAssignment`'s `node.each_ancestor(:block)` sees only Parser
///   `block`s (not `numblock`/`itblock`/lambdas); in Prism terms the
///   `CallNode`s with a `BlockNode` with no numbered/`it` parameters (or none
///   at all) on the path down to the node, and not the call the node is the
///   receiver or an argument of unless that call has the literal block
///   (Parser's `block` wraps the `send`).
///
/// # Parser shapes over Prism
///
/// * `gem_specification?`: `(block (send (const (const {cbase nil?} :Gem)
///   :Specification) :new) (args (arg $_)) ...)`. A non-`&.` `CallNode`
///   `new` with no arguments (a `&blk` is a Parser argument, and then there
///   is no literal block anyway) on `Gem::Specification` / `::Gem::
///   Specification`, with a `BlockNode` whose parameters are exactly one
///   required parameter: no optional/rest/post/keyword/block parameter, no
///   block-locals (`;x`, Parser `shadowarg`s), a destructuring `|(a, b)|`
///   is an `mlhs`. `|spec,|` is `(args (arg :spec))` in Parser (Prism's
///   `ImplicitRestNode`), so it matches. Numbered/`it` blocks are
///   `numblock`/`itblock`, which do not.
/// * `lvar`: a `LocalVariableReadNode`, except a numbered parameter (`_1`)
///   when the target Ruby is below 2.7 (Parser then reads `_1` as a method
///   call); an `ItLocalVariableReadNode` is `(lvar :it)` only for target Ruby
///   3.4 and later (before, Parser has `(send nil :it)`). A local variable
///   that happens to be named `it` is always an `lvar`.
/// * `send` with a receiver: a non-`&.` `CallNode` with that receiver, and
///   the Parser `send`s Prism folds into other nodes: a multiple-assignment,
///   `for` or `rescue =>` target `a.b` ([`SendShape::CallTarget`],
///   `b=`, no arguments) and `a[i]` ([`SendShape::IndexTarget`], `[]=`
///   with the index arguments only), and the read of an operator assignment
///   `a.b op= v` / `a[i] op= v` (`Call*WriteNode`, `Index*WriteNode`:
///   [`SendShape::OpAssignRead`], `b` / `[]`).
/// * `indexed_assignment_method_declarations`: `(send (send (lvar ...) _)
///   :[]= literal? _)`. A non-`&.` `CallNode` `[]=` (`a.b['k'] = v`, or
///   `a.b.[]=('k', v)`) with exactly two Parser arguments (a `&blk`
///   counts), the first [`is_literal`], on a receiver that is a non-`&.`
///   `CallNode` without arguments or literal block (a literal block makes
///   it a Parser `block`, not a `send`) on a matching `lvar`. Multiple-
///   assignment targets `a.b['k'], x = ...` have only the index argument, so
///   they never match.
#[allow(dead_code)] // the API the other `Gemspec` ports share
pub mod gemspec_help {
    use crate::cops::util::{BlockKind, block_kind, has_parser_args, is_global_const, send_range};
    use ruby_prism::{
        BlockNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
        CallTargetNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode,
        IndexTargetNode, Node, Visit,
    };

    /// The target-Ruby facts the Parser shapes depend on.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Options {
        /// Target Ruby >= 2.7: `_1` is `(lvar :_1)`.
        pub numbered_parameters: bool,
        /// Target Ruby >= 3.4: `it` in a parameterless block is `(lvar :it)`.
        pub it_parameter: bool,
        /// Target Ruby <= 3.2: Parser lexes a sign followed by blanks and a
        /// number (`- 1`, `+ 1.5`) as one numeric literal; from 3.3 on it is
        /// `(send (int 1) :-@)`, as in Prism.
        pub spaced_signed_numbers: bool,
    }

    impl Options {
        pub fn from_config(config: &crate::config::Config) -> Options {
            let v = config.target_ruby_version();
            Options {
                numbered_parameters: v >= 2.7,
                it_parameter: config.it_block(),
                spaced_signed_numbers: v < 3.3,
            }
        }
    }

    /// A `Gem::Specification.new do |spec| ... end` block (a Parser `block`).
    pub struct GemSpecification<'pr> {
        /// The `new` call, which carries the block (Parser's `block` node and
        /// its `send` child).
        pub call: CallNode<'pr>,
        pub block: BlockNode<'pr>,
        /// The block variable (the matcher's capture).
        pub block_var: &'pr [u8],
    }

    /// `gem_specification?(node)` on any node; see [`gem_specification_call`].
    pub fn gem_specification<'pr>(node: &Node<'pr>) -> Option<GemSpecification<'pr>> {
        gem_specification_call(&node.as_call_node()?)
    }

    /// `gem_specification?(block)`, for the `CallNode` carrying the block:
    /// the block and its variable when it matches.
    pub fn gem_specification_call<'pr>(call: &CallNode<'pr>) -> Option<GemSpecification<'pr>> {
        if call.name().as_slice() != b"new"
            || call.is_safe_navigation()
            || call.arguments().is_some()
        {
            return None;
        }
        let block = call.block()?.as_block_node()?;
        let recv = call.receiver()?.as_constant_path_node()?;
        if recv.name()?.as_slice() != b"Specification"
            || !recv
                .parent()
                .is_some_and(|p| is_global_const(&p, &[b"Gem"]))
        {
            return None;
        }
        if block_kind(&block) != BlockKind::Block {
            return None;
        }
        let params = block.parameters()?.as_block_parameters_node()?;
        if params.locals().iter().next().is_some() {
            return None;
        }
        let p = params.parameters()?;
        let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
        if !rest_ok
            || p.optionals().iter().next().is_some()
            || p.posts().iter().next().is_some()
            || p.keywords().iter().next().is_some()
            || p.keyword_rest().is_some()
            || p.block().is_some()
        {
            return None;
        }
        let mut req = p.requireds().iter();
        let only = req.next()?;
        if req.next().is_some() {
            return None;
        }
        let block_var = only.as_required_parameter_node()?.name().as_slice();
        Some(GemSpecification {
            call: call.as_node().as_call_node()?,
            block,
            block_var,
        })
    }

    /// `gem_specification(node)` with a block: every match in `node` and its
    /// descendants, in Parser's pre-order.
    pub fn gem_specifications<'pr>(node: &Node<'pr>) -> Vec<GemSpecification<'pr>> {
        struct Search<'pr> {
            out: Vec<GemSpecification<'pr>>,
        }
        impl<'pr> Visit<'pr> for Search<'pr> {
            fn visit_call_node(&mut self, node: &CallNode<'pr>) {
                if let Some(g) = gem_specification_call(node) {
                    self.out.push(g);
                }
                ruby_prism::visit_call_node(self, node);
            }
        }
        let mut s = Search { out: vec![] };
        s.visit(node);
        s.out
    }

    /// `MethodIdentifierPredicates#assignment_method?`: ends in `=` and is
    /// not a comparison (`==`, `===`, `!=`, `<=`, `>=`).
    pub fn is_assignment_method(name: &[u8]) -> bool {
        name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=")
    }

    /// rubocop-ast's `Node#literal?` (`LITERALS`: `str dstr xstr int float
    /// sym dsym array hash regexp true irange erange complex rational regopt
    /// false nil`). `__FILE__`/`__LINE__` are Parser `str`/`int`
    /// (`__ENCODING__` is a `const`); a brace-less hash argument is a `hash`;
    /// `(1)` is a `begin`. `- 1` (a sign, blanks or comments, a number:
    /// Prism's `CallNode` `-@`/`+@` on a numeric node) is a numeric literal
    /// only with [`Options::spaced_signed_numbers`]; `- -1` and `1.-@` are
    /// always `send`s.
    pub fn is_literal(node: &Node<'_>, options: Options) -> bool {
        if options.spaced_signed_numbers
            && let Some(c) = node.as_call_node()
            && matches!(c.name().as_slice(), b"-@" | b"+@")
            && c.call_operator_loc().is_none()
            && c.arguments().is_none()
            && c.block().is_none()
            && let Some(r) = c.receiver()
            && is_numeric(&r)
            && r.location()
                .as_slice()
                .first()
                .is_some_and(u8::is_ascii_digit)
        {
            return true;
        }
        matches!(
            node,
            Node::StringNode { .. }
                | Node::InterpolatedStringNode { .. }
                | Node::XStringNode { .. }
                | Node::InterpolatedXStringNode { .. }
                | Node::IntegerNode { .. }
                | Node::FloatNode { .. }
                | Node::RationalNode { .. }
                | Node::ImaginaryNode { .. }
                | Node::SymbolNode { .. }
                | Node::InterpolatedSymbolNode { .. }
                | Node::ArrayNode { .. }
                | Node::HashNode { .. }
                | Node::KeywordHashNode { .. }
                | Node::RegularExpressionNode { .. }
                | Node::InterpolatedRegularExpressionNode { .. }
                | Node::TrueNode { .. }
                | Node::FalseNode { .. }
                | Node::NilNode { .. }
                | Node::RangeNode { .. }
                | Node::SourceFileNode { .. }
                | Node::SourceLineNode { .. }
        )
    }

    fn is_numeric(node: &Node<'_>) -> bool {
        matches!(
            node,
            Node::IntegerNode { .. }
                | Node::FloatNode { .. }
                | Node::RationalNode { .. }
                | Node::ImaginaryNode { .. }
        )
    }

    /// Which Prism node a Parser `send` came from.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum SendShape {
        /// A `CallNode`.
        Call,
        /// A `CallTargetNode` (`a.b, c = ...`): `b=` with no arguments.
        CallTarget,
        /// An `IndexTargetNode` (`a[i], c = ...`): `[]=` with the index
        /// arguments only.
        IndexTarget,
        /// The read inside `a.b op= v` / `a[i] op= v` (`Call*WriteNode`,
        /// `Index*WriteNode`): `b` / `[]`.
        OpAssignRead,
    }

    /// One `assignment_method_declarations` match: a Parser `send` on a
    /// gemspec receiver.
    pub struct SpecSend<'pr> {
        /// The Prism node (`CallNode`, `CallTargetNode`, `IndexTargetNode`,
        /// or a `Call*WriteNode` / `Index*WriteNode`).
        pub node: Node<'pr>,
        pub shape: SendShape,
        /// `method_name`.
        pub method_name: &'pr [u8],
        /// The `send`'s expression range (bytes into the raw source).
        pub begin: usize,
        pub end: usize,
    }

    /// One `indexed_assignment_method_declarations` match:
    /// `spec.<attribute>[key] = value`.
    pub struct IndexedAssignment<'pr> {
        /// The `[]=` call.
        pub call: CallNode<'pr>,
        /// The receiver call (`node.children.first`).
        pub inner: CallNode<'pr>,
        /// `node.children.first.method_name`.
        pub attribute: &'pr [u8],
        /// `node.first_argument` (a literal).
        pub key: Node<'pr>,
        /// The second Parser argument (a `BlockArgumentNode` for
        /// `a.b.[]=('k', &blk)`).
        pub value: Node<'pr>,
        /// The `send`'s expression range.
        pub begin: usize,
        pub end: usize,
    }

    /// The mixin bound to one file: the first gemspec block's variable.
    #[derive(Debug, Clone, Copy)]
    pub struct GemspecHelp<'pr> {
        pub options: Options,
        /// The block variable of the first `Gem::Specification.new` block in
        /// the file, if any.
        pub block_var: Option<&'pr [u8]>,
    }

    impl<'pr> GemspecHelp<'pr> {
        /// `root` is `processed_source.ast` (the `ProgramNode`).
        pub fn new(root: &Node<'pr>, options: Options) -> GemspecHelp<'pr> {
            let block_var = gem_specifications(root).first().map(|g| g.block_var);
            GemspecHelp { options, block_var }
        }

        /// `match_block_variable_name?(name)`.
        pub fn match_block_variable_name(&self, name: &[u8]) -> bool {
            self.block_var == Some(name)
        }

        /// The name of the Parser `lvar` `node` is, if it is one.
        pub fn lvar_name(&self, node: &Node<'pr>) -> Option<&'pr [u8]> {
            if let Some(l) = node.as_local_variable_read_node() {
                let name = l.name().as_slice();
                let numbered = name.len() == 2 && name[0] == b'_' && matches!(name[1], b'1'..=b'9');
                return (!numbered || self.options.numbered_parameters).then_some(name);
            }
            if node.as_it_local_variable_read_node().is_some() && self.options.it_parameter {
                return Some(b"it");
            }
            None
        }

        /// `(lvar {#match_block_variable_name? :_1 :it})`.
        pub fn spec_receiver(&self, node: &Node<'pr>) -> bool {
            self.lvar_name(node)
                .is_some_and(|n| n == b"_1" || n == b"it" || self.match_block_variable_name(n))
        }

        /// `assignment_method_declarations(node)`: `(send (lvar {...}) _
        /// ...)` in `node` and its descendants, in pre-order. Filter with
        /// [`is_assignment_method`] for `.select(&:assignment_method?)`.
        pub fn assignment_method_declarations(&self, node: &Node<'pr>) -> Vec<SpecSend<'pr>> {
            let mut s = SendSearch {
                help: self,
                out: vec![],
            };
            s.visit(node);
            s.out
        }

        /// `indexed_assignment_method_declarations(node)`: `(send (send
        /// (lvar {...}) _) :[]= literal? _)` in `node` and its descendants,
        /// in pre-order.
        pub fn indexed_assignment_method_declarations(
            &self,
            node: &Node<'pr>,
        ) -> Vec<IndexedAssignment<'pr>> {
            let mut s = IndexedSearch {
                help: self,
                out: vec![],
            };
            s.visit(node);
            s.out
        }

        /// One `indexed_assignment_method_declarations` candidate.
        pub fn indexed_assignment(&self, call: &CallNode<'pr>) -> Option<IndexedAssignment<'pr>> {
            if call.name().as_slice() != b"[]=" || call.is_safe_navigation() {
                return None;
            }
            let inner = call.receiver()?.as_call_node()?;
            if inner.is_safe_navigation() || has_parser_args(&inner) || inner.block().is_some() {
                return None;
            }
            if !self.spec_receiver(&inner.receiver()?) {
                return None;
            }
            let mut args: Vec<Node<'pr>> = call
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            args.extend(
                call.block()
                    .filter(|b| b.as_block_argument_node().is_some()),
            );
            if args.len() != 2 || !is_literal(&args[0], self.options) {
                return None;
            }
            let (begin, end) = send_range(call);
            let value = args.pop()?;
            let key = args.pop()?;
            Some(IndexedAssignment {
                call: call.as_node().as_call_node()?,
                attribute: inner.name().as_slice(),
                inner,
                key,
                value,
                begin,
                end,
            })
        }
    }

    struct SendSearch<'h, 'pr> {
        help: &'h GemspecHelp<'pr>,
        out: Vec<SpecSend<'pr>>,
    }

    impl<'pr> SendSearch<'_, 'pr> {
        fn push(
            &mut self,
            node: Node<'pr>,
            shape: SendShape,
            receiver: Option<Node<'pr>>,
            safe_nav: bool,
            method_name: &'pr [u8],
            range: (usize, usize),
        ) {
            if safe_nav || !receiver.is_some_and(|r| self.help.spec_receiver(&r)) {
                return;
            }
            self.out.push(SpecSend {
                node,
                shape,
                method_name,
                begin: range.0,
                end: range.1,
            });
        }
    }

    fn start(n: &Node<'_>) -> usize {
        n.location().start() as usize
    }

    macro_rules! call_op_write {
        ($fn:ident, $ty:ident, $walk:ident) => {
            fn $fn(&mut self, node: &$ty<'pr>) {
                let end = node
                    .message_loc()
                    .map_or(node.location().end() as usize, |m| m.end() as usize);
                self.push(
                    node.as_node(),
                    SendShape::OpAssignRead,
                    node.receiver(),
                    node.is_safe_navigation(),
                    node.read_name().as_slice(),
                    (node.location().start() as usize, end),
                );
                ruby_prism::$walk(self, node);
            }
        };
    }

    macro_rules! index_op_write {
        ($fn:ident, $ty:ident, $walk:ident) => {
            fn $fn(&mut self, node: &$ty<'pr>) {
                self.push(
                    node.as_node(),
                    SendShape::OpAssignRead,
                    node.receiver(),
                    node.is_safe_navigation(),
                    b"[]",
                    (
                        node.location().start() as usize,
                        node.closing_loc().end() as usize,
                    ),
                );
                ruby_prism::$walk(self, node);
            }
        };
    }

    impl<'pr> Visit<'pr> for SendSearch<'_, 'pr> {
        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            self.push(
                node.as_node(),
                SendShape::Call,
                node.receiver(),
                node.is_safe_navigation(),
                node.name().as_slice(),
                send_range(node),
            );
            ruby_prism::visit_call_node(self, node);
        }

        fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
            let recv = node.receiver();
            let range = (start(&recv), node.location().end() as usize);
            self.push(
                node.as_node(),
                SendShape::CallTarget,
                Some(recv),
                node.is_safe_navigation(),
                node.name().as_slice(),
                range,
            );
            ruby_prism::visit_call_target_node(self, node);
        }

        fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
            let recv = node.receiver();
            let range = (start(&recv), node.location().end() as usize);
            self.push(
                node.as_node(),
                SendShape::IndexTarget,
                Some(recv),
                false,
                b"[]=",
                range,
            );
            ruby_prism::visit_index_target_node(self, node);
        }

        call_op_write!(
            visit_call_operator_write_node,
            CallOperatorWriteNode,
            visit_call_operator_write_node
        );
        call_op_write!(
            visit_call_or_write_node,
            CallOrWriteNode,
            visit_call_or_write_node
        );
        call_op_write!(
            visit_call_and_write_node,
            CallAndWriteNode,
            visit_call_and_write_node
        );
        index_op_write!(
            visit_index_operator_write_node,
            IndexOperatorWriteNode,
            visit_index_operator_write_node
        );
        index_op_write!(
            visit_index_or_write_node,
            IndexOrWriteNode,
            visit_index_or_write_node
        );
        index_op_write!(
            visit_index_and_write_node,
            IndexAndWriteNode,
            visit_index_and_write_node
        );
    }

    struct IndexedSearch<'h, 'pr> {
        help: &'h GemspecHelp<'pr>,
        out: Vec<IndexedAssignment<'pr>>,
    }

    impl<'pr> Visit<'pr> for IndexedSearch<'_, 'pr> {
        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            if let Some(ia) = self.help.indexed_assignment(node) {
                self.out.push(ia);
            }
            ruby_prism::visit_call_node(self, node);
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const NEW: Options = Options {
            numbered_parameters: true,
            it_parameter: true,
            spaced_signed_numbers: false,
        };
        const OLD: Options = Options {
            numbered_parameters: false,
            it_parameter: false,
            spaced_signed_numbers: true,
        };

        fn with<T>(src: &str, f: impl FnOnce(&Node<'_>) -> T) -> T {
            let parse = ruby_prism::parse(src.as_bytes());
            assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
            f(&parse.node())
        }

        fn block_vars(src: &str) -> Vec<String> {
            with(src, |root| {
                gem_specifications(root)
                    .iter()
                    .map(|g| String::from_utf8_lossy(g.block_var).into_owned())
                    .collect()
            })
        }

        fn sends(src: &str, opts: Options) -> Vec<(String, SendShape, String)> {
            with(src, |root| {
                let h = GemspecHelp::new(root, opts);
                h.assignment_method_declarations(root)
                    .iter()
                    .map(|s| {
                        (
                            String::from_utf8_lossy(s.method_name).into_owned(),
                            s.shape,
                            src[s.begin..s.end].to_string(),
                        )
                    })
                    .collect()
            })
        }

        fn indexed(src: &str, opts: Options) -> Vec<(String, String)> {
            with(src, |root| {
                let h = GemspecHelp::new(root, opts);
                h.indexed_assignment_method_declarations(root)
                    .iter()
                    .map(|i| {
                        (
                            String::from_utf8_lossy(i.attribute).into_owned(),
                            src[i.begin..i.end].to_string(),
                        )
                    })
                    .collect()
            })
        }

        #[test]
        fn gem_specification_shapes() {
            assert_eq!(block_vars("Gem::Specification.new do |spec| end"), ["spec"]);
            assert_eq!(block_vars("::Gem::Specification.new { |s| }"), ["s"]);
            assert_eq!(block_vars("Gem::Specification.new() { |s,| }"), ["s"]);
            for no in [
                "Gem::Specification.new { |a, b| }",
                "Gem::Specification.new { |a = 1| }",
                "Gem::Specification.new { |*a| }",
                "Gem::Specification.new { |a; b| }",
                "Gem::Specification.new { |(a)| }",
                "Gem::Specification.new { |a, &b| }",
                "Gem::Specification.new { |a, k:| }",
                "Gem::Specification.new { || }",
                "Gem::Specification.new { }",
                "Gem::Specification.new { _1 }",
                "Gem::Specification.new { it }",
                "Gem::Specification.new('x') { |s| }",
                "Gem::Specification&.new { |s| }",
                "Specification.new { |s| }",
                "X::Gem::Specification.new { |s| }",
                "Gem::Specification.build { |s| }",
                "Gem::Specification.new(&b)",
            ] {
                assert!(block_vars(no).is_empty(), "{no}");
            }
            // Pre-order: the outer block first.
            assert_eq!(
                block_vars(
                    "Gem::Specification.new do |a|\n  Gem::Specification.new { |b| }\nend\nGem::Specification.new { |c| }"
                ),
                ["a", "b", "c"]
            );
        }

        #[test]
        fn first_block_variable_only() {
            let src = "Gem::Specification.new { |a| }\nGem::Specification.new { |b| b.name = 1; a.name = 2 }\n";
            let got = sends(&format!("a = b = 1\n{src}"), NEW);
            assert_eq!(
                got,
                [("name=".into(), SendShape::Call, "a.name = 2".into())]
            );
            // Outside any block, and with no gemspec block nothing matches.
            assert_eq!(sends("spec = 1; spec.x = 1", NEW), []);
            assert_eq!(
                sends(
                    "spec = 1; spec.x = 1\nGem::Specification.new { |spec| }",
                    NEW
                )
                .len(),
                1
            );
        }

        #[test]
        fn receivers() {
            assert_eq!(sends("x { _1.a = 1 }", NEW).len(), 1);
            assert_eq!(sends("x { _1.a = 1 }", OLD), []);
            assert_eq!(sends("x { it.a = 1 }", NEW).len(), 1);
            assert_eq!(sends("x { it.a = 1 }", OLD), []);
            // A real local named `it` is always an `lvar`.
            assert_eq!(sends("it = 1; it.a = 1", OLD).len(), 1);
            // Method calls and `&.` are not matches.
            assert_eq!(sends("Gem::Specification.new { |s| }; s.a = 1", NEW), []);
            assert_eq!(sends("Gem::Specification.new { |s| s&.a = 1 }", NEW), []);
        }

        #[test]
        fn send_shapes() {
            let src = "Gem::Specification.new do |s|\n  s.a, s[0], s.m['k'] = 1\n  s.b ||= 1\n  s[1] += 2\n  s.c\n  s[2] = 3\nend";
            assert_eq!(
                sends(src, NEW),
                [
                    ("a=".into(), SendShape::CallTarget, "s.a".into()),
                    ("[]=".into(), SendShape::IndexTarget, "s[0]".into()),
                    ("m".into(), SendShape::Call, "s.m".into()),
                    ("b".into(), SendShape::OpAssignRead, "s.b".into()),
                    ("[]".into(), SendShape::OpAssignRead, "s[1]".into()),
                    ("c".into(), SendShape::Call, "s.c".into()),
                    ("[]=".into(), SendShape::Call, "s[2] = 3".into()),
                ]
            );
        }

        #[test]
        fn indexed_assignments() {
            let ok = "Gem::Specification.new do |s|\n  s.metadata['k'] = 'v'\n  s.authors[0] = <<~A\n    x\n  A\n  s.m.[]=(:k, 1)\n  s.r[1..2] = 3\n  s.f[__FILE__] = 4\nend";
            let got: Vec<String> = indexed(ok, NEW).into_iter().map(|(a, _)| a).collect();
            assert_eq!(got, ["metadata", "authors", "m", "r", "f"]);
            assert_eq!(
                indexed(ok, NEW)[1].1,
                "s.authors[0] = <<~A",
                "a heredoc value ends at its opener"
            );
            for no in [
                "s.m[k] = 1",
                "s.m[K] = 1",
                "s.m[(1)] = 1",
                "s.m[- 1] = 1",
                "s.m[__ENCODING__] = 1",
                "s.m['a', 'b'] = 1",
                "s.m&.[]=('a', 1)",
                "s&.m['a'] = 1",
                "s.m(1)['a'] = 1",
                "s.m { }['a'] = 1",
                "s.m['a'] ||= 1",
                "s.m['a'], x = 1",
                "s['a'] = 1",
                "s.m.n['a'] = 1",
            ] {
                let src = format!("Gem::Specification.new {{ |s| {no} }}");
                assert_eq!(indexed(&src, NEW), [], "{no}");
            }
            assert_eq!(indexed("x { _1.m['a'] = 1 }", NEW).len(), 1);
            assert_eq!(indexed("x { it.m['a'] = 1 }", OLD), []);
            let signed = "Gem::Specification.new { |s| s.m[- 1] = 1; s.m[+\n1.5r] = 1; s.m[- -1] = 1; s.m[1.-@] = 1 }";
            assert_eq!(indexed(signed, OLD).len(), 2);
            assert_eq!(indexed(signed, NEW), []);
        }

        #[test]
        fn predicates() {
            for yes in [&b"a="[..], b"[]="] {
                assert!(is_assignment_method(yes));
            }
            for no in [&b"=="[..], b"===", b"!=", b"<=", b">=", b"a", b"=~"] {
                assert!(!is_assignment_method(no));
            }
        }
    }
}
