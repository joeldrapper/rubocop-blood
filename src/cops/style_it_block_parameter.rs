//! `Style/ItBlockParameter`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) only runs for target Ruby >= 3.4, where the
//! default `ParserEngine` is Prism's translation to Parser shapes: a block
//! whose Prism parameters are `NumberedParametersNode` is a `numblock`, one
//! with `ItParametersNode` an `itblock`, any other a `block`.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser block node wraps its send: its range is the Prism `CallNode`
//!   (`SuperNode`, `ForwardingSuperNode`) holding the `BlockNode`, or the
//!   `LambdaNode`. Its ancestors (for `it_argument_in_scope?`) are the blocks
//!   whose call holds it anywhere, receiver and arguments included.
//! * `block_variables` is `body.each_descendant(:lvar)`: a body that is a
//!   lone `lvar` statement is not its own descendant, so `foo { _1 }` and
//!   `foo { |x| x }` give no offense (an upstream quirk, reproduced).
//! * `lvar` is `LocalVariableReadNode` and `ItLocalVariableReadNode`. An
//!   omitted hash value (`{x:}`) is an `ImplicitNode`; its `lvar` is the
//!   label without the colon, and the colon is the pair's operator.
//! * Definitions (`lvasgn`, `match_var`, `match_with_lvasgn`) are the
//!   `LocalVariable*WriteNode`s (the operator forms' `lvasgn` is the name
//!   only), `LocalVariableTargetNode`s, and `MatchWriteNode` (its range is
//!   the whole match, its names the capture targets).
//! * `ArgsNode#argument_list` is every argument node below the args,
//!   including those of a lambda in a default value.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    AssocNode, BlockNode, BlockParametersNode, CallNode, ClassNode, DefNode, ForwardingSuperNode,
    ItLocalVariableReadNode, LambdaNode, LocalVariableAndWriteNode, LocalVariableOperatorWriteNode,
    LocalVariableOrWriteNode, LocalVariableReadNode, LocalVariableTargetNode,
    LocalVariableWriteNode, MatchWriteNode, ModuleNode, Node, SingletonClassNode, SuperNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ItBlockParameter";

const MSG_USE_IT_PARAMETER: &str = "Use `it` block parameter.";
const MSG_AVOID_IT_PARAMETER: &str = "Avoid using `it` block parameter.";
const MSG_AVOID_IT_PARAMETER_MULTILINE: &str =
    "Avoid using `it` block parameter for multi-line blocks.";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    AllowSingleLine,
    OnlyNumberedParameters,
    Always,
    Disallow,
}

pub struct Cfg {
    pub style: Style,
    /// `Config#it_block`: `it` blocks are `itblock`s (parser_whitequark's
    /// `Ruby34` makes them plain blocks without arguments).
    pub itblock: bool,
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ItBlockParameter),
    notes: "verified 0 diffs: spec corpus (4 styles, 3.3/3.4), 5 default repos, 4 styles at Ruby 3.4 (+parser_prism) on rails/mastodon/discourse (56k offenses with always), 3.3/2.7, -a/-A spec+repos+3.4 variants, edge files (CRLF, BOM, multibyte, tabs, heredocs, &., numbered/it blocks, lambdas); quirk kept: a lone-variable body like `foo { _1 }` is not reported",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ItBlockParameter;

impl super::NativeCop for ItBlockParameter {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) => s.as_str(),
            v => return Err(format!("unsupported EnforcedStyle {v:?}")),
        };
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(items)) => items,
            v => return Err(format!("unsupported SupportedStyles {v:?}")),
        };
        if !supported.iter().all(|i| matches!(i, Value::Str(_)))
            || !supported.iter().any(|i| i.as_str() == Some(style))
        {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style {
            "allow_single_line" => Style::AllowSingleLine,
            "only_numbered_parameters" => Style::OnlyNumberedParameters,
            "always" => Style::Always,
            "disallow" => Style::Disallow,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        Ok(Box::new(Cfg {
            style,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            &file.parse.node(),
            self.style,
            self.itblock,
        )
    }
}

/// Runs the cop over one parsed file.
pub fn check(src: &[u8], root: &Node<'_>, style: Style, itblock: bool) -> Vec<Offense> {
    let mut defs = Definitions {
        scopes: vec![],
        out: vec![],
    };
    defs.visit(root);
    let it_defs = defs
        .out
        .into_iter()
        .filter(|d| d.name == b"it")
        .map(|d| (d.scope, d.begin, d.end))
        .collect();
    let mut checker = Checker {
        src,
        style,
        itblock,
        it_defs,
        scopes: vec![],
        blocks: vec![],
        offenses: vec![],
        seen: HashSet::new(),
    };
    checker.visit(root);
    checker.offenses
}

/// A scope node (`def`, `defs`, `class`, `module`, `sclass`), identified by
/// its start offset.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Scope {
    id: usize,
    /// A `def` whose arguments include one named `it`.
    def_with_it_arg: bool,
}

struct Definition {
    scope: Option<usize>,
    name: Vec<u8>,
    begin: usize,
    end: usize,
}

/// `variable_definitions`: every `lvasgn`, `match_var` and
/// `match_with_lvasgn` name, with its node's nearest scope and range.
struct Definitions {
    scopes: Vec<usize>,
    out: Vec<Definition>,
}

impl Definitions {
    fn add(&mut self, name: &[u8], begin: usize, end: usize) {
        self.out.push(Definition {
            scope: self.scopes.last().copied(),
            name: name.to_vec(),
            begin,
            end,
        });
    }

    fn scoped(&mut self, id: usize, f: impl FnOnce(&mut Self)) {
        self.scopes.push(id);
        f(self);
        self.scopes.pop();
    }
}

impl<'pr> Visit<'pr> for Definitions {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.scoped(node.location().start() as usize, |v| {
            ruby_prism::visit_def_node(v, node)
        });
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.scoped(node.location().start() as usize, |v| {
            ruby_prism::visit_class_node(v, node)
        });
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.scoped(node.location().start() as usize, |v| {
            ruby_prism::visit_module_node(v, node)
        });
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.scoped(node.location().start() as usize, |v| {
            ruby_prism::visit_singleton_class_node(v, node)
        });
    }

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        let loc = node.location();
        self.add(
            node.name().as_slice(),
            loc.start() as usize,
            loc.end() as usize,
        );
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        let loc = node.name_loc();
        self.add(
            node.name().as_slice(),
            loc.start() as usize,
            loc.end() as usize,
        );
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        let loc = node.name_loc();
        self.add(
            node.name().as_slice(),
            loc.start() as usize,
            loc.end() as usize,
        );
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        let loc = node.name_loc();
        self.add(
            node.name().as_slice(),
            loc.start() as usize,
            loc.end() as usize,
        );
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        let loc = node.location();
        self.add(
            node.name().as_slice(),
            loc.start() as usize,
            loc.end() as usize,
        );
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        let loc = node.location();
        for target in &node.targets() {
            if let Some(t) = target.as_local_variable_target_node() {
                self.add(
                    t.name().as_slice(),
                    loc.start() as usize,
                    loc.end() as usize,
                );
            }
        }
        // The targets are not definitions of their own.
        self.visit_call_node(&node.call());
    }
}

/// A Parser `block` ancestor: its nearest scope and whether its
/// `argument_list` has an argument named `it`.
struct BlockFrame {
    scope: Option<usize>,
    it_arg: bool,
}

struct Checker<'a> {
    src: &'a [u8],
    style: Style,
    itblock: bool,
    /// `it_variable_definitions`: (nearest scope, begin, end).
    it_defs: Vec<(Option<usize>, usize, usize)>,
    scopes: Vec<Scope>,
    blocks: Vec<BlockFrame>,
    offenses: Vec<Offense>,
    /// RuboCop drops a second offense at an already reported range.
    seen: HashSet<(usize, usize)>,
}

/// A Parser block node in Prism terms.
struct Block<'pr> {
    /// The Parser node's range (the call with its block, or the lambda).
    begin: usize,
    end: usize,
    parameters: Option<Node<'pr>>,
    body: Option<Node<'pr>>,
    /// `loc.begin` (`{` / `do`) and `loc.end`.
    opening: (usize, usize),
    closing: (usize, usize),
}

impl<'pr> Block<'pr> {
    fn of_block_node(begin: usize, end: usize, node: &BlockNode<'pr>) -> Block<'pr> {
        let o = node.opening_loc();
        let c = node.closing_loc();
        Block {
            begin,
            end,
            parameters: node.parameters(),
            body: node.body(),
            opening: (o.start() as usize, o.end() as usize),
            closing: (c.start() as usize, c.end() as usize),
        }
    }

    fn of_lambda(node: &LambdaNode<'pr>) -> Block<'pr> {
        let loc = node.location();
        let o = node.opening_loc();
        let c = node.closing_loc();
        Block {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            parameters: node.parameters(),
            body: node.body(),
            opening: (o.start() as usize, o.end() as usize),
            closing: (c.start() as usize, c.end() as usize),
        }
    }
}

impl Checker<'_> {
    fn nearest_scope(&self) -> Option<usize> {
        self.scopes.last().map(|s| s.id)
    }

    /// The Parser callbacks for one block, called with the ancestor stacks
    /// of the block's own node.
    fn on_any_block(&mut self, block: &Block<'_>) {
        match &block.parameters {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                let max = p.as_numbered_parameters_node().unwrap().maximum();
                self.on_numblock(block, max)
            }
            Some(p) if p.as_it_parameters_node().is_some() && self.itblock => {
                self.on_itblock(block)
            }
            _ => self.on_block(block),
        }
    }

    fn on_block(&mut self, block: &Block<'_>) {
        if self.style != Style::Always {
            return;
        }
        let Some(params) = block
            .parameters
            .as_ref()
            .and_then(|p| p.as_block_parameters_node())
        else {
            return;
        };
        let Some(arg) = single_plain_arg(&params) else {
            return;
        };
        let name = &self.src[arg.0..arg.1];
        if self.keep_parameter_name(block.body.as_ref(), name) {
            return;
        }
        let args_loc = params.location();
        let args = (args_loc.start() as usize, args_loc.end() as usize);
        for var in self.find_block_variables(block, name) {
            let mut edits = vec![edit(args.0, args.1, b"")];
            match var.pair_operator {
                Some((b, e)) => edits.push(edit(b, e, b": it")),
                None => edits.push(edit(var.begin, var.end, b"it")),
            }
            self.add(var.begin, var.end, MSG_USE_IT_PARAMETER, Some(edits));
        }
    }

    fn on_numblock(&mut self, block: &Block<'_>, maximum: u8) {
        if self.style == Style::Disallow || maximum != 1 {
            return;
        }
        for var in self.find_block_variables(block, b"_1") {
            let edits = vec![edit(var.begin, var.end, b"it")];
            self.add(var.begin, var.end, MSG_USE_IT_PARAMETER, Some(edits));
        }
    }

    fn on_itblock(&mut self, block: &Block<'_>) {
        match self.style {
            Style::AllowSingleLine => {
                let line = |b: usize| self.src[..b].iter().filter(|&&c| c == b'\n').count();
                if line(block.opening.0) == line(block.closing.0) {
                    return;
                }
                self.add(
                    block.begin,
                    block.end,
                    MSG_AVOID_IT_PARAMETER_MULTILINE,
                    None,
                );
            }
            Style::Disallow => {
                for var in self.find_block_variables(block, b"it") {
                    self.add(var.begin, var.end, MSG_AVOID_IT_PARAMETER, None);
                }
            }
            _ => {}
        }
    }

    fn add(&mut self, begin: usize, end: usize, msg: &str, edits: Option<Vec<Edit>>) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            begin,
            end,
            edits,
        ));
    }

    fn find_block_variables(&self, block: &Block<'_>, name: &[u8]) -> Vec<Var> {
        let Some(body) = &block.body else {
            return vec![];
        };
        if self.it_variable_in_scope(block) {
            return vec![];
        }
        let ranges = inner_block_ranges(body);
        block_variables(self.src, body, name)
            .into_iter()
            .filter(|v| !ranges.iter().any(|r| contains(*r, (v.begin, v.end))))
            .collect()
    }

    fn it_variable_in_scope(&self, block: &Block<'_>) -> bool {
        let scope = self.nearest_scope();
        let it_argument = self.blocks.iter().any(|b| b.scope == scope && b.it_arg)
            || self.scopes.last().is_some_and(|s| s.def_with_it_arg);
        if it_argument {
            return true;
        }
        self.it_defs.iter().any(|&(s, b, e)| {
            s == scope && (b < block.begin || contains((block.begin, block.end), (b, e)))
        })
    }

    fn keep_parameter_name(&self, body: Option<&Node<'_>>, name: &[u8]) -> bool {
        let Some(body) = body else {
            return false;
        };
        // `used_within_inner_block?`
        let ranges = inner_block_ranges(body);
        if block_variables(self.src, body, name)
            .iter()
            .any(|v| ranges.iter().any(|r| contains(*r, (v.begin, v.end))))
        {
            return true;
        }
        // `reassigned?`
        let mut defs = Definitions {
            scopes: vec![],
            out: vec![],
        };
        defs.visit(body);
        defs.out.iter().any(|d| d.name == name)
    }

    /// Visits a call (or `super`) that may carry a literal block: the
    /// block's callbacks run with the call's ancestors, and the call's
    /// receiver, arguments and block all lie inside the Parser block.
    fn with_block<'pr>(
        &mut self,
        node_loc: ruby_prism::Location<'pr>,
        block: Option<BlockNode<'pr>>,
        visit: impl FnOnce(&mut Self),
    ) {
        let Some(block) = block else {
            visit(self);
            return;
        };
        let b = Block::of_block_node(node_loc.start() as usize, node_loc.end() as usize, &block);
        self.enter_block(&b, visit);
    }

    fn enter_block(&mut self, b: &Block<'_>, visit: impl FnOnce(&mut Self)) {
        self.on_any_block(b);
        let it_arg = b
            .parameters
            .as_ref()
            .and_then(|p| p.as_block_parameters_node())
            .is_some_and(|p| has_it_argument(&p.as_node()));
        self.blocks.push(BlockFrame {
            scope: self.nearest_scope(),
            it_arg,
        });
        visit(self);
        self.blocks.pop();
    }

    fn scoped(&mut self, scope: Scope, visit: impl FnOnce(&mut Self)) {
        self.scopes.push(scope);
        visit(self);
        self.scopes.pop();
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let block = node.block().and_then(|b| b.as_block_node());
        self.with_block(node.location(), block, |v| {
            ruby_prism::visit_call_node(v, node)
        });
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let block = node.block().and_then(|b| b.as_block_node());
        self.with_block(node.location(), block, |v| {
            ruby_prism::visit_super_node(v, node)
        });
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        self.with_block(node.location(), node.block(), |v| {
            ruby_prism::visit_forwarding_super_node(v, node)
        });
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let b = Block::of_lambda(node);
        self.enter_block(&b, |v| ruby_prism::visit_lambda_node(v, node));
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let scope = Scope {
            id: node.location().start() as usize,
            def_with_it_arg: node
                .parameters()
                .is_some_and(|p| has_it_argument(&p.as_node())),
        };
        self.scoped(scope, |v| ruby_prism::visit_def_node(v, node));
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let scope = plain_scope(node.location().start() as usize);
        self.scoped(scope, |v| ruby_prism::visit_class_node(v, node));
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        let scope = plain_scope(node.location().start() as usize);
        self.scoped(scope, |v| ruby_prism::visit_module_node(v, node));
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        let scope = plain_scope(node.location().start() as usize);
        self.scoped(scope, |v| ruby_prism::visit_singleton_class_node(v, node));
    }
}

fn plain_scope(id: usize) -> Scope {
    Scope {
        id,
        def_with_it_arg: false,
    }
}

fn edit(begin: usize, end: usize, replacement: &[u8]) -> Edit {
    Edit {
        begin,
        end,
        replacement: replacement.to_vec(),
        replacement_json: None,
    }
}

/// `Parser::Source::Range#contains?`.
fn contains(outer: (usize, usize), inner: (usize, usize)) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

/// `node.arguments.one? && node.first_argument.arg_type?`: the range of
/// that single required positional parameter's name.
fn single_plain_arg(params: &BlockParametersNode<'_>) -> Option<(usize, usize)> {
    if params.locals().iter().next().is_some() {
        return None;
    }
    let p = params.parameters()?;
    let mut requireds = p.requireds().iter();
    let first = requireds.next()?.as_required_parameter_node()?;
    if requireds.next().is_some()
        || p.optionals().iter().next().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
    {
        return None;
    }
    let loc = first.location();
    Some((loc.start() as usize, loc.end() as usize))
}

/// Whether `argument_list` (every argument node below the args node) has
/// one named `it`.
fn has_it_argument(params: &Node<'_>) -> bool {
    struct Finder(bool);
    impl Finder {
        fn check(&mut self, name: Option<ruby_prism::ConstantId<'_>>) {
            if name.is_some_and(|n| n.as_slice() == b"it") {
                self.0 = true;
            }
        }
    }
    impl<'pr> Visit<'pr> for Finder {
        fn visit_required_parameter_node(&mut self, n: &ruby_prism::RequiredParameterNode<'pr>) {
            self.check(Some(n.name()));
        }
        fn visit_optional_parameter_node(&mut self, n: &ruby_prism::OptionalParameterNode<'pr>) {
            self.check(Some(n.name()));
            ruby_prism::visit_optional_parameter_node(self, n);
        }
        fn visit_rest_parameter_node(&mut self, n: &ruby_prism::RestParameterNode<'pr>) {
            self.check(n.name());
        }
        fn visit_required_keyword_parameter_node(
            &mut self,
            n: &ruby_prism::RequiredKeywordParameterNode<'pr>,
        ) {
            self.check(Some(n.name()));
        }
        fn visit_optional_keyword_parameter_node(
            &mut self,
            n: &ruby_prism::OptionalKeywordParameterNode<'pr>,
        ) {
            self.check(Some(n.name()));
            ruby_prism::visit_optional_keyword_parameter_node(self, n);
        }
        fn visit_keyword_rest_parameter_node(
            &mut self,
            n: &ruby_prism::KeywordRestParameterNode<'pr>,
        ) {
            self.check(n.name());
        }
        fn visit_block_parameter_node(&mut self, n: &ruby_prism::BlockParameterNode<'pr>) {
            self.check(n.name());
        }
        fn visit_block_local_variable_node(&mut self, n: &ruby_prism::BlockLocalVariableNode<'pr>) {
            self.check(Some(n.name()));
        }
    }
    let mut f = Finder(false);
    f.visit(params);
    f.0
}

/// `inner_block_ranges`: `loc.begin.join(loc.end)` of every block in the
/// body, the body included.
fn inner_block_ranges(body: &Node<'_>) -> Vec<(usize, usize)> {
    struct Ranges(Vec<(usize, usize)>);
    impl<'pr> Visit<'pr> for Ranges {
        fn visit_block_node(&mut self, n: &BlockNode<'pr>) {
            self.0.push((
                n.opening_loc().start() as usize,
                n.closing_loc().end() as usize,
            ));
            ruby_prism::visit_block_node(self, n);
        }
        fn visit_lambda_node(&mut self, n: &LambdaNode<'pr>) {
            self.0.push((
                n.opening_loc().start() as usize,
                n.closing_loc().end() as usize,
            ));
            ruby_prism::visit_lambda_node(self, n);
        }
    }
    let mut r = Ranges(vec![]);
    r.visit(body);
    r.0
}

/// An `lvar` node.
struct Var {
    begin: usize,
    end: usize,
    /// The pair's operator (`:`) when the `lvar` is an omitted hash value.
    pair_operator: Option<(usize, usize)>,
}

/// `block_variables`: the `lvar` descendants of `body` whose source is
/// `name`.
fn block_variables(src: &[u8], body: &Node<'_>, name: &[u8]) -> Vec<Var> {
    struct Lvars<'s> {
        src: &'s [u8],
        name: &'s [u8],
        /// A body that is itself an `lvar` is not its own descendant.
        skip: Option<usize>,
        out: Vec<Var>,
    }
    impl Lvars<'_> {
        fn add(&mut self, begin: usize, end: usize, pair_operator: Option<(usize, usize)>) {
            if self.skip == Some(begin) || &self.src[begin..end] != self.name {
                return;
            }
            self.out.push(Var {
                begin,
                end,
                pair_operator,
            });
        }
    }
    impl<'pr> Visit<'pr> for Lvars<'_> {
        fn visit_local_variable_read_node(&mut self, n: &LocalVariableReadNode<'pr>) {
            let loc = n.location();
            self.add(loc.start() as usize, loc.end() as usize, None);
        }
        fn visit_it_local_variable_read_node(&mut self, n: &ItLocalVariableReadNode<'pr>) {
            let loc = n.location();
            self.add(loc.start() as usize, loc.end() as usize, None);
        }
        fn visit_assoc_node(&mut self, n: &AssocNode<'pr>) {
            let omitted = n
                .value()
                .as_implicit_node()
                .and_then(|i| i.value().as_local_variable_read_node())
                .and_then(|_| n.key().as_symbol_node());
            if let Some(key) = omitted
                && let Some(colon) = key.closing_loc()
            {
                let value = key.content_loc();
                self.add(
                    value.start() as usize,
                    value.end() as usize,
                    Some((colon.start() as usize, colon.end() as usize)),
                );
                return;
            }
            ruby_prism::visit_assoc_node(self, n);
        }
    }
    let skip = body.as_statements_node().and_then(|s| {
        let mut it = s.body().iter();
        let first = it.next()?;
        if it.next().is_some() {
            return None;
        }
        (first.as_local_variable_read_node().is_some()
            || first.as_it_local_variable_read_node().is_some())
        .then(|| first.location().start() as usize)
    });
    let mut v = Lvars {
        src,
        name,
        skip,
        out: vec![],
    };
    v.visit(body);
    v.out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(src.as_bytes(), &result.node(), style, true);
        crate::offense::sort(&mut offs);
        offs.iter()
            .map(|o| (o.begin, o.end, src[o.begin..o.end].to_string()))
            .collect()
    }

    /// parser_whitequark's `Ruby34` has no `itblock`: `it` blocks are
    /// plain blocks without arguments, which no style reports.
    #[test]
    fn it_blocks_under_whitequark() {
        let src = "block do\n  it\nend\nblock { foo(it) }\n";
        let result = ruby_prism::parse(src.as_bytes());
        for style in [Style::AllowSingleLine, Style::Disallow, Style::Always] {
            assert!(check(src.as_bytes(), &result.node(), style, false).is_empty());
        }
        assert_eq!(run(src, Style::AllowSingleLine).len(), 1);
        assert_eq!(run(src, Style::Disallow).len(), 1);
    }

    #[test]
    fn numbered() {
        let r = run("block { do_something(_1) }\n", Style::AllowSingleLine);
        assert_eq!(r, vec![(21, 23, "_1".into())]);
        assert!(run("block { _1 }\n", Style::Always).is_empty());
        assert!(run("it = 1\nblock { foo(_1) }\n", Style::Always).is_empty());
        assert!(run("def foo(it)\n block { foo(_1) }\nend\n", Style::Always).is_empty());
        assert!(run("outer { |it| block { foo(_1) } }\n", Style::Always).is_empty());
        assert_eq!(run("block { foo(_1) }\nit = 1\n", Style::Always).len(), 1);
        assert!(run("block { foo(_1) }\n", Style::Disallow).is_empty());
    }

    #[test]
    fn always() {
        let r = run(
            "block { |arg| use(arg); other { |x| log(arg, x) } }\n",
            Style::Always,
        );
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].2, "x");
        let r = run(
            "block { |arg| do_something(arg:, key: {arg:}) }\n",
            Style::Always,
        );
        assert_eq!(r.len(), 2);
        assert!(run("block { |arg| arg += 1; arg }\n", Style::Always).is_empty());
        assert!(run("block { |arg| /(?<arg>foo)/ =~ arg; arg }\n", Style::Always).is_empty());
    }

    #[test]
    fn itblock() {
        let r = run("block do\n  foo(it)\nend\n", Style::AllowSingleLine);
        assert_eq!(r.len(), 1);
        assert!(run("a.each\n .foo { puts it }\n", Style::AllowSingleLine).is_empty());
        assert_eq!(
            run("block { foo(it); bar(it) }\n", Style::Disallow).len(),
            2
        );
    }
}
