//! Upstream's `RuboCop::Cop::VariableForce` (rubocop 1.92.3,
//! `lib/rubocop/cop/variable_force.rb` and `variable_force/*.rb`), the
//! local-variable tracker behind `Lint/UselessAssignment`,
//! `Lint/UnusedBlockArgument`, `Lint/UnusedMethodArgument`,
//! `Lint/ShadowedArgument`, `Lint/UnderscorePrefixedVariableName`,
//! `Lint/ShadowingOuterLocalVariable`, `Style/InfiniteLoop` and
//! `Style/MapIntoArray`.
//!
//! # How it works
//!
//! VariableForce's logic leans on Parser's tree everywhere: node types,
//! parents, `sibling_index`, positional `children[i]` (with `nil` slots),
//! `each_ancestor`, `each_descendant`, source ranges and even structural
//! `==` between nodes. Rather than re-deriving each of those from Prism, this
//! module first builds a [`Tree`]: an arena mirroring the Parser AST
//! (as RuboCop's builder makes it: no `index`, no `lambda`, no `procarg0`)
//! for the Prism parse, keeping each node's Prism node where there is one.
//! The force itself ([`VariableForce::run`]) is then a line-by-line port of
//! upstream's, walking the arena in exactly upstream's `process_node` order
//! (which decides which assignment counts as referenced, and the order of
//! the hooks).
//!
//! # Parser -> Prism mapping (what [`Tree`] builds)
//!
//! * Bodies: a Prism `StatementsNode` is its single statement, or a `begin`
//!   of its statements when there are several, or a `nil` slot when empty.
//!   `ParenthesesNode` and `EmbeddedStatementsNode` (`"#{...}"`) are a
//!   `begin` holding the statements directly; a `BeginNode` with `begin` is
//!   a `kwbegin` holding them directly. A body with `rescue`/`ensure`
//!   (`BeginNode`, with or without the keyword) becomes
//!   `(ensure (rescue body resbody... else) ensure_body)`, with Parser's
//!   `eh_keyword_map`/`rescue_body_map` ranges. `a rescue b`
//!   (`RescueModifierNode`) is `(rescue a (resbody nil nil b) nil)`.
//! * `unless` (`UnlessNode`) is `(if cond else_body then_body)`; `elsif`
//!   nests an `if` in the else slot; `modifier_form?` is an `if`/`unless`
//!   keyword without `end` (Prism's `end_keyword_loc`).
//! * `while`/`until` with Prism's `begin_modifier` flag are `while_post`/
//!   `until_post`; all loops keep Parser's `[cond, body]` children.
//! * Locals: `LocalVariableReadNode` = `lvar`; `LocalVariableWriteNode` =
//!   `(lvasgn :a value)`; `LocalVariableTargetNode` = `(lvasgn :a)` in a
//!   multiple assignment, `for` index or `rescue => a`, and `(match_var :a)`
//!   inside a pattern; `LocalVariable{Operator,Or,And}WriteNode` =
//!   `(op_asgn (lvasgn :a) :+ value)`, `(or_asgn (lvasgn :a) value)`,
//!   `(and_asgn ...)`. The other `*OperatorWriteNode`s (ivar, constant,
//!   call, index, ...) build the same `op_asgn`/`or_asgn`/`and_asgn` with
//!   their Parser left-hand side.
//! * `MultiWriteNode` = `(masgn (mlhs ...) value)`, `MultiTargetNode` =
//!   `mlhs`, `SplatNode` = `splat`; Prism's `ImplicitRestNode` (`a, = x`,
//!   `|a,|`) has no Parser node.
//! * Calls: a `CallNode` is `send`/`csend` (RuboCop's builder does not
//!   `emit_index`: `a[i]` is `(send a :[] i)`), with a block-pass as its
//!   last argument; a literal block
//!   wraps it: `(block send args body)`, `numblock` for `_1`
//!   (`NumberedParametersNode`), `itblock` for `it` (`ItParametersNode`,
//!   target Ruby 3.4+; below that `it` is `(send nil :it)` in a plain
//!   block). `-> {}` is `(block (send nil :lambda) args body)` (no
//!   `emit_lambda`). `super`/`super(...)`
//!   (`ForwardingSuperNode`/`SuperNode`) are `zsuper`/`super`, wrapped by a
//!   literal block the same way. `/re/ =~ x` with a static regexp literal on
//!   the left is `(match_with_lvasgn regexp x)`, whether or not Prism made
//!   it a `MatchWriteNode` (its capture names are Prism's targets, which
//!   Prism filters as upstream's `LOCAL_VARIABLE_NAME`/`RESERVED_WORDS`
//!   do).
//! * Definitions: `def`/`defs` always have an `args` child; parameters are
//!   `arg`, `optarg`, `restarg`, `kwarg`, `kwoptarg`, `kwrestarg`,
//!   `kwnilarg`, `forward_arg`, `blockarg`, `shadowarg` (block locals) and
//!   `mlhs` for destructuring. `class`/`module`/`sclass` keep their name /
//!   superclass / receiver slots.
//! * Patterns: `case/in` = `(case_match target (in_pattern pattern guard
//!   body)... else)`; a guard (Prism wraps the pattern in an `IfNode`/
//!   `UnlessNode`) is `(if_guard cond)`/`(unless_guard cond)`; an empty
//!   `else` is `empty_else`. `x => pat` / `x in pat` are `match_pattern` /
//!   `match_pattern_p`.
//! * Everything else keeps Prism's children in Prism's order (which is
//!   source order) under a node of type [`Type::Other`], `array`, `hash`,
//!   `retry` ... as needed by the users.
//!
//! # API for cops
//!
//! Build the tree with [`Tree::for_file`], implement [`Hooks`] (the six upstream
//! hooks, each given the force's state and the scope or variable), and call
//! [`VariableForce::run`]. Scopes ([`Scope`]), variables ([`Variable`]),
//! assignments ([`Assignment`]) and references ([`Reference`]) live in
//! arenas on [`VariableForce`] and are addressed by index; upstream's
//! predicates are methods on the force taking those indices
//! (`assignment_used`, `meta_assignment_node`, `operator`,
//! `multiple_assignment`, `variable_used`, `method_argument`, ...).
//!
//! A cop of [`JOINING_COPS`] runs the force with
//! [`VariableForce::run_joined`] instead of [`VariableForce::run`]: upstream
//! runs one force for all of them, so `Lint/UselessAssignment`'s hook error
//! stops the walk for every cop sharing it ([`VariableForce::stop_for`]).
//! The tables the run returns are then as they were at that point, and a
//! scope entered before it may never have been left: a cop that reads the
//! tables after the run takes its scopes from its own `after_leaving_scope`
//! calls, and one that got none reproduces what upstream's cop does with
//! its never-set instance variable (`Style/InfiniteLoop`,
//! `Style/MapIntoArray`: a `NoMethodError` on `nil`).

use crate::cops::util::{ParserEq, signed_numeric};
use ruby_prism::{Node, Visit};
use std::collections::HashMap;

/// Index of a node in [`Tree::nodes`].
pub type NodeId = usize;
/// Index of a scope in [`VariableForce::scopes`].
pub type ScopeId = usize;
/// Index of a variable in [`VariableForce::variables`].
pub type VarId = usize;
/// Index of an assignment in [`VariableForce::assignments`].
pub type AsgnId = usize;

/// The Parser node types the force (and its users) tell apart.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Lvasgn,
    Lvar,
    MatchWithLvasgn,
    MatchVar,
    Masgn,
    Mlhs,
    Splat,
    Rescue,
    Resbody,
    Ensure,
    Zsuper,
    Super,
    Yield,
    Send,
    Csend,
    BlockPass,
    Arg,
    Optarg,
    Restarg,
    Kwarg,
    Kwoptarg,
    Kwrestarg,
    Kwnilarg,
    ForwardArg,
    Blockarg,
    Shadowarg,
    Args,
    OpAsgn,
    OrAsgn,
    AndAsgn,
    Ivasgn,
    Cvasgn,
    Gvasgn,
    Casgn,
    While,
    Until,
    WhilePost,
    UntilPost,
    For,
    Block,
    Numblock,
    Itblock,
    Class,
    Sclass,
    Defs,
    Module,
    Def,
    If,
    Case,
    When,
    CaseMatch,
    InPattern,
    IfGuard,
    UnlessGuard,
    EmptyElse,
    MatchPattern,
    MatchPatternP,
    And,
    Or,
    Begin,
    Kwbegin,
    Retry,
    Array,
    Hash,
    /// Any other Parser node: look at [`PNode::prism`] for what it is.
    Other,
}

impl Type {
    /// `ARGUMENT_DECLARATION_TYPES`.
    pub fn is_argument_declaration(self) -> bool {
        matches!(
            self,
            Type::Arg
                | Type::Optarg
                | Type::Restarg
                | Type::Kwarg
                | Type::Kwoptarg
                | Type::Kwrestarg
                | Type::Blockarg
                | Type::Shadowarg
        )
    }

    /// `any_block_type?`.
    pub fn is_any_block(self) -> bool {
        matches!(self, Type::Block | Type::Numblock | Type::Itblock)
    }

    /// `any_def_type?`.
    pub fn is_any_def(self) -> bool {
        matches!(self, Type::Def | Type::Defs)
    }

    /// `SCOPE_TYPES`.
    pub fn is_scope(self) -> bool {
        matches!(
            self,
            Type::Block
                | Type::Numblock
                | Type::Itblock
                | Type::Class
                | Type::Sclass
                | Type::Defs
                | Type::Module
                | Type::Def
        )
    }

    /// `OPERATOR_ASSIGNMENT_TYPES`.
    pub fn is_operator_assignment(self) -> bool {
        matches!(self, Type::OpAsgn | Type::OrAsgn | Type::AndAsgn)
    }

    /// `LOOP_TYPES`.
    pub fn is_loop(self) -> bool {
        matches!(
            self,
            Type::While | Type::Until | Type::WhilePost | Type::UntilPost | Type::For
        )
    }
}

/// A positional Parser child: a node, `nil`, or a non-node value (a name
/// symbol, an operator, a numbered-parameter count).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Child<'pr> {
    Node(NodeId),
    Nil,
    Value(&'pr [u8]),
}

/// One Parser node.
pub struct PNode<'pr> {
    pub ty: Type,
    /// `source_range` (`loc.expression`), byte offsets.
    pub begin: usize,
    pub end: usize,
    pub parent: Option<NodeId>,
    /// Parser's `children`, positionally (with `nil` slots and values).
    pub children: Vec<Child<'pr>>,
    /// The name of a variable, argument, `match_var` or method, or the
    /// operator of an `op_asgn` (without `=`).
    pub name: &'pr [u8],
    /// `loc.name` (variables, arguments) or `loc.selector` (sends).
    pub name_loc: Option<(usize, usize)>,
    /// `loc.operator` (`=`, `+=`, `||=`, `=>` ...) or, for `resbody`,
    /// `loc.keyword`.
    pub op_loc: Option<(usize, usize)>,
    /// `modifier_form?` for `if`/`while`/`until`.
    pub modifier: bool,
    /// `assignment?` (`ASSIGNMENTS`).
    pub assignment: bool,
    /// The Prism node this one was built from (`None` for nodes Parser has
    /// and Prism does not, like `begin` bodies, `args`, `mlhs`).
    pub prism: Option<Node<'pr>>,
}

/// The Parser-shaped tree of one file (see the module docs).
pub struct Tree<'pr> {
    pub nodes: Vec<PNode<'pr>>,
    /// `processed_source.ast` (`None` for an empty file).
    pub root: Option<NodeId>,
    pub src: &'pr [u8],
    /// Named captures of each `match_with_lvasgn`, filtered as upstream's
    /// `regexp_captured_names`.
    pub captures: HashMap<NodeId, Vec<&'pr [u8]>>,
    ruby34: bool,
    in_pattern: u32,
    /// How literal leaves compare in [`Tree::parser_eq`] (see there).
    fold_signed_numeric: bool,
    transcoded: bool,
    file_path: Option<&'pr [u8]>,
}

fn loc_range(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn node_range(n: &Node<'_>) -> (usize, usize) {
    loc_range(&n.location())
}

/// Collects a Prism node's direct children (for nodes the tree mirrors
/// generically). Every node type the tree builds itself stops the walk.
struct Kids<'pr> {
    depth: usize,
    out: Vec<Node<'pr>>,
}

macro_rules! kids_stop {
    ($($m:ident: $t:ident),* $(,)?) => {
        $(
            fn $m(&mut self, node: &ruby_prism::$t<'pr>) {
                if self.depth == 1 {
                    self.out.push(node.as_node());
                }
            }
        )*
    };
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
        self.depth += 1;
    }
    fn visit_branch_node_leave(&mut self) {
        self.depth -= 1;
    }
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 {
            self.out.push(node);
        }
        self.depth += 1;
    }
    fn visit_leaf_node_leave(&mut self) {
        self.depth -= 1;
    }
    kids_stop! {
        visit_arguments_node: ArgumentsNode,
        visit_block_argument_node: BlockArgumentNode,
        visit_block_node: BlockNode,
        visit_call_node: CallNode,
        visit_constant_path_node: ConstantPathNode,
        visit_else_node: ElseNode,
        visit_ensure_node: EnsureNode,
        visit_local_variable_target_node: LocalVariableTargetNode,
        visit_parameters_node: ParametersNode,
        visit_rescue_node: RescueNode,
        visit_splat_node: SplatNode,
        visit_statements_node: StatementsNode,
        visit_if_node: IfNode,
        visit_unless_node: UnlessNode,
        visit_begin_node: BeginNode,
        visit_parentheses_node: ParenthesesNode,
        visit_def_node: DefNode,
        visit_class_node: ClassNode,
        visit_module_node: ModuleNode,
        visit_lambda_node: LambdaNode,
        visit_while_node: WhileNode,
        visit_until_node: UntilNode,
        visit_case_node: CaseNode,
        visit_case_match_node: CaseMatchNode,
        visit_multi_write_node: MultiWriteNode,
        visit_local_variable_write_node: LocalVariableWriteNode,
    }
}

fn prism_children<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let mut k = Kids {
        depth: 0,
        out: Vec::new(),
    };
    k.visit(node);
    k.out
}

impl<'pr> Tree<'pr> {
    /// The Parser-shaped tree of the file: `itblock`s per `Config#it_block`,
    /// literal values compared as Parser's for the file's `ParserEngine`
    /// (parser_whitequark folds `- 1` into `(int -1)`) and encoding.
    pub fn for_file(file: &crate::cops::FileContext<'pr>) -> Self {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let mut t = Tree::new(file.parse, &file.source.raw, file.config.it_block());
        t.fold_signed_numeric = file.config.parser_engine() == "parser_whitequark";
        t.transcoded = !enc.is_binary() && enc.name != "UTF-8";
        t.file_path = Some(file.path.as_os_str().as_bytes());
        t
    }

    /// Builds the Parser-shaped tree of `parse` (`ruby34`: `Config#it_block`,
    /// target Ruby 3.4+ under a Prism engine, where `it` blocks are
    /// `itblock`s). Literals compare
    /// as under parser_prism, in a UTF-8 file, with `__FILE__` by its source
    /// text; [`Tree::for_file`] sets those from the file.
    pub fn new(parse: &'pr ruby_prism::ParseResult<'pr>, src: &'pr [u8], ruby34: bool) -> Self {
        let mut t = Tree {
            nodes: Vec::new(),
            root: None,
            src,
            captures: HashMap::new(),
            ruby34,
            in_pattern: 0,
            fold_signed_numeric: false,
            transcoded: false,
            file_path: None,
        };
        let program = parse.node();
        let Some(program) = program.as_program_node() else {
            return t;
        };
        // A holder for the root, which is not a Parser node.
        let holder = t.new_node(Type::Other, None, (0, 0), None);
        t.stmts_slot(holder, Some(program.statements()));
        if let Some(Child::Node(r)) = t.nodes[holder].children.first().copied() {
            t.nodes[r].parent = None;
            t.root = Some(r);
        }
        t
    }

    // ---- building ----------------------------------------------------

    fn new_node(
        &mut self,
        ty: Type,
        parent: Option<NodeId>,
        range: (usize, usize),
        prism: Option<Node<'pr>>,
    ) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(PNode {
            ty,
            begin: range.0,
            end: range.1,
            parent,
            children: Vec::new(),
            name: b"",
            name_loc: None,
            op_loc: None,
            modifier: false,
            assignment: matches!(
                ty,
                Type::Lvasgn
                    | Type::Ivasgn
                    | Type::Cvasgn
                    | Type::Gvasgn
                    | Type::Casgn
                    | Type::Masgn
                    | Type::OpAsgn
                    | Type::OrAsgn
                    | Type::AndAsgn
            ),
            prism,
        });
        if let Some(p) = parent {
            self.nodes[p].children.push(Child::Node(id));
        }
        id
    }

    fn push(&mut self, p: NodeId, c: Child<'pr>) {
        self.nodes[p].children.push(c);
    }

    /// Exactly one positional child for `node` (`nil` when absent).
    fn slot(&mut self, p: NodeId, node: Option<Node<'pr>>) {
        let Some(node) = node else {
            self.push(p, Child::Nil);
            return;
        };
        if let Some(s) = node.as_statements_node() {
            return self.stmts_slot(p, Some(s));
        }
        if let Some(e) = node.as_else_node() {
            return self.stmts_slot(p, e.statements());
        }
        let before = self.nodes[p].children.len();
        self.add(p, node);
        if self.nodes[p].children.len() == before {
            self.push(p, Child::Nil);
        }
    }

    /// A body: its statement, a `begin` of several, or `nil`.
    fn stmts_slot(&mut self, p: NodeId, s: Option<ruby_prism::StatementsNode<'pr>>) {
        let Some(s) = s else {
            self.push(p, Child::Nil);
            return;
        };
        let body: Vec<Node<'pr>> = s.body().iter().collect();
        match body.len() {
            0 => self.push(p, Child::Nil),
            1 => {
                let n = body.into_iter().next().unwrap();
                self.slot(p, Some(n));
            }
            _ => {
                let b = self.new_node(Type::Begin, Some(p), loc_range(&s.location()), None);
                for n in body {
                    self.add(b, n);
                }
            }
        }
    }

    /// Statements as direct children of `p` (`kwbegin`, parentheses).
    fn stmts_spread(&mut self, p: NodeId, s: Option<ruby_prism::StatementsNode<'pr>>) {
        if let Some(s) = s {
            for n in s.body().iter() {
                self.add(p, n);
            }
        }
    }

    /// Adds the Parser node(s) for `node` as children of `p`.
    fn add(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        match node {
            Node::StatementsNode { .. } => {
                let s = node.as_statements_node().unwrap();
                let n = s.body().len();
                if n == 1 {
                    self.add(p, s.body().iter().next().unwrap());
                } else if n > 1 {
                    let b = self.new_node(Type::Begin, Some(p), range, None);
                    self.stmts_spread(b, Some(s));
                }
            }
            Node::ParenthesesNode { .. } => {
                let body = node.as_parentheses_node().unwrap().body();
                let b = self.new_node(Type::Begin, Some(p), range, Some(node));
                if let Some(body) = body {
                    match body.as_statements_node() {
                        Some(s) => self.stmts_spread(b, Some(s)),
                        None => self.add(b, body),
                    }
                }
            }
            Node::EmbeddedStatementsNode { .. } => {
                let s = node.as_embedded_statements_node().unwrap().statements();
                let b = self.new_node(Type::Begin, Some(p), range, Some(node));
                self.stmts_spread(b, s);
            }
            Node::BeginNode { .. } => self.begin_node(p, node),
            Node::IfNode { .. } => self.if_node(p, node),
            Node::UnlessNode { .. } => self.unless_node(p, node),
            Node::ElseNode { .. } => {
                let s = node.as_else_node().unwrap().statements();
                if let Some(s) = s {
                    self.add(p, s.as_node());
                }
            }
            Node::WhileNode { .. } => {
                let w = node.as_while_node().unwrap();
                let post = w.is_begin_modifier();
                let modifier = !post && w.end_keyword_loc().is_none();
                let ty = if post { Type::WhilePost } else { Type::While };
                let (pred, stmts) = (w.predicate(), w.statements());
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].modifier = modifier;
                self.add(id, pred);
                self.stmts_slot(id, stmts);
            }
            Node::UntilNode { .. } => {
                let w = node.as_until_node().unwrap();
                let post = w.is_begin_modifier();
                let modifier = !post && w.end_keyword_loc().is_none();
                let ty = if post { Type::UntilPost } else { Type::Until };
                let (pred, stmts) = (w.predicate(), w.statements());
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].modifier = modifier;
                self.add(id, pred);
                self.stmts_slot(id, stmts);
            }
            Node::ForNode { .. } => {
                let f = node.as_for_node().unwrap();
                let (index, coll, stmts) = (f.index(), f.collection(), f.statements());
                let id = self.new_node(Type::For, Some(p), range, Some(node));
                self.target(id, index);
                self.add(id, coll);
                self.stmts_slot(id, stmts);
            }
            Node::CaseNode { .. } => {
                let c = node.as_case_node().unwrap();
                let (pred, conds, els) = (c.predicate(), c.conditions(), c.else_clause());
                let id = self.new_node(Type::Case, Some(p), range, Some(node));
                self.slot(id, pred);
                for w in conds.iter() {
                    self.add(id, w);
                }
                self.stmts_slot(id, els.and_then(|e| e.statements()));
            }
            Node::WhenNode { .. } => {
                let w = node.as_when_node().unwrap();
                let (conds, stmts) = (w.conditions(), w.statements());
                // `keyword_map(when_t, then_t, patterns, body)`: through the
                // body, else the last pattern (never `then`).
                let end = if let Some(s) = stmts.as_ref().filter(|s| !s.body().is_empty()) {
                    s.location().end() as usize
                } else {
                    conds.iter().last().map_or(range.1, |c| node_range(&c).1)
                };
                let id = self.new_node(Type::When, Some(p), (range.0, end), Some(node));
                for c in conds.iter() {
                    self.add(id, c);
                }
                self.stmts_slot(id, stmts);
            }
            Node::CaseMatchNode { .. } => {
                let c = node.as_case_match_node().unwrap();
                let (pred, conds, els) = (c.predicate(), c.conditions(), c.else_clause());
                let id = self.new_node(Type::CaseMatch, Some(p), range, Some(node));
                self.slot(id, pred);
                for w in conds.iter() {
                    self.add(id, w);
                }
                match els {
                    Some(e) => match e.statements() {
                        Some(s) if !s.body().is_empty() => self.stmts_slot(id, Some(s)),
                        _ => {
                            let r = loc_range(&e.else_keyword_loc());
                            self.new_node(Type::EmptyElse, Some(id), r, Some(e.as_node()));
                        }
                    },
                    None => self.push(id, Child::Nil),
                }
            }
            Node::InNode { .. } => {
                let i = node.as_in_node().unwrap();
                let (pattern, stmts) = (i.pattern(), i.statements());
                let id = self.new_node(Type::InPattern, Some(p), range, Some(node));
                let guard = if let Some(g) = pattern.as_if_node() {
                    let pat = g.statements().and_then(|s| s.body().iter().next());
                    Some((Type::IfGuard, g.predicate(), pat, g.if_keyword_loc()))
                } else if let Some(g) = pattern.as_unless_node() {
                    let pat = g.statements().and_then(|s| s.body().iter().next());
                    Some((
                        Type::UnlessGuard,
                        g.predicate(),
                        pat,
                        Some(g.unless_keyword_loc()),
                    ))
                } else {
                    None
                };
                match guard {
                    Some((ty, pred, pat, kw)) => {
                        self.in_pattern += 1;
                        self.slot(id, pat);
                        self.in_pattern -= 1;
                        let start = kw.map_or(node_range(&pred).0, |k| k.start() as usize);
                        let r = (start, node_range(&pred).1);
                        let g = self.new_node(ty, Some(id), r, None);
                        self.add(g, pred);
                    }
                    None => {
                        self.in_pattern += 1;
                        self.add(id, pattern);
                        self.in_pattern -= 1;
                        self.push(id, Child::Nil);
                    }
                }
                self.stmts_slot(id, stmts);
            }
            Node::MatchPredicateNode { .. } | Node::MatchRequiredNode { .. } => {
                let (ty, value, pattern) = match node.as_match_predicate_node() {
                    Some(m) => (Type::MatchPatternP, m.value(), m.pattern()),
                    None => {
                        let m = node.as_match_required_node().unwrap();
                        (Type::MatchPattern, m.value(), m.pattern())
                    }
                };
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.add(id, value);
                self.in_pattern += 1;
                self.add(id, pattern);
                self.in_pattern -= 1;
            }
            Node::AndNode { .. } => {
                let a = node.as_and_node().unwrap();
                let (l, r) = (a.left(), a.right());
                let id = self.new_node(Type::And, Some(p), range, Some(node));
                self.add(id, l);
                self.add(id, r);
            }
            Node::OrNode { .. } => {
                let a = node.as_or_node().unwrap();
                let (l, r) = (a.left(), a.right());
                let id = self.new_node(Type::Or, Some(p), range, Some(node));
                self.add(id, l);
                self.add(id, r);
            }
            Node::LocalVariableReadNode { .. } => {
                let name = node
                    .as_local_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice();
                let id = self.new_node(Type::Lvar, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.push(id, Child::Value(name));
            }
            Node::ItLocalVariableReadNode { .. } => {
                if self.ruby34 {
                    let id = self.new_node(Type::Lvar, Some(p), range, Some(node));
                    self.nodes[id].name = b"it";
                    self.push(id, Child::Value(b"it"));
                } else {
                    let id = self.new_node(Type::Send, Some(p), range, Some(node));
                    self.nodes[id].name = b"it";
                    self.nodes[id].name_loc = Some(range);
                    self.push(id, Child::Nil);
                    self.push(id, Child::Value(b"it"));
                }
            }
            Node::LocalVariableWriteNode { .. } => {
                let w = node.as_local_variable_write_node().unwrap();
                let name = w.name().as_slice();
                let (nl, ol, value) = (
                    loc_range(&w.name_loc()),
                    loc_range(&w.operator_loc()),
                    w.value(),
                );
                let id = self.new_node(Type::Lvasgn, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(nl);
                self.nodes[id].op_loc = Some(ol);
                self.push(id, Child::Value(name));
                self.add(id, value);
            }
            Node::LocalVariableTargetNode { .. } => {
                let name = node
                    .as_local_variable_target_node()
                    .unwrap()
                    .name()
                    .as_slice();
                let ty = if self.in_pattern > 0 {
                    Type::MatchVar
                } else {
                    Type::Lvasgn
                };
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(range);
                self.push(id, Child::Value(name));
            }
            Node::LocalVariableOperatorWriteNode { .. } => {
                let w = node.as_local_variable_operator_write_node().unwrap();
                let name = w.name().as_slice();
                let op = w.binary_operator().as_slice();
                let (nl, ol, value) = (
                    loc_range(&w.name_loc()),
                    loc_range(&w.binary_operator_loc()),
                    w.value(),
                );
                let id = self.op_node(Type::OpAsgn, p, range, node, ol);
                self.nodes[id].name = op;
                self.lvasgn_lhs(id, name, nl);
                self.push(id, Child::Value(op));
                self.add(id, value);
            }
            Node::LocalVariableOrWriteNode { .. } => {
                let w = node.as_local_variable_or_write_node().unwrap();
                let name = w.name().as_slice();
                let (nl, ol, value) = (
                    loc_range(&w.name_loc()),
                    loc_range(&w.operator_loc()),
                    w.value(),
                );
                let id = self.op_node(Type::OrAsgn, p, range, node, ol);
                self.lvasgn_lhs(id, name, nl);
                self.add(id, value);
            }
            Node::LocalVariableAndWriteNode { .. } => {
                let w = node.as_local_variable_and_write_node().unwrap();
                let name = w.name().as_slice();
                let (nl, ol, value) = (
                    loc_range(&w.name_loc()),
                    loc_range(&w.operator_loc()),
                    w.value(),
                );
                let id = self.op_node(Type::AndAsgn, p, range, node, ol);
                self.lvasgn_lhs(id, name, nl);
                self.add(id, value);
            }
            Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. } => self.named_op_write(p, node),
            Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. } => self.const_path_op_write(p, node),
            Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. } => self.call_op_write(p, node),
            Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. } => self.index_op_write(p, node),
            Node::MultiWriteNode { .. } => {
                let m = node.as_multi_write_node().unwrap();
                let ol = loc_range(&m.operator_loc());
                let mr = mlhs_range(
                    m.lparen_loc(),
                    m.rparen_loc(),
                    &m.lefts(),
                    &m.rest(),
                    &m.rights(),
                );
                let (lefts, rest, rights, value) = (m.lefts(), m.rest(), m.rights(), m.value());
                let id = self.new_node(Type::Masgn, Some(p), range, Some(node));
                self.nodes[id].op_loc = Some(ol);
                let ml = self.new_node(Type::Mlhs, Some(id), mr, None);
                self.mlhs_targets(ml, lefts, rest, rights, true);
                self.add(id, value);
            }
            Node::MultiTargetNode { .. } => self.target(p, node),
            Node::SplatNode { .. } => {
                let e = node.as_splat_node().unwrap().expression();
                let id = self.new_node(Type::Splat, Some(p), range, Some(node));
                if let Some(e) = e {
                    self.target_or_add(id, e);
                }
            }
            Node::ImplicitRestNode { .. } => {}
            Node::ArgumentsNode { .. } => {
                for a in node.as_arguments_node().unwrap().arguments().iter() {
                    self.add(p, a);
                }
            }
            Node::BlockArgumentNode { .. } => {
                let e = node.as_block_argument_node().unwrap().expression();
                let id = self.new_node(Type::BlockPass, Some(p), range, Some(node));
                self.slot(id, e);
            }
            Node::CallNode { .. } => self.call_node(p, node),
            Node::LambdaNode { .. } => {
                let l = node.as_lambda_node().unwrap();
                let (params, body, op) = (l.parameters(), l.body(), loc_range(&l.operator_loc()));
                let ty = block_type(&params, self.ruby34);
                let id = self.new_node(ty, Some(p), range, None);
                // RuboCop's builder does not `emit_lambda`: `->` is `(send nil :lambda)`.
                let l = self.new_node(Type::Send, Some(id), op, Some(node));
                self.nodes[l].name = b"lambda";
                self.nodes[l].name_loc = Some(op);
                self.push(l, Child::Nil);
                self.push(l, Child::Value(b"lambda"));
                self.block_tail(id, params, body);
            }
            Node::SuperNode { .. } => {
                let s = node.as_super_node().unwrap();
                let blk = s.block();
                let lit = blk.as_ref().and_then(|b| b.as_block_node());
                let send_end = match (&s.rparen_loc(), &s.arguments(), &blk) {
                    (Some(r), _, _) => r.end() as usize,
                    (None, _, Some(b)) if b.as_block_argument_node().is_some() => node_range(b).1,
                    (None, Some(a), _) => a.location().end() as usize,
                    _ => s.keyword_loc().end() as usize,
                };
                let outer = match &lit {
                    Some(b) => {
                        let ty = block_type(&b.parameters(), self.ruby34);
                        Some(self.new_node(ty, Some(p), range, None))
                    }
                    None => None,
                };
                let sr = (range.0, if lit.is_some() { send_end } else { range.1 });
                let id = self.new_node(Type::Super, Some(outer.unwrap_or(p)), sr, Some(node));
                if let Some(a) = s.arguments() {
                    self.add(id, a.as_node());
                }
                if let Some(b) = blk.filter(|b| b.as_block_argument_node().is_some()) {
                    self.add(id, b);
                }
                if let (Some(o), Some(b)) = (outer, lit) {
                    self.block_tail(o, b.parameters(), b.body());
                }
            }
            Node::ForwardingSuperNode { .. } => {
                let s = node.as_forwarding_super_node().unwrap();
                let kw = loc_range(&s.keyword_loc());
                match s.block() {
                    Some(b) => {
                        let ty = block_type(&b.parameters(), self.ruby34);
                        let o = self.new_node(ty, Some(p), range, None);
                        self.new_node(Type::Zsuper, Some(o), kw, Some(node));
                        self.block_tail(o, b.parameters(), b.body());
                    }
                    None => {
                        self.new_node(Type::Zsuper, Some(p), range, Some(node));
                    }
                }
            }
            Node::YieldNode { .. } => {
                let a = node.as_yield_node().unwrap().arguments();
                let id = self.new_node(Type::Yield, Some(p), range, Some(node));
                if let Some(a) = a {
                    self.add(id, a.as_node());
                }
            }
            Node::DefNode { .. } => {
                let d = node.as_def_node().unwrap();
                let name = d.name().as_slice();
                let nl = loc_range(&d.name_loc());
                let (recv, params, body) = (d.receiver(), d.parameters(), d.body());
                let ty = if recv.is_some() {
                    Type::Defs
                } else {
                    Type::Def
                };
                let ar = params
                    .as_ref()
                    .map_or((nl.1, nl.1), |p| loc_range(&p.location()));
                let ar = match (d.lparen_loc(), d.rparen_loc()) {
                    (Some(l), Some(r)) => (l.start() as usize, r.end() as usize),
                    _ => ar,
                };
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(nl);
                if let Some(r) = recv {
                    self.add(id, r);
                }
                self.push(id, Child::Value(name));
                let args = self.new_node(Type::Args, Some(id), ar, None);
                if let Some(params) = params {
                    self.parameters(args, params);
                }
                self.slot(id, body);
            }
            Node::ParametersNode { .. } => {
                let args = self.new_node(Type::Args, Some(p), range, None);
                self.parameters(args, node.as_parameters_node().unwrap());
            }
            Node::ClassNode { .. } => {
                let c = node.as_class_node().unwrap();
                let (cp, sup, body) = (c.constant_path(), c.superclass(), c.body());
                let id = self.new_node(Type::Class, Some(p), range, Some(node));
                self.add(id, cp);
                self.slot(id, sup);
                self.slot(id, body);
            }
            Node::ModuleNode { .. } => {
                let c = node.as_module_node().unwrap();
                let (cp, body) = (c.constant_path(), c.body());
                let id = self.new_node(Type::Module, Some(p), range, Some(node));
                self.add(id, cp);
                self.slot(id, body);
            }
            Node::SingletonClassNode { .. } => {
                let c = node.as_singleton_class_node().unwrap();
                let (e, body) = (c.expression(), c.body());
                let id = self.new_node(Type::Sclass, Some(p), range, Some(node));
                self.add(id, e);
                self.slot(id, body);
            }
            Node::RescueModifierNode { .. } => {
                let r = node.as_rescue_modifier_node().unwrap();
                let (e, kw, re) = (
                    r.expression(),
                    loc_range(&r.keyword_loc()),
                    r.rescue_expression(),
                );
                let id = self.new_node(Type::Rescue, Some(p), range, Some(node));
                self.add(id, e);
                let rb = self.new_node(Type::Resbody, Some(id), (kw.0, range.1), None);
                self.nodes[rb].op_loc = Some(kw);
                self.push(rb, Child::Nil);
                self.push(rb, Child::Nil);
                self.add(rb, re);
                self.push(id, Child::Nil);
            }
            Node::RescueNode { .. } => {
                // Only reached through `BeginNode`; kept for completeness.
                let r = node.as_rescue_node().unwrap();
                let limit = r.location().end() as usize;
                self.resbody(p, r, limit);
            }
            Node::EnsureNode { .. } => {
                let s = node.as_ensure_node().unwrap().statements();
                self.stmts_spread(p, s);
            }
            Node::MatchWriteNode { .. } => {
                let m = node.as_match_write_node().unwrap();
                let names: Vec<&'pr [u8]> = m
                    .targets()
                    .iter()
                    .filter_map(|t| {
                        t.as_local_variable_target_node()
                            .map(|t| t.name().as_slice())
                    })
                    .collect();
                let call = m.call();
                let id = self.new_node(Type::MatchWithLvasgn, Some(p), range, Some(node));
                if let Some(r) = call.receiver() {
                    self.add(id, r);
                }
                if let Some(a) = call.arguments() {
                    self.add(id, a.as_node());
                }
                self.captures.insert(id, names);
            }
            // `foo(x:)` / `in {x:}`: Parser has no node for the implicit
            // value. The value's range excludes the colon, except for a
            // pattern's `match_var` (`match_hash_var`), whose expression
            // includes it.
            Node::ImplicitNode { .. } => {
                let v = node.as_implicit_node().unwrap().value();
                let vr = node_range(&v);
                if self.in_pattern > 0
                    && let Some(t) = v.as_local_variable_target_node()
                {
                    let name = t.name().as_slice();
                    let end = if self.src.get(vr.1) == Some(&b':') {
                        vr.1 + 1
                    } else {
                        vr.1
                    };
                    let id = self.new_node(Type::MatchVar, Some(p), (vr.0, end), Some(v));
                    self.nodes[id].name = name;
                    self.nodes[id].name_loc = Some(vr);
                    self.push(id, Child::Value(name));
                    return;
                }
                let before = self.nodes.len();
                self.add(p, v);
                if self.nodes.len() > before && vr.1 > vr.0 && self.src[vr.1 - 1] == b':' {
                    let n = &mut self.nodes[before];
                    if n.end == vr.1 {
                        n.end -= 1;
                        if let Some(nl) = n.name_loc.as_mut()
                            && nl.1 == vr.1
                        {
                            nl.1 -= 1;
                        }
                    }
                }
            }
            // `# shareable_constant_value:` wraps constant writes; Parser
            // has no node for it.
            Node::ShareableConstantNode { .. } => {
                let w = node.as_shareable_constant_node().unwrap().write();
                self.add(p, w);
            }
            Node::ConstantPathNode { .. } => {
                let parent = node.as_constant_path_node().unwrap().parent();
                let id = self.new_node(Type::Other, Some(p), range, Some(node));
                self.nodes[id].name = &self.src[range.0..range.1];
                match parent {
                    Some(par) => self.add(id, par),
                    None => self.push(id, Child::Nil),
                }
            }
            Node::ArrayNode { .. } => self.generic(p, node, Type::Array),
            Node::HashNode { .. } | Node::KeywordHashNode { .. } => {
                self.generic(p, node, Type::Hash)
            }
            Node::RetryNode { .. } => self.generic(p, node, Type::Retry),
            Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. } => {
                let (ty, name, nl, ol, value) =
                    if let Some(w) = node.as_instance_variable_write_node() {
                        (
                            Type::Ivasgn,
                            w.name().as_slice(),
                            w.name_loc(),
                            w.operator_loc(),
                            w.value(),
                        )
                    } else if let Some(w) = node.as_class_variable_write_node() {
                        (
                            Type::Cvasgn,
                            w.name().as_slice(),
                            w.name_loc(),
                            w.operator_loc(),
                            w.value(),
                        )
                    } else if let Some(w) = node.as_global_variable_write_node() {
                        (
                            Type::Gvasgn,
                            w.name().as_slice(),
                            w.name_loc(),
                            w.operator_loc(),
                            w.value(),
                        )
                    } else {
                        let w = node.as_constant_write_node().unwrap();
                        (
                            Type::Casgn,
                            w.name().as_slice(),
                            w.name_loc(),
                            w.operator_loc(),
                            w.value(),
                        )
                    };
                let (nl, ol) = (loc_range(&nl), loc_range(&ol));
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(nl);
                self.nodes[id].op_loc = Some(ol);
                if ty == Type::Casgn {
                    self.push(id, Child::Nil);
                }
                self.push(id, Child::Value(name));
                self.add(id, value);
            }
            Node::InstanceVariableTargetNode { .. }
            | Node::ClassVariableTargetNode { .. }
            | Node::GlobalVariableTargetNode { .. }
            | Node::ConstantTargetNode { .. } => {
                let (ty, name) = if let Some(w) = node.as_instance_variable_target_node() {
                    (Type::Ivasgn, w.name().as_slice())
                } else if let Some(w) = node.as_class_variable_target_node() {
                    (Type::Cvasgn, w.name().as_slice())
                } else if let Some(w) = node.as_global_variable_target_node() {
                    (Type::Gvasgn, w.name().as_slice())
                } else {
                    (
                        Type::Casgn,
                        node.as_constant_target_node().unwrap().name().as_slice(),
                    )
                };
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(range);
                if ty == Type::Casgn {
                    self.push(id, Child::Nil);
                }
                self.push(id, Child::Value(name));
            }
            Node::ConstantPathWriteNode { .. } | Node::ConstantPathTargetNode { .. } => {
                let (parent, name, d, value, ol) = match node.as_constant_path_write_node() {
                    Some(w) => {
                        let t = w.target();
                        (
                            t.parent(),
                            t.name(),
                            t.delimiter_loc(),
                            Some(w.value()),
                            Some(loc_range(&w.operator_loc())),
                        )
                    }
                    None => {
                        let t = node.as_constant_path_target_node().unwrap();
                        (t.parent(), t.name(), t.delimiter_loc(), None, None)
                    }
                };
                let name = name.map_or(&b""[..], |n| n.as_slice());
                let d = loc_range(&d);
                let id = self.new_node(Type::Casgn, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].op_loc = ol;
                match parent {
                    Some(par) => self.add(id, par),
                    // `::Foo` is `(casgn (cbase) :Foo)`.
                    None => {
                        self.new_node(Type::Other, Some(id), d, None);
                    }
                }
                self.push(id, Child::Value(name));
                if let Some(v) = value {
                    self.add(id, v);
                }
            }
            Node::CallTargetNode { .. } => {
                let c = node.as_call_target_node().unwrap();
                let ty = if c.is_safe_navigation() {
                    Type::Csend
                } else {
                    Type::Send
                };
                let name = c.name().as_slice();
                let (recv, ml) = (c.receiver(), loc_range(&c.message_loc()));
                let id = self.new_node(ty, Some(p), range, Some(node));
                self.nodes[id].name = name;
                self.nodes[id].name_loc = Some(ml);
                self.add(id, recv);
                self.push(id, Child::Value(name));
            }
            Node::IndexTargetNode { .. } => {
                let c = node.as_index_target_node().unwrap();
                let (recv, args, blk) = (c.receiver(), c.arguments(), c.block());
                let id = self.new_node(Type::Send, Some(p), range, Some(node));
                self.nodes[id].name = b"[]=";
                self.add(id, recv);
                self.push(id, Child::Value(b"[]="));
                if let Some(a) = args {
                    self.add(id, a.as_node());
                }
                if let Some(b) = blk {
                    self.add(id, b.as_node());
                }
            }
            _ => self.generic(p, node, Type::Other),
        }
    }

    /// A node mirrored with Prism's children.
    fn generic(&mut self, p: NodeId, node: Node<'pr>, ty: Type) {
        let range = node_range(&node);
        let kids: Vec<Node<'pr>> = prism_children(&node)
            .into_iter()
            .filter(|k| {
                !(std::mem::discriminant(k) == std::mem::discriminant(&node)
                    && node_range(k) == range)
            })
            .collect();
        let leaf = kids.is_empty();
        let id = self.new_node(ty, Some(p), range, Some(node));
        if leaf {
            // Stands in for Parser's value children in structural `==`.
            self.nodes[id].name = &self.src[range.0..range.1];
        }
        for k in kids {
            self.add(id, k);
        }
    }

    fn op_node(
        &mut self,
        ty: Type,
        p: NodeId,
        range: (usize, usize),
        node: Node<'pr>,
        op: (usize, usize),
    ) -> NodeId {
        let id = self.new_node(ty, Some(p), range, Some(node));
        self.nodes[id].op_loc = Some(op);
        id
    }

    fn lvasgn_lhs(&mut self, p: NodeId, name: &'pr [u8], nl: (usize, usize)) {
        let l = self.new_node(Type::Lvasgn, Some(p), nl, None);
        self.nodes[l].name = name;
        self.nodes[l].name_loc = Some(nl);
        self.push(l, Child::Value(name));
    }

    fn named_op_write(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        macro_rules! parts {
            ($n:expr, $lhs:expr, $op:ident, $ol:ident, $ty:expr) => {{
                let w = $n;
                (
                    $ty,
                    $lhs,
                    w.name().as_slice(),
                    loc_range(&w.name_loc()),
                    w.$op(),
                    loc_range(&w.$ol()),
                    w.value(),
                )
            }};
        }
        let (ty, lhs, name, nl, op, ol, value): (
            Type,
            Type,
            &'pr [u8],
            _,
            Option<&'pr [u8]>,
            _,
            Node<'pr>,
        ) = if let Some(w) = node.as_instance_variable_operator_write_node() {
            let (a, b, c, d, e, f, g) = parts!(
                w,
                Type::Ivasgn,
                binary_operator,
                binary_operator_loc,
                Type::OpAsgn
            );
            (a, b, c, d, Some(e.as_slice()), f, g)
        } else if let Some(w) = node.as_instance_variable_or_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Ivasgn, operator_loc, operator_loc, Type::OrAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_instance_variable_and_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Ivasgn, operator_loc, operator_loc, Type::AndAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_class_variable_operator_write_node() {
            let (a, b, c, d, e, f, g) = parts!(
                w,
                Type::Cvasgn,
                binary_operator,
                binary_operator_loc,
                Type::OpAsgn
            );
            (a, b, c, d, Some(e.as_slice()), f, g)
        } else if let Some(w) = node.as_class_variable_or_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Cvasgn, operator_loc, operator_loc, Type::OrAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_class_variable_and_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Cvasgn, operator_loc, operator_loc, Type::AndAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_global_variable_operator_write_node() {
            let (a, b, c, d, e, f, g) = parts!(
                w,
                Type::Gvasgn,
                binary_operator,
                binary_operator_loc,
                Type::OpAsgn
            );
            (a, b, c, d, Some(e.as_slice()), f, g)
        } else if let Some(w) = node.as_global_variable_or_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Gvasgn, operator_loc, operator_loc, Type::OrAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_global_variable_and_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Gvasgn, operator_loc, operator_loc, Type::AndAsgn);
            (a, b, c, d, None, f, g)
        } else if let Some(w) = node.as_constant_operator_write_node() {
            let (a, b, c, d, e, f, g) = parts!(
                w,
                Type::Casgn,
                binary_operator,
                binary_operator_loc,
                Type::OpAsgn
            );
            (a, b, c, d, Some(e.as_slice()), f, g)
        } else if let Some(w) = node.as_constant_or_write_node() {
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Casgn, operator_loc, operator_loc, Type::OrAsgn);
            (a, b, c, d, None, f, g)
        } else {
            let w = node.as_constant_and_write_node().unwrap();
            let (a, b, c, d, _e, f, g) =
                parts!(w, Type::Casgn, operator_loc, operator_loc, Type::AndAsgn);
            (a, b, c, d, None, f, g)
        };
        let id = self.op_node(ty, p, range, node, ol);
        let l = self.new_node(lhs, Some(id), nl, None);
        self.nodes[l].name = name;
        self.nodes[l].name_loc = Some(nl);
        if lhs == Type::Casgn {
            self.push(l, Child::Nil);
        }
        self.push(l, Child::Value(name));
        if let Some(op) = op {
            self.nodes[id].name = op;
            self.push(id, Child::Value(op));
        }
        self.add(id, value);
    }

    fn const_path_op_write(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        let (ty, target, op, ol, value) =
            if let Some(w) = node.as_constant_path_operator_write_node() {
                (
                    Type::OpAsgn,
                    w.target(),
                    Some(w.binary_operator().as_slice()),
                    loc_range(&w.binary_operator_loc()),
                    w.value(),
                )
            } else if let Some(w) = node.as_constant_path_or_write_node() {
                (
                    Type::OrAsgn,
                    w.target(),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            } else {
                let w = node.as_constant_path_and_write_node().unwrap();
                (
                    Type::AndAsgn,
                    w.target(),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            };
        let id = self.op_node(ty, p, range, node, ol);
        let tr = loc_range(&target.location());
        let name = target.name().map_or(&b""[..], |n| n.as_slice());
        let parent = target.parent();
        let l = self.new_node(Type::Casgn, Some(id), tr, Some(target.as_node()));
        self.nodes[l].name = name;
        match parent {
            Some(par) => self.add(l, par),
            None => {
                // `::Foo` is `(casgn (cbase) :Foo)`.
                let d = loc_range(&target.delimiter_loc());
                self.new_node(Type::Other, Some(l), d, None);
            }
        }
        self.push(l, Child::Value(name));
        if let Some(op) = op {
            self.nodes[id].name = op;
            self.push(id, Child::Value(op));
        }
        self.add(id, value);
    }

    fn call_op_write(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        macro_rules! parts {
            ($w:expr) => {{
                let w = $w;
                let ml = w.message_loc().map(|m| loc_range(&m));
                (
                    w.is_safe_navigation(),
                    w.receiver(),
                    w.read_name().as_slice(),
                    ml,
                )
            }};
        }
        let (ty, (safe, recv, name, ml), op, ol, value) =
            if let Some(w) = node.as_call_operator_write_node() {
                (
                    Type::OpAsgn,
                    parts!(&w),
                    Some(w.binary_operator().as_slice()),
                    loc_range(&w.binary_operator_loc()),
                    w.value(),
                )
            } else if let Some(w) = node.as_call_or_write_node() {
                (
                    Type::OrAsgn,
                    parts!(&w),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            } else {
                let w = node.as_call_and_write_node().unwrap();
                (
                    Type::AndAsgn,
                    parts!(&w),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            };
        let id = self.op_node(ty, p, range, node, ol);
        let lr = (range.0, ml.map_or(range.0, |m| m.1));
        let l = self.new_node(
            if safe { Type::Csend } else { Type::Send },
            Some(id),
            lr,
            None,
        );
        self.nodes[l].name = name;
        self.nodes[l].name_loc = ml;
        self.slot(l, recv);
        self.push(l, Child::Value(name));
        if let Some(op) = op {
            self.nodes[id].name = op;
            self.push(id, Child::Value(op));
        }
        self.add(id, value);
    }

    fn index_op_write(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        macro_rules! parts {
            ($w:expr) => {{
                let w = $w;
                (
                    w.receiver(),
                    w.arguments(),
                    w.block(),
                    loc_range(&w.closing_loc()),
                )
            }};
        }
        let (ty, (recv, args, blk, close), op, ol, value) =
            if let Some(w) = node.as_index_operator_write_node() {
                (
                    Type::OpAsgn,
                    parts!(&w),
                    Some(w.binary_operator().as_slice()),
                    loc_range(&w.binary_operator_loc()),
                    w.value(),
                )
            } else if let Some(w) = node.as_index_or_write_node() {
                (
                    Type::OrAsgn,
                    parts!(&w),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            } else {
                let w = node.as_index_and_write_node().unwrap();
                (
                    Type::AndAsgn,
                    parts!(&w),
                    None,
                    loc_range(&w.operator_loc()),
                    w.value(),
                )
            };
        let id = self.op_node(ty, p, range, node, ol);
        let l = self.new_node(Type::Send, Some(id), (range.0, close.1), None);
        self.nodes[l].name = b"[]";
        self.slot(l, recv);
        self.push(l, Child::Value(b"[]"));
        if let Some(a) = args {
            self.add(l, a.as_node());
        }
        if let Some(b) = blk {
            self.add(l, b.as_node());
        }
        if let Some(op) = op {
            self.nodes[id].name = op;
            self.push(id, Child::Value(op));
        }
        self.add(id, value);
    }

    /// An assignment target (`for` index, `mlhs` element).
    fn target(&mut self, p: NodeId, node: Node<'pr>) {
        if let Some(m) = node.as_multi_target_node() {
            let mr = mlhs_range(
                m.lparen_loc(),
                m.rparen_loc(),
                &m.lefts(),
                &m.rest(),
                &m.rights(),
            );
            let ml = self.new_node(Type::Mlhs, Some(p), mr, Some(node));
            self.mlhs_targets(ml, m.lefts(), m.rest(), m.rights(), false);
        } else {
            self.add(p, node);
        }
    }

    fn target_or_add(&mut self, p: NodeId, node: Node<'pr>) {
        self.target(p, node)
    }

    fn mlhs_targets(
        &mut self,
        ml: NodeId,
        lefts: ruby_prism::NodeList<'pr>,
        rest: Option<Node<'pr>>,
        rights: ruby_prism::NodeList<'pr>,
        top: bool,
    ) {
        // `((a, b)) = c`: Parser's `multi_lhs` splats a parenthesized
        // `mlhs_inner` into the outer `mlhs`. The translation parser (3.4+)
        // only does so for the outermost one.
        if lefts.len() == 1
            && rest.is_none()
            && rights.is_empty()
            && (top || !self.ruby34)
            && let Some(inner) = lefts.iter().next().and_then(|n| n.as_multi_target_node())
        {
            return self.mlhs_targets(ml, inner.lefts(), inner.rest(), inner.rights(), top);
        }
        for t in lefts.iter() {
            self.target(ml, t);
        }
        if let Some(r) = rest {
            self.target(ml, r);
        }
        for t in rights.iter() {
            self.target(ml, t);
        }
    }

    fn call_node(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        let c = node.as_call_node().unwrap();
        let name = c.name().as_slice();
        let block = c.block();
        let lit = block.as_ref().and_then(|b| b.as_block_node());
        let recv = c.receiver();
        let args: Vec<Node<'pr>> = c
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        // `/re/ =~ x` with a static regexp literal (Parser's `match_op`).
        if name == b"=~"
            && c.call_operator_loc().is_none()
            && block.is_none()
            && args.len() == 1
            && recv
                .as_ref()
                .is_some_and(|r| r.as_regular_expression_node().is_some())
        {
            let id = self.new_node(Type::MatchWithLvasgn, Some(p), range, Some(node));
            self.add(id, recv.unwrap());
            self.add(id, args.into_iter().next().unwrap());
            self.captures.insert(id, Vec::new());
            return;
        }
        let ty = if c.is_safe_navigation() {
            Type::Csend
        } else {
            Type::Send
        };
        let outer = lit.as_ref().map(|b| {
            let ty = block_type(&b.parameters(), self.ruby34);
            self.new_node(ty, Some(p), range, None)
        });
        let sr = if lit.is_some() {
            send_range_of(&c)
        } else {
            range
        };
        let ml = c.message_loc().map(|m| loc_range(&m));
        let id = self.new_node(ty, Some(outer.unwrap_or(p)), sr, Some(node));
        self.nodes[id].name = name;
        self.nodes[id].name_loc = ml;
        self.slot(id, recv);
        self.push(id, Child::Value(name));
        for a in args {
            self.add(id, a);
        }
        if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
            self.add(id, b);
        }
        if let (Some(o), Some(b)) = (outer, lit) {
            self.block_tail(o, b.parameters(), b.body());
        }
    }

    /// The `args` (or numbered/`it` value) and body of a block.
    fn block_tail(&mut self, blk: NodeId, params: Option<Node<'pr>>, body: Option<Node<'pr>>) {
        match params {
            Some(ps) if ps.as_numbered_parameters_node().is_some() => {
                let n = ps.as_numbered_parameters_node().unwrap().maximum();
                self.push(blk, Child::Value(NUMBERS[(n as usize).min(9)]));
            }
            Some(ps) if ps.as_it_parameters_node().is_some() => {
                if self.ruby34 {
                    self.push(blk, Child::Value(b"it"));
                } else {
                    let r = node_range(&ps);
                    self.new_node(Type::Args, Some(blk), r, None);
                }
            }
            Some(ps) => {
                let r = node_range(&ps);
                let args = self.new_node(Type::Args, Some(blk), r, None);
                if let Some(bp) = ps.as_block_parameters_node() {
                    if let Some(params) = bp.parameters() {
                        self.parameters(args, params);
                    }
                    for l in bp.locals().iter() {
                        let lr = node_range(&l);
                        let name = l
                            .as_block_local_variable_node()
                            .map_or(&b""[..], |b| b.name().as_slice());
                        let s = self.new_node(Type::Shadowarg, Some(args), lr, Some(l));
                        self.nodes[s].name = name;
                        self.nodes[s].name_loc = Some(lr);
                        self.push(s, Child::Value(name));
                    }
                }
            }
            None => {
                let r = self.nodes[blk].end;
                self.new_node(Type::Args, Some(blk), (r, r), None);
            }
        }
        self.slot(blk, body);
    }

    fn parameters(&mut self, args: NodeId, ps: ruby_prism::ParametersNode<'pr>) {
        for n in ps.requireds().iter() {
            self.param(args, n);
        }
        for n in ps.optionals().iter() {
            self.param(args, n);
        }
        if let Some(r) = ps.rest() {
            self.param(args, r);
        }
        for n in ps.posts().iter() {
            self.param(args, n);
        }
        for n in ps.keywords().iter() {
            self.param(args, n);
        }
        if let Some(r) = ps.keyword_rest() {
            self.param(args, r);
        }
        if let Some(b) = ps.block() {
            self.param(args, b);
        }
    }

    fn arg_node(
        &mut self,
        p: NodeId,
        ty: Type,
        node: Node<'pr>,
        name: Option<&'pr [u8]>,
        nl: Option<(usize, usize)>,
    ) -> NodeId {
        let range = node_range(&node);
        let id = self.new_node(ty, Some(p), range, Some(node));
        if let Some(name) = name {
            self.nodes[id].name = name;
            self.push(id, Child::Value(name));
        }
        self.nodes[id].name_loc = nl.or(Some(range));
        id
    }

    fn param(&mut self, p: NodeId, node: Node<'pr>) {
        match node {
            Node::RequiredParameterNode { .. } => {
                let name = node.as_required_parameter_node().unwrap().name().as_slice();
                self.arg_node(p, Type::Arg, node, Some(name), None);
            }
            Node::OptionalParameterNode { .. } => {
                let o = node.as_optional_parameter_node().unwrap();
                let (name, nl, value) = (o.name().as_slice(), loc_range(&o.name_loc()), o.value());
                let id = self.arg_node(p, Type::Optarg, node, Some(name), Some(nl));
                self.add(id, value);
            }
            Node::RestParameterNode { .. } => {
                let r = node.as_rest_parameter_node().unwrap();
                let (name, nl) = (
                    r.name().map(|n| n.as_slice()),
                    r.name_loc().map(|l| loc_range(&l)),
                );
                self.arg_node(p, Type::Restarg, node, name, nl);
            }
            Node::RequiredKeywordParameterNode { .. } => {
                let k = node.as_required_keyword_parameter_node().unwrap();
                let (name, nl) = (k.name().as_slice(), loc_range(&k.name_loc()));
                // `loc.name` excludes the colon.
                self.arg_node(p, Type::Kwarg, node, Some(name), Some((nl.0, nl.1 - 1)));
            }
            Node::OptionalKeywordParameterNode { .. } => {
                let k = node.as_optional_keyword_parameter_node().unwrap();
                let (name, nl, value) = (k.name().as_slice(), loc_range(&k.name_loc()), k.value());
                let id = self.arg_node(p, Type::Kwoptarg, node, Some(name), Some((nl.0, nl.1 - 1)));
                self.add(id, value);
            }
            Node::KeywordRestParameterNode { .. } => {
                let r = node.as_keyword_rest_parameter_node().unwrap();
                let (name, nl) = (
                    r.name().map(|n| n.as_slice()),
                    r.name_loc().map(|l| loc_range(&l)),
                );
                self.arg_node(p, Type::Kwrestarg, node, name, nl);
            }
            Node::NoKeywordsParameterNode { .. } => {
                self.arg_node(p, Type::Kwnilarg, node, None, None);
            }
            Node::ForwardingParameterNode { .. } => {
                self.arg_node(p, Type::ForwardArg, node, None, None);
            }
            Node::BlockParameterNode { .. } => {
                let b = node.as_block_parameter_node().unwrap();
                let (name, nl) = (
                    b.name().map(|n| n.as_slice()),
                    b.name_loc().map(|l| loc_range(&l)),
                );
                self.arg_node(p, Type::Blockarg, node, name, nl);
            }
            Node::MultiTargetNode { .. } => {
                let m = node.as_multi_target_node().unwrap();
                let mr = mlhs_range(
                    m.lparen_loc(),
                    m.rparen_loc(),
                    &m.lefts(),
                    &m.rest(),
                    &m.rights(),
                );
                let (lefts, rest, rights) = (m.lefts(), m.rest(), m.rights());
                let ml = self.new_node(Type::Mlhs, Some(p), mr, Some(node));
                for t in lefts.iter() {
                    self.param(ml, t);
                }
                if let Some(r) = rest {
                    self.param(ml, r);
                }
                for t in rights.iter() {
                    self.param(ml, t);
                }
            }
            Node::SplatNode { .. } => {
                // `*b` inside a destructuring parameter: `(restarg :b)`.
                let s = node.as_splat_node().unwrap();
                let inner = s.expression();
                let name = inner
                    .as_ref()
                    .and_then(|e| e.as_required_parameter_node())
                    .map(|r| r.name().as_slice());
                let nl = inner.as_ref().map(node_range);
                self.arg_node(p, Type::Restarg, node, name, nl);
            }
            Node::ImplicitRestNode { .. } => {}
            _ => self.add(p, node),
        }
    }

    fn begin_node(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        let b = node.as_begin_node().unwrap();
        let kw = b.begin_keyword_loc().is_some();
        let (stmts, rescue, els, ensure) = (
            b.statements(),
            b.rescue_clause(),
            b.else_clause(),
            b.ensure_clause(),
        );
        let target = if kw {
            self.new_node(Type::Kwbegin, Some(p), range, Some(node))
        } else {
            p
        };
        if rescue.is_none() && ensure.is_none() {
            if kw {
                self.stmts_spread(target, stmts);
                if let Some(e) = els {
                    self.stmts_spread(target, e.statements());
                }
            } else {
                if let Some(s) = stmts {
                    self.add(target, s.as_node());
                }
                if let Some(e) = els
                    && let Some(s) = e.statements()
                {
                    self.add(target, s.as_node());
                }
            }
            return;
        }
        let body_range = stmts
            .as_ref()
            .filter(|s| !s.body().is_empty())
            .map(|s| loc_range(&s.location()));
        // Where the translation parser (target Ruby 3.4+) stops looking for
        // a `;` after a rescue clause's exceptions.
        let tail = els
            .as_ref()
            .map(|e| e.location().start() as usize)
            .or(ensure.as_ref().map(|e| e.location().start() as usize))
            .or(b.end_keyword_loc().map(|e| e.start() as usize));
        let limit = |rn: &ruby_prism::RescueNode<'_>| {
            rn.subsequent()
                .map(|s| s.location().start() as usize)
                .or(tail)
                .unwrap_or(usize::MAX)
        };
        // `rescue` node range (`eh_keyword_map(compound_stmt, nil, rescue_bodies, else_t, else_)`).
        let mut rescue_range = None;
        if let Some(r) = &rescue {
            let mut first = None;
            let mut last_end = 0;
            let mut cur = Some(r.as_node());
            while let Some(n) = cur {
                let rn = n.as_rescue_node().unwrap();
                let rr = resbody_range(&rn, self.src, self.ruby34, limit(&rn));
                first.get_or_insert(rr.0);
                last_end = rr.1;
                cur = rn.subsequent().map(|s| s.as_node());
            }
            let begin = body_range.map_or(first.unwrap(), |b| b.0);
            let end = match &els {
                Some(e) => match e.statements().filter(|s| !s.body().is_empty()) {
                    Some(s) => s.location().end() as usize,
                    None => e.else_keyword_loc().end() as usize,
                },
                None => last_end,
            };
            rescue_range = Some((begin, end));
        }
        let ens = ensure.as_ref().map(|e| {
            let kwr = loc_range(&e.ensure_keyword_loc());
            let begin = rescue_range.or(body_range).map_or(kwr.0, |r| r.0);
            let end = e
                .statements()
                .filter(|s| !s.body().is_empty())
                .map_or(kwr.1, |s| s.location().end() as usize);
            (begin, end)
        });
        let ens_id = ens.map(|r| self.new_node(Type::Ensure, Some(target), r, None));
        let outer = ens_id.unwrap_or(target);
        match rescue {
            Some(r) => {
                let rid = self.new_node(Type::Rescue, Some(outer), rescue_range.unwrap(), None);
                self.stmts_slot(rid, stmts);
                let mut cur = Some(r);
                while let Some(rn) = cur {
                    let next = rn.subsequent();
                    let l = limit(&rn);
                    self.resbody(rid, rn, l);
                    cur = next;
                }
                match els {
                    Some(e) => self.stmts_slot(rid, e.statements()),
                    None => self.push(rid, Child::Nil),
                }
            }
            None => self.stmts_slot(outer, stmts),
        }
        if let (Some(eid), Some(e)) = (ens_id, ensure) {
            self.stmts_slot(eid, e.statements());
        }
    }

    fn resbody(&mut self, p: NodeId, rn: ruby_prism::RescueNode<'pr>, limit: usize) {
        let rr = resbody_range(&rn, self.src, self.ruby34, limit);
        let kw = loc_range(&rn.keyword_loc());
        let id = self.new_node(Type::Resbody, Some(p), rr, Some(rn.as_node()));
        self.nodes[id].op_loc = Some(kw);
        let excs: Vec<Node<'pr>> = rn.exceptions().iter().collect();
        if excs.is_empty() {
            self.push(id, Child::Nil);
        } else {
            let r = (node_range(&excs[0]).0, node_range(excs.last().unwrap()).1);
            let a = self.new_node(Type::Array, Some(id), r, None);
            for e in excs {
                self.add(a, e);
            }
        }
        match rn.reference() {
            Some(r) => self.add(id, r),
            None => self.push(id, Child::Nil),
        }
        self.stmts_slot(id, rn.statements());
    }

    fn if_node(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        let i = node.as_if_node().unwrap();
        let modifier = i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
            && i.end_keyword_loc().is_none();
        let (pred, stmts, sub) = (i.predicate(), i.statements(), i.subsequent());
        let mut range = range;
        if i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif") {
            // Parser's `condition_map` without `end`: the else part, the
            // `else` keyword, the body, `then`, or the condition.
            range.1 = if let Some(sub) = &sub {
                match sub.as_else_node() {
                    Some(e) => match e.statements().filter(|s| !s.body().is_empty()) {
                        Some(s) => s.location().end() as usize,
                        None => e.else_keyword_loc().end() as usize,
                    },
                    None => self.elsif_end(sub),
                }
            } else if let Some(s) = stmts.as_ref().filter(|s| !s.body().is_empty()) {
                s.location().end() as usize
            } else if let Some(t) = i.then_keyword_loc() {
                t.end() as usize
            } else {
                node_range(&pred).1
            };
        }
        let id = self.new_node(Type::If, Some(p), range, Some(node));
        self.nodes[id].modifier = modifier;
        self.add(id, pred);
        self.stmts_slot(id, stmts);
        self.slot(id, sub);
    }

    /// The end of an `elsif` node's Parser range.
    fn elsif_end(&self, node: &Node<'pr>) -> usize {
        let Some(i) = node.as_if_node() else {
            return node_range(node).1;
        };
        if let Some(sub) = i.subsequent() {
            return match sub.as_else_node() {
                Some(e) => match e.statements().filter(|s| !s.body().is_empty()) {
                    Some(s) => s.location().end() as usize,
                    None => e.else_keyword_loc().end() as usize,
                },
                None => self.elsif_end(&sub),
            };
        }
        if let Some(s) = i.statements().filter(|s| !s.body().is_empty()) {
            return s.location().end() as usize;
        }
        if let Some(t) = i.then_keyword_loc() {
            return t.end() as usize;
        }
        node_range(&i.predicate()).1
    }

    fn unless_node(&mut self, p: NodeId, node: Node<'pr>) {
        let range = node_range(&node);
        let u = node.as_unless_node().unwrap();
        let modifier = u.end_keyword_loc().is_none();
        let (pred, stmts, els) = (u.predicate(), u.statements(), u.else_clause());
        let id = self.new_node(Type::If, Some(p), range, Some(node));
        self.nodes[id].modifier = modifier;
        self.add(id, pred);
        self.stmts_slot(id, els.and_then(|e| e.statements()));
        self.stmts_slot(id, stmts);
    }

    // ---- queries -----------------------------------------------------

    pub fn ty(&self, n: NodeId) -> Type {
        self.nodes[n].ty
    }

    pub fn parent(&self, n: NodeId) -> Option<NodeId> {
        self.nodes[n].parent
    }

    pub fn range(&self, n: NodeId) -> (usize, usize) {
        (self.nodes[n].begin, self.nodes[n].end)
    }

    /// `children[i]` (negative counts from the end), `None` past the end.
    pub fn child(&self, n: NodeId, i: isize) -> Option<Child<'pr>> {
        let c = &self.nodes[n].children;
        let i = if i < 0 { c.len() as isize + i } else { i };
        if i < 0 {
            return None;
        }
        c.get(i as usize).copied()
    }

    /// The node at `children[i]`, if it is a node.
    pub fn child_node(&self, n: NodeId, i: isize) -> Option<NodeId> {
        match self.child(n, i) {
            Some(Child::Node(c)) => Some(c),
            _ => None,
        }
    }

    /// `each_child_node`.
    pub fn child_nodes(&self, n: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        self.nodes[n].children.iter().filter_map(|c| match c {
            Child::Node(c) => Some(*c),
            _ => None,
        })
    }

    /// `sibling_index`.
    pub fn sibling_index(&self, n: NodeId) -> Option<usize> {
        let p = self.parent(n)?;
        self.nodes[p]
            .children
            .iter()
            .position(|c| *c == Child::Node(n))
    }

    /// `each_ancestor`: parents up to the root.
    pub fn ancestors(&self, n: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        std::iter::successors(self.parent(n), move |&p| self.parent(p))
    }

    /// `each_descendant`, depth-first, preorder.
    pub fn descendants(&self, n: NodeId) -> Vec<NodeId> {
        let mut out = Vec::new();
        let mut stack: Vec<NodeId> = self.child_nodes(n).collect();
        stack.reverse();
        while let Some(c) = stack.pop() {
            out.push(c);
            let start = stack.len();
            stack.extend(self.child_nodes(c));
            stack[start..].reverse();
        }
        out
    }

    /// `Range#contains?` of the two nodes' source ranges, or identity
    /// (upstream's `Variable#covers?`).
    pub fn covers(&self, container: NodeId, node: NodeId) -> bool {
        container == node || {
            let (cb, ce) = self.range(container);
            let (nb, ne) = self.range(node);
            nb >= cb && ne <= ce
        }
    }

    /// The value of an assignment (`AsgnNode#expression`, `OpAsgnNode#expression`).
    pub fn expression(&self, n: NodeId) -> Option<NodeId> {
        match self.ty(n) {
            Type::Lvasgn | Type::Ivasgn | Type::Cvasgn | Type::Gvasgn => self.child_node(n, 1),
            Type::Casgn => self.child_node(n, 2),
            Type::OpAsgn => self.child_node(n, 2),
            Type::OrAsgn | Type::AndAsgn | Type::Masgn => self.child_node(n, 1),
            _ => None,
        }
    }

    /// Parser's structural `==` (`AST::Node#==`): same type and equal
    /// children. Literal leaves (and `- 1`, a literal under
    /// parser_whitequark) compare by `util::parser_eq`'s Parser
    /// serialization, so `'a' == "a"`, `0x10 == 16`, `%w[a] == ['a']`.
    pub fn parser_eq(&self, a: NodeId, b: NodeId) -> bool {
        if a == b {
            return true;
        }
        if let (Some(ka), Some(kb)) = (self.literal_key(a), self.literal_key(b)) {
            return ka == kb;
        }
        let (na, nb) = (&self.nodes[a], &self.nodes[b]);
        if na.ty != nb.ty || na.children.len() != nb.children.len() {
            return false;
        }
        if na.ty == Type::Other {
            let same_kind = match (&na.prism, &nb.prism) {
                (Some(x), Some(y)) => std::mem::discriminant(x) == std::mem::discriminant(y),
                (None, None) => true,
                _ => false,
            };
            if !same_kind || na.name != nb.name {
                return false;
            }
        }
        if na.children.is_empty() && na.name != nb.name {
            return false;
        }
        na.children
            .iter()
            .zip(nb.children.iter())
            .all(|(x, y)| match (x, y) {
                (Child::Node(x), Child::Node(y)) => self.parser_eq(*x, *y),
                (Child::Nil, Child::Nil) => true,
                (Child::Value(x), Child::Value(y)) => x == y,
                _ => false,
            })
    }

    /// The Parser serialization of a literal leaf: a node mirrored
    /// generically without children, or a sign folded into a numeric
    /// literal. `None` for every other node.
    fn literal_key(&self, n: NodeId) -> Option<Vec<u8>> {
        let node = &self.nodes[n];
        let p = node.prism.as_ref()?;
        // `1i`, or `- 1i` folded: Parser's `(complex (0+1i))`, whose value
        // compares with `==` (`1i == 1.0i == 1ri`), not as `eql?`.
        let (imaginary, neg) = match p.as_call_node() {
            Some(c) if node.ty == Type::Send && self.fold_signed_numeric => {
                match signed_numeric(&c) {
                    Some(r) if r.as_imaginary_node().is_some() => {
                        (r.as_imaginary_node(), c.name().as_slice() == b"-@")
                    }
                    _ => (None, false),
                }
            }
            _ => (p.as_imaginary_node(), false),
        };
        if let Some(i) = imaginary
            && let Some((negative, num, den)) = exact_value(&i.numeric(), neg)
        {
            return Some(format!("complex {negative} {num}/{den}").into_bytes());
        }
        let literal = match node.ty {
            Type::Other => node.children.is_empty() || p.as_imaginary_node().is_some(),
            Type::Send => {
                self.fold_signed_numeric
                    && p.as_call_node()
                        .is_some_and(|c| signed_numeric(&c).is_some())
            }
            _ => false,
        };
        literal.then(|| {
            ParserEq {
                src: self.src,
                file_path: self.file_path,
                fold_signed_numeric: self.fold_signed_numeric,
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: false,
                transcoded: self.transcoded,
                numblock: true,
            }
            .sexp(p)
        })
    }

    /// An S-expression of the tree, for debugging.
    #[allow(dead_code)]
    pub fn sexp(&self, n: NodeId) -> String {
        let node = &self.nodes[n];
        let mut s = format!("({:?}", node.ty);
        for c in &node.children {
            match c {
                Child::Node(c) => {
                    s.push(' ');
                    s.push_str(&self.sexp(*c));
                }
                Child::Nil => s.push_str(" nil"),
                Child::Value(v) => {
                    s.push_str(" :");
                    s.push_str(&String::from_utf8_lossy(v));
                }
            }
        }
        s.push(')');
        s
    }
}

const NUMBERS: [&[u8]; 10] = [b"0", b"1", b"2", b"3", b"4", b"5", b"6", b"7", b"8", b"9"];

fn block_type(params: &Option<Node<'_>>, ruby34: bool) -> Type {
    match params {
        Some(p) if p.as_numbered_parameters_node().is_some() => Type::Numblock,
        Some(p) if p.as_it_parameters_node().is_some() && ruby34 => Type::Itblock,
        _ => Type::Block,
    }
}

/// The Parser `send` range of a call with a literal block.
fn send_range_of(call: &ruby_prism::CallNode<'_>) -> (usize, usize) {
    crate::cops::util::send_range(call)
}

fn mlhs_range(
    lparen: Option<ruby_prism::Location<'_>>,
    rparen: Option<ruby_prism::Location<'_>>,
    lefts: &ruby_prism::NodeList<'_>,
    rest: &Option<Node<'_>>,
    rights: &ruby_prism::NodeList<'_>,
) -> (usize, usize) {
    if let (Some(l), Some(r)) = (lparen, rparen) {
        return (l.start() as usize, r.end() as usize);
    }
    let mut ranges: Vec<(usize, usize)> = lefts.iter().map(|n| node_range(&n)).collect();
    if let Some(r) = rest
        .as_ref()
        .filter(|r| r.as_implicit_rest_node().is_none())
    {
        ranges.push(node_range(r));
    }
    ranges.extend(rights.iter().map(|n| node_range(&n)));
    match (ranges.first(), ranges.last()) {
        (Some(f), Some(l)) => (f.0, l.1),
        _ => (0, 0),
    }
}

/// Parser's `rescue_body_map` expression: the keyword through the body, or
/// else `then`, the variable, the exception list or the keyword. The
/// `then` token is the `then` keyword or a `;` right after (Parser gem), or
/// only a `;` after any whitespace before `limit` (Prism's translation
/// parser, `srange_semicolon`).
fn resbody_range(
    rn: &ruby_prism::RescueNode<'_>,
    src: &[u8],
    ruby34: bool,
    limit: usize,
) -> (usize, usize) {
    let kw = loc_range(&rn.keyword_loc());
    let end = if let Some(s) = rn.statements().filter(|s| !s.body().is_empty()) {
        s.location().end() as usize
    } else if ruby34 {
        let end = if let Some(r) = rn.reference() {
            node_range(&r).1
        } else if let Some(e) = rn.exceptions().iter().last() {
            node_range(&e).1
        } else {
            kw.1
        };
        let mut i = end;
        while i < src.len().min(limit) && crate::cops::util::is_space(src[i]) {
            i += 1;
        }
        if i < limit && src.get(i) == Some(&b';') {
            i + 1
        } else {
            end
        }
    } else if let Some(t) = rn.then_keyword_loc() {
        t.end() as usize
    } else {
        let end = if let Some(r) = rn.reference() {
            node_range(&r).1
        } else if let Some(e) = rn.exceptions().iter().last() {
            node_range(&e).1
        } else {
            kw.1
        };
        // A `;` right after is Parser's `then` token.
        let mut i = end;
        while i < src.len() && matches!(src[i], b' ' | b'\t') {
            i += 1;
        }
        if src.get(i) == Some(&b';') {
            i + 1
        } else {
            end
        }
    };
    (kw.0, end)
}

// ---------------------------------------------------------------------
// The force.
// ---------------------------------------------------------------------

/// `VariableForce::Scope`: a context of local variable visibility.
#[derive(Clone)]
pub struct Scope<'pr> {
    pub node: NodeId,
    /// The scope's variables in declaration order (`variables.each_value`).
    pub variables: Vec<VarId>,
    by_name: HashMap<&'pr [u8], usize>,
    /// The root of a file that is not itself a scope node.
    pub naked_top_level: bool,
    /// The scope node's ancestors (for `belong_to_outer_scope?`).
    ancestors: Vec<NodeId>,
}

impl<'pr> Scope<'pr> {
    /// `scope.variables[name]`.
    pub fn variable(&self, name: &[u8]) -> Option<VarId> {
        self.by_name.get(name).map(|&i| self.variables[i])
    }
}

/// `VariableForce::Variable`.
#[derive(Clone)]
pub struct Variable<'pr> {
    pub name: &'pr [u8],
    pub declaration_node: NodeId,
    pub scope: ScopeId,
    pub assignments: Vec<AsgnId>,
    pub references: Vec<Reference>,
    pub captured_by_block: bool,
}

/// `VariableForce::Reference`. Its node is an `lvar`, an operator
/// assignment, a `zsuper` or a `binding` send.
// Read by the later VariableForce ports (unused-argument cops).
#[allow(dead_code)]
#[derive(Clone, Copy)]
pub struct Reference {
    pub node: NodeId,
    pub scope: ScopeId,
    pub branch: Option<Branch>,
}

/// `VariableForce::Assignment`. Its node is an `lvasgn` or a
/// `match_with_lvasgn`.
#[derive(Clone)]
pub struct Assignment {
    pub node: NodeId,
    pub variable: VarId,
    pub referenced: bool,
    pub references: Vec<NodeId>,
    pub reassigned: bool,
    pub branch: Option<Branch>,
}

/// The control structures of `VariableForce::Branch`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchType {
    If,
    While,
    Until,
    WhilePost,
    UntilPost,
    Case,
    CaseMatch,
    For,
    And,
    AndAsgn,
    Or,
    OrAsgn,
    OpAsgn,
    Rescue,
    Ensure,
}

impl BranchType {
    fn of(ty: Type) -> Option<BranchType> {
        Some(match ty {
            Type::If => BranchType::If,
            Type::While => BranchType::While,
            Type::Until => BranchType::Until,
            Type::WhilePost => BranchType::WhilePost,
            Type::UntilPost => BranchType::UntilPost,
            Type::Case => BranchType::Case,
            Type::CaseMatch => BranchType::CaseMatch,
            Type::For => BranchType::For,
            Type::And => BranchType::And,
            Type::AndAsgn => BranchType::AndAsgn,
            Type::Or => BranchType::Or,
            Type::OrAsgn => BranchType::OrAsgn,
            Type::OpAsgn => BranchType::OpAsgn,
            Type::Rescue => BranchType::Rescue,
            Type::Ensure => BranchType::Ensure,
            _ => return None,
        })
    }
}

/// `VariableForce::Branch::Base`: `child_node` of `control_node`, seen from
/// `scope`. Equality is upstream's: same control and child node.
#[derive(Clone, Copy, Debug)]
pub struct Branch {
    pub child: NodeId,
    pub control: NodeId,
    pub ty: BranchType,
    pub scope: ScopeId,
}

impl PartialEq for Branch {
    fn eq(&self, other: &Branch) -> bool {
        self.control == other.control && self.child == other.child
    }
}

/// The hooks upstream's cops override (`VariableTable#invoke_hook`). Each
/// gets the force's current state.
#[allow(unused_variables)]
pub trait Hooks<'pr> {
    fn before_entering_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {}
    fn after_entering_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {}
    fn before_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {}
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {}
    /// The variable is built but not yet in its scope's table.
    fn before_declaring_variable(&mut self, vf: &VariableForce<'_, 'pr>, var: VarId) {}
    fn after_declaring_variable(&mut self, vf: &VariableForce<'_, 'pr>, var: VarId) {}
}

/// The force's state: the variable table and everything it has recorded.
pub struct VariableForce<'t, 'pr> {
    pub tree: &'t Tree<'pr>,
    pub scopes: Vec<Scope<'pr>>,
    pub variables: Vec<Variable<'pr>>,
    pub assignments: Vec<Assignment>,
    /// `VariableTable#scope_stack`.
    pub scope_stack: Vec<ScopeId>,
    scanned: Vec<bool>,
    /// `after_leaving_scope` calls so far (1-based ordinal of the last).
    leaves: usize,
    /// Where the shared force stops ([`Self::run_joined`]).
    stop: Option<Stop>,
    /// The force stopped: no more hooks, no more walking.
    stopped: bool,
    /// The tables as they were when the force stopped, restored when
    /// [`Self::run_joined`] returns: upstream's walk ended there, so a cop
    /// that reads them afterwards (`Style/InfiniteLoop`,
    /// `Style/MapIntoArray`) must not see what the unwinding records.
    frozen: Option<Frozen<'pr>>,
}

type Frozen<'pr> = (Vec<Scope<'pr>>, Vec<Variable<'pr>>, Vec<Assignment>);

/// The cops that join upstream's `VariableForce`, in registry order.
/// Upstream runs one force for all of them that are in a team (per
/// `Commissioner`: under `-a`/`-A` the correcting cops and the others each
/// get their own), so an exception in one cop's hook stops the force for all
/// of them. The runner keeps them together: all native or all in the bridge
/// (`ConfigPlan::new`), and tells each native one which of them share its
/// force on the file ([`crate::cops::FileContext::force_cops`]).
pub const JOINING_COPS: [&str; 8] = [
    "Lint/ShadowedArgument",
    "Lint/ShadowingOuterLocalVariable",
    "Lint/UnderscorePrefixedVariableName",
    "Lint/UnusedBlockArgument",
    "Lint/UnusedMethodArgument",
    "Lint/UselessAssignment",
    "Style/InfiniteLoop",
    "Style/MapIntoArray",
];

const USELESS_ASSIGNMENT: &str = "Lint/UselessAssignment";

/// Where the shared force stops for one cop: at the `event`-th
/// `after_leaving_scope` call, which the cop gets (`deliver`) when it comes
/// before the raising cop in the team, and does not when it comes after.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    pub event: usize,
    pub deliver: bool,
}

/// Whether `Lint/UselessAssignment`'s correction of some assignment could
/// raise (`correction_raises` there): an `lvasgn` without a value that is
/// not an exception, multiple, rest, `for` or operator assignment
/// (`for (a, b), c in x`). A cheap superset, so that the force runs that
/// cop's checker for the abort point only on such files.
fn useless_assignment_may_raise(tree: &Tree<'_>) -> bool {
    let probe = VariableForce {
        tree,
        scopes: Vec::new(),
        variables: Vec::new(),
        assignments: Vec::new(),
        scope_stack: Vec::new(),
        scanned: Vec::new(),
        leaves: 0,
        stop: None,
        stopped: false,
        frozen: None,
    };
    (0..tree.nodes.len()).any(|n| {
        tree.ty(n) == Type::Lvasgn
            && tree.expression(n).is_none()
            && !tree.parent(n).is_some_and(|p| tree.ty(p) == Type::Resbody)
            && probe.meta_node(n).is_none_or(|m| {
                !(tree.ty(m).is_operator_assignment()
                    || matches!(tree.ty(m), Type::Masgn | Type::Splat | Type::For))
            })
    })
}

impl<'t, 'pr> VariableForce<'t, 'pr> {
    /// `VariableForce#investigate`: walks the file, calling `hooks`.
    pub fn run<H: Hooks<'pr>>(tree: &'t Tree<'pr>, hooks: &mut H) -> VariableForce<'t, 'pr> {
        Self::run_until(tree, hooks, None)
    }

    /// [`Self::run`] for `cop` as one of the cops sharing upstream's force
    /// on `file`: when `Lint/UselessAssignment` shares it
    /// ([`crate::cops::FileContext::force_cops`]) and raises its
    /// `NoMethodError` (a `Force::HookError`, see
    /// `lint_useless_assignment.rs`), the walk stops where upstream's
    /// `Force#run_hook` re-raised: cops before it in the team still get that
    /// `after_leaving_scope`, cops after it do not, and nobody gets any hook
    /// after it. A cop not in `force_cops` (unit tests) runs the whole walk.
    pub fn run_joined<H: Hooks<'pr>>(
        tree: &'t Tree<'pr>,
        hooks: &mut H,
        cop: &str,
        file: &crate::cops::FileContext<'_>,
    ) -> VariableForce<'t, 'pr> {
        Self::run_until(tree, hooks, Self::stop_for(tree, cop, file))
    }

    /// Where the shared force stops for `cop` on `file`, if it does.
    pub fn stop_for(
        tree: &Tree<'pr>,
        cop: &str,
        file: &crate::cops::FileContext<'_>,
    ) -> Option<Stop> {
        let (me, raiser) = {
            let group = file.force_cops.borrow();
            let me = group.iter().position(|c| *c == cop)?;
            let raiser = group.iter().position(|c| *c == USELESS_ASSIGNMENT)?;
            (me, raiser)
        };
        let event = (*file.vf_abort.get_or_init(|| {
            if useless_assignment_may_raise(tree) {
                crate::cops::lint_useless_assignment::abort_event(tree, file)
            } else {
                None
            }
        }))?;
        Some(Stop {
            event,
            deliver: me <= raiser,
        })
    }

    fn run_until<H: Hooks<'pr>>(
        tree: &'t Tree<'pr>,
        hooks: &mut H,
        stop: Option<Stop>,
    ) -> VariableForce<'t, 'pr> {
        let mut vf = VariableForce {
            tree,
            scopes: Vec::new(),
            variables: Vec::new(),
            assignments: Vec::new(),
            scope_stack: Vec::new(),
            scanned: vec![false; tree.nodes.len()],
            leaves: 0,
            stop,
            stopped: false,
            frozen: None,
        };
        if let Some(root) = tree.root {
            vf.push_scope(root, hooks);
            vf.process_node(root, hooks);
            vf.pop_scope(hooks);
        }
        if let Some((scopes, variables, assignments)) = vf.frozen.take() {
            vf.scopes = scopes;
            vf.variables = variables;
            vf.assignments = assignments;
        }
        vf
    }

    // ---- VariableTable ------------------------------------------------

    fn push_scope<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) -> ScopeId {
        let t = self.tree;
        let id = self.scopes.len();
        self.scopes.push(Scope {
            node,
            variables: Vec::new(),
            by_name: HashMap::new(),
            naked_top_level: !t.ty(node).is_scope(),
            ancestors: t.ancestors(node).collect(),
        });
        if !self.stopped {
            hooks.before_entering_scope(self, id);
        }
        self.scope_stack.push(id);
        if !self.stopped {
            hooks.after_entering_scope(self, id);
        }
        id
    }

    fn pop_scope<H: Hooks<'pr>>(&mut self, hooks: &mut H) {
        let id = *self.scope_stack.last().unwrap();
        if !self.stopped {
            hooks.before_leaving_scope(self, id);
        }
        self.scope_stack.pop();
        if self.stopped {
            return;
        }
        self.leaves += 1;
        match self.stop {
            Some(s) if s.event == self.leaves => {
                if s.deliver {
                    hooks.after_leaving_scope(self, id);
                }
                self.stopped = true;
                self.frozen = Some((
                    self.scopes.clone(),
                    self.variables.clone(),
                    self.assignments.clone(),
                ));
            }
            _ => hooks.after_leaving_scope(self, id),
        }
    }

    /// `VariableTable#current_scope`.
    pub fn current_scope(&self) -> ScopeId {
        *self.scope_stack.last().unwrap()
    }

    fn declare_variable<H: Hooks<'pr>>(
        &mut self,
        name: &'pr [u8],
        node: NodeId,
        hooks: &mut H,
    ) -> VarId {
        let scope = self.current_scope();
        let id = self.variables.len();
        self.variables.push(Variable {
            name,
            declaration_node: node,
            scope,
            assignments: Vec::new(),
            references: Vec::new(),
            captured_by_block: false,
        });
        if !self.stopped {
            hooks.before_declaring_variable(self, id);
        }
        let s = &mut self.scopes[scope];
        match s.by_name.get(name) {
            Some(&i) => s.variables[i] = id,
            None => {
                s.by_name.insert(name, s.variables.len());
                s.variables.push(id);
            }
        }
        if !self.stopped {
            hooks.after_declaring_variable(self, id);
        }
        id
    }

    fn assign_to_variable(&mut self, name: &[u8], node: NodeId) {
        let Some(var) = self.find_variable(name) else {
            return;
        };
        self.mark_variable_as_captured_by_block_if_so(var);
        self.variable_assign(var, node);
    }

    fn reference_variable(&mut self, name: &[u8], node: NodeId) {
        let Some(var) = self.find_variable(name) else {
            return;
        };
        self.mark_variable_as_captured_by_block_if_so(var);
        self.variable_reference(var, node);
    }

    /// `VariableTable#find_variable`.
    pub fn find_variable(&self, name: &[u8]) -> Option<VarId> {
        for &s in self.scope_stack.iter().rev() {
            let scope = &self.scopes[s];
            if let Some(v) = scope.variable(name) {
                return Some(v);
            }
            if !self.tree.ty(scope.node).is_any_block() {
                return None;
            }
        }
        None
    }

    /// `VariableTable#variable_exist?`.
    pub fn variable_exist(&self, name: &[u8]) -> bool {
        self.find_variable(name).is_some()
    }

    /// `VariableTable#accessible_variables`.
    pub fn accessible_variables(&self) -> Vec<VarId> {
        let mut out = Vec::new();
        for &s in self.scope_stack.iter().rev() {
            let scope = &self.scopes[s];
            out.extend(scope.variables.iter().copied());
            if !self.tree.ty(scope.node).is_any_block() {
                break;
            }
        }
        out
    }

    fn mark_variable_as_captured_by_block_if_so(&mut self, var: VarId) {
        let cur = self.current_scope();
        if !self.tree.ty(self.scopes[cur].node).is_any_block() {
            return;
        }
        // `Scope#==` compares nodes.
        if self.scopes[self.variables[var].scope].node == self.scopes[cur].node {
            return;
        }
        self.variables[var].captured_by_block = true;
    }

    // ---- Variable -----------------------------------------------------

    fn variable_assign(&mut self, var: VarId, node: NodeId) {
        let scope = self.variables[var].scope;
        let branch = self.branch_of(node, scope);
        let id = self.assignments.len();
        self.assignments.push(Assignment {
            node,
            variable: var,
            referenced: false,
            references: Vec::new(),
            reassigned: false,
            branch,
        });
        // `mark_last_as_reassigned!`
        if !self.variables[var].captured_by_block
            && let Some(&last) = self.variables[var].assignments.last()
            && branch == self.assignments[last].branch
        {
            self.assignment_reassigned(last);
        }
        self.variables[var].assignments.push(id);
    }

    /// `Variable#reference!`.
    fn variable_reference(&mut self, var: VarId, node: NodeId) {
        let scope = self.variables[var].scope;
        let rbranch = self.branch_of(node, scope);
        self.variables[var].references.push(Reference {
            node,
            scope,
            branch: rbranch,
        });
        let mut consumed: Vec<Branch> = Vec::new();
        let asgns = self.variables[var].assignments.clone();
        for &a in asgns.iter().rev() {
            let ab = self.assignments[a].branch;
            if let Some(b) = ab
                && consumed.contains(&b)
            {
                continue;
            }
            if !self.run_exclusively(ab, rbranch) {
                self.assignment_reference(a, node);
            }
            if self.in_modifier_conditional(a, node) {
                continue;
            }
            let Some(b) = ab else { break };
            if Some(b) == rbranch {
                break;
            }
            if !(self.may_run_incompletely(b) || self.exception_may_reach(b, node)) {
                consumed.push(b);
            }
        }
    }

    fn in_modifier_conditional(&self, a: AsgnId, reference_node: NodeId) -> bool {
        let t = self.tree;
        let Some(conditional) = self.modifier_conditional_of(self.assignments[a].node) else {
            return false;
        };
        let cond = t.child_node(conditional, 0).unwrap();
        t.covers(conditional, reference_node) && !t.covers(cond, reference_node)
    }

    fn modifier_conditional_of(&self, node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        t.ancestors(node).find(|&c| {
            matches!(t.ty(c), Type::If | Type::While | Type::Until)
                && t.nodes[c].modifier
                && t.child_node(c, 0).is_some_and(|cond| t.covers(cond, node))
        })
    }

    fn exception_may_reach(&self, branch: Branch, reference_node: NodeId) -> bool {
        let t = self.tree;
        let mut cur = self.branch_parent(branch);
        while let Some(anc) = cur {
            if self.may_run_incompletely(anc)
                && !t.covers(anc.child, reference_node)
                && (t.ty(anc.control) == Type::Rescue || t.covers(anc.control, reference_node))
            {
                return true;
            }
            cur = self.branch_parent(anc);
        }
        false
    }

    // ---- Assignment ---------------------------------------------------

    fn assignment_reference(&mut self, a: AsgnId, node: NodeId) {
        let asg = &mut self.assignments[a];
        asg.references.push(node);
        asg.referenced = true;
    }

    fn assignment_reassigned(&mut self, a: AsgnId) {
        let asg = &mut self.assignments[a];
        if !asg.referenced {
            asg.reassigned = true;
        }
    }

    /// `Assignment#used?`.
    pub fn assignment_used(&self, a: AsgnId) -> bool {
        let asg = &self.assignments[a];
        let var = &self.variables[asg.variable];
        (!asg.reassigned && var.captured_by_block && !var.references.is_empty()) || asg.referenced
    }

    /// `Assignment#regexp_named_capture?`.
    pub fn regexp_named_capture(&self, a: AsgnId) -> bool {
        self.tree.ty(self.assignments[a].node) == Type::MatchWithLvasgn
    }

    /// `Assignment#exception_assignment?`.
    pub fn exception_assignment(&self, a: AsgnId) -> bool {
        let t = self.tree;
        let node = self.assignments[a].node;
        t.parent(node).is_some_and(|p| {
            t.ty(p) == Type::Resbody && t.child_node(p, 1).is_some_and(|v| t.parser_eq(v, node))
        })
    }

    /// `Assignment#meta_assignment_node`.
    pub fn meta_assignment_node(&self, a: AsgnId) -> Option<NodeId> {
        self.meta_node(self.assignments[a].node)
    }

    fn meta_node(&self, node: NodeId) -> Option<NodeId> {
        self.operator_assignment_node(node)
            .or_else(|| self.multiple_assignment_node(node))
            .or_else(|| self.rest_assignment_node(node))
            .or_else(|| self.for_assignment_node(node))
    }

    /// `Assignment#operator_assignment?`.
    pub fn operator_assignment(&self, a: AsgnId) -> bool {
        self.meta_assignment_node(a)
            .is_some_and(|m| self.tree.ty(m).is_operator_assignment())
    }

    /// `Assignment#multiple_assignment?`.
    pub fn multiple_assignment(&self, a: AsgnId) -> bool {
        self.meta_assignment_node(a)
            .is_some_and(|m| self.tree.ty(m) == Type::Masgn)
    }

    /// `Assignment#rest_assignment?`.
    pub fn rest_assignment(&self, a: AsgnId) -> bool {
        self.meta_assignment_node(a)
            .is_some_and(|m| self.tree.ty(m) == Type::Splat)
    }

    /// `Assignment#for_assignment?`.
    pub fn for_assignment(&self, a: AsgnId) -> bool {
        self.meta_assignment_node(a)
            .is_some_and(|m| self.tree.ty(m) == Type::For)
    }

    /// `Assignment#operator`: the source of `loc.operator` of the meta
    /// assignment node (or of the assignment itself).
    pub fn operator(&self, a: AsgnId) -> &'pr [u8] {
        let n = self
            .meta_assignment_node(a)
            .unwrap_or(self.assignments[a].node);
        match self.tree.nodes[n].op_loc {
            Some((b, e)) => &self.tree.src[b..e],
            None => b"",
        }
    }

    fn operator_assignment_node(&self, node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        let p = t.parent(node)?;
        if !t.ty(p).is_operator_assignment() || t.sibling_index(node) != Some(0) {
            return None;
        }
        Some(p)
    }

    fn multiple_assignment_node(&self, node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        let mut candidate = t.parent(node)?;
        if t.ty(candidate) == Type::Splat {
            candidate = t.parent(candidate)?;
        }
        if t.ty(candidate) != Type::Mlhs {
            return None;
        }
        let grandparent = t.parent(t.parent(node)?)?;
        if let Some(n) = self.find_multiple_assignment_node(grandparent) {
            return Some(n);
        }
        if t.ty(grandparent) != Type::Masgn {
            return None;
        }
        Some(grandparent)
    }

    fn find_multiple_assignment_node(&self, grandparent: NodeId) -> Option<NodeId> {
        let t = self.tree;
        if t.ty(grandparent) != Type::Mlhs {
            return None;
        }
        let parent = t.parent(grandparent)?;
        if t.ty(parent) == Type::Masgn {
            return Some(parent);
        }
        self.find_multiple_assignment_node(parent)
    }

    fn rest_assignment_node(&self, node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        let p = t.parent(node)?;
        (t.ty(p) == Type::Splat).then_some(p)
    }

    fn for_assignment_node(&self, node: NodeId) -> Option<NodeId> {
        let t = self.tree;
        let p = t.parent(node)?;
        if t.ty(p) == Type::For {
            return Some(p);
        }
        let gp = t.parent(p);
        if t.ty(p) == Type::Mlhs && gp.is_some_and(|g| t.ty(g) == Type::For) {
            return gp;
        }
        None
    }

    // ---- Variable predicates ------------------------------------------

    /// `Variable#referenced?`.
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn variable_referenced(&self, v: VarId) -> bool {
        !self.variables[v].references.is_empty()
    }

    /// `Variable#used?`.
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn variable_used(&self, v: VarId) -> bool {
        self.variables[v].captured_by_block || self.variable_referenced(v)
    }

    /// `Variable#should_be_unused?`.
    pub fn should_be_unused(&self, v: VarId) -> bool {
        self.variables[v].name.starts_with(b"_")
    }

    /// `Variable#argument?`.
    pub fn argument(&self, v: VarId) -> bool {
        self.tree
            .ty(self.variables[v].declaration_node)
            .is_argument_declaration()
    }

    /// `Variable#method_argument?`.
    pub fn method_argument(&self, v: VarId) -> bool {
        self.argument(v)
            && self
                .tree
                .ty(self.scopes[self.variables[v].scope].node)
                .is_any_def()
    }

    /// `Variable#block_argument?` (`block_type?`: not `numblock`/`itblock`).
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn block_argument(&self, v: VarId) -> bool {
        self.argument(v) && self.tree.ty(self.scopes[self.variables[v].scope].node) == Type::Block
    }

    /// `Variable#keyword_argument?`.
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn keyword_argument(&self, v: VarId) -> bool {
        matches!(
            self.tree.ty(self.variables[v].declaration_node),
            Type::Kwarg | Type::Kwoptarg
        )
    }

    /// `Variable#explicit_block_local_variable?`.
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn explicit_block_local_variable(&self, v: VarId) -> bool {
        self.tree.ty(self.variables[v].declaration_node) == Type::Shadowarg
    }

    /// `Reference#explicit?`: not an implicit `zsuper`/`binding` reference.
    #[allow(dead_code)] // API for later VariableForce ports.
    pub fn reference_explicit(&self, r: &Reference) -> bool {
        !matches!(self.tree.ty(r.node), Type::Zsuper | Type::Send)
    }

    // ---- Scope --------------------------------------------------------

    /// `Scope#body_node`.
    pub fn scope_body_node(&self, s: ScopeId) -> Option<NodeId> {
        let scope = &self.scopes[s];
        let t = self.tree;
        if scope.naked_top_level {
            return Some(scope.node);
        }
        let i = match t.ty(scope.node) {
            Type::Module | Type::Sclass => 1,
            Type::Def | Type::Class | Type::Block | Type::Numblock | Type::Itblock => 2,
            Type::Defs => 3,
            _ => return None,
        };
        t.child_node(scope.node, i)
    }

    /// `Scope#include?`.
    pub fn scope_include(&self, s: ScopeId, target: NodeId) -> bool {
        !self.belong_to_outer_scope(s, target) && !self.belong_to_inner_scope(s, target)
    }

    /// `Scope#each_node`: the nodes of the scope, preorder.
    pub fn scope_each_node(&self, s: ScopeId) -> Vec<NodeId> {
        let scope = &self.scopes[s];
        let mut out = Vec::new();
        if scope.naked_top_level {
            out.push(scope.node);
        }
        self.scan_node(s, scope.node, &mut out);
        out
    }

    fn scan_node(&self, s: ScopeId, node: NodeId, out: &mut Vec<NodeId>) {
        for c in self.tree.child_nodes(node) {
            if !self.scope_include(s, c) {
                continue;
            }
            out.push(c);
            self.scan_node(s, c, out);
        }
    }

    fn belong_to_outer_scope(&self, s: ScopeId, target: NodeId) -> bool {
        let scope = &self.scopes[s];
        let t = self.tree;
        if !scope.naked_top_level && target == scope.node {
            return true;
        }
        if scope.ancestors.contains(&target) {
            return true;
        }
        let Some(p) = t.parent(target) else {
            return false;
        };
        if p != scope.node {
            return false;
        }
        match outer_scope_child_indices(t.ty(p)) {
            Some(r) => t.sibling_index(target).is_some_and(|i| r.contains(&i)),
            None => false,
        }
    }

    fn belong_to_inner_scope(&self, s: ScopeId, target: NodeId) -> bool {
        let scope = &self.scopes[s];
        let t = self.tree;
        let Some(p) = t.parent(target) else {
            return false;
        };
        if p == scope.node || !t.ty(p).is_scope() {
            return false;
        }
        match outer_scope_child_indices(t.ty(p)) {
            Some(r) => !t.sibling_index(target).is_some_and(|i| r.contains(&i)),
            None => true,
        }
    }

    // ---- Branch -------------------------------------------------------

    /// `Branch.of(target_node, scope:)`.
    pub fn branch_of(&self, target: NodeId, scope: ScopeId) -> Option<Branch> {
        let t = self.tree;
        let mut node = target;
        loop {
            let parent = t.parent(node)?;
            if !self.scope_include(scope, node) {
                return None;
            }
            if let Some(ty) = BranchType::of(t.ty(parent)) {
                let b = Branch {
                    child: node,
                    control: parent,
                    ty,
                    scope,
                };
                if !self.always_run(b) {
                    return Some(b);
                }
            }
            node = parent;
        }
    }

    fn child_is(&self, b: Branch, i: isize) -> bool {
        self.tree.child(b.control, i) == Some(Child::Node(b.child))
    }

    fn always_run(&self, b: Branch) -> bool {
        match b.ty {
            BranchType::If
            | BranchType::While
            | BranchType::Until
            | BranchType::WhilePost
            | BranchType::UntilPost
            | BranchType::Case
            | BranchType::CaseMatch
            | BranchType::And
            | BranchType::AndAsgn
            | BranchType::Or
            | BranchType::OrAsgn
            | BranchType::OpAsgn => self.child_is(b, 0),
            BranchType::For => self.child_is(b, 0) || self.child_is(b, 1),
            BranchType::Rescue => false,
            BranchType::Ensure => self.child_is(b, -1),
        }
    }

    /// `Branch#may_jump_to_other_branch?`.
    pub fn may_jump_to_other_branch(&self, b: Branch) -> bool {
        matches!(b.ty, BranchType::Rescue | BranchType::Ensure) && self.child_is(b, 0)
    }

    /// `Branch#may_run_incompletely?`.
    pub fn may_run_incompletely(&self, b: Branch) -> bool {
        self.may_jump_to_other_branch(b)
    }

    /// `Branch#parent`.
    pub fn branch_parent(&self, b: Branch) -> Option<Branch> {
        self.branch_of(b.control, b.scope)
    }

    /// `Branch#exclusive_with?`.
    pub fn exclusive_with(&self, b: Branch, other: Option<Branch>) -> bool {
        let Some(other) = other else {
            return false;
        };
        if self.may_jump_to_other_branch(b) {
            return false;
        }
        let mut o = Some(other);
        while let Some(ob) = o {
            if b.control == ob.control {
                return b.child != ob.child;
            }
            o = self.branch_parent(ob);
        }
        match self.branch_parent(b) {
            Some(p) => self.exclusive_with(p, Some(other)),
            None => false,
        }
    }

    /// `Branchable#run_exclusively_with?`.
    pub fn run_exclusively(&self, a: Option<Branch>, b: Option<Branch>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => self.exclusive_with(a, Some(b)),
            _ => false,
        }
    }

    // ---- the walk -----------------------------------------------------

    fn process_node<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) {
        if self.stopped {
            return;
        }
        let skip = match self.tree.ty(node) {
            Type::Lvasgn => self.process_variable_assignment(node, hooks),
            Type::MatchWithLvasgn => self.process_regexp_named_captures(node, hooks),
            Type::MatchVar => self.process_pattern_match_variable(node, hooks),
            Type::Masgn => self.process_variable_multiple_assignment(node, hooks),
            Type::Lvar => {
                let name = self.tree.nodes[node].name;
                self.reference_variable(name, node);
                false
            }
            Type::Rescue => self.process_rescue(node, hooks),
            Type::Zsuper => {
                for v in self.accessible_variables() {
                    if self.method_argument(v) {
                        self.variable_reference(v, node);
                    }
                }
                false
            }
            Type::Send => {
                self.process_send(node);
                false
            }
            ty if ty.is_argument_declaration() => {
                let name = self.tree.nodes[node].name;
                if !name.is_empty() {
                    self.declare_variable(name, node, hooks);
                }
                false
            }
            ty if ty.is_operator_assignment() => {
                self.process_variable_operator_assignment(node, hooks)
            }
            ty if ty.is_loop() => self.process_loop(node, hooks),
            ty if ty.is_scope() => self.process_scope(node, hooks),
            _ => false,
        };
        if !skip {
            self.process_children(node, hooks);
        }
    }

    fn process_children<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) {
        let kids: Vec<NodeId> = self.tree.child_nodes(node).collect();
        for c in kids {
            if self.scanned[c] {
                continue;
            }
            self.process_node(c, hooks);
        }
    }

    fn process_variable_assignment<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) -> bool {
        let name = self.tree.nodes[node].name;
        if !self.variable_exist(name) {
            self.declare_variable(name, node, hooks);
        }
        self.process_children(node, hooks);
        self.assign_to_variable(name, node);
        true
    }

    fn process_regexp_named_captures<H: Hooks<'pr>>(
        &mut self,
        node: NodeId,
        hooks: &mut H,
    ) -> bool {
        let t = self.tree;
        let names = t.captures.get(&node).cloned().unwrap_or_default();
        for &name in &names {
            if self.variable_exist(name) {
                continue;
            }
            self.declare_variable(name, node, hooks);
        }
        if let Some(rhs) = t.child_node(node, 1) {
            self.process_node(rhs, hooks);
        }
        if let Some(re) = t.child_node(node, 0) {
            self.process_node(re, hooks);
        }
        for &name in &names {
            self.assign_to_variable(name, node);
        }
        true
    }

    fn process_pattern_match_variable<H: Hooks<'pr>>(
        &mut self,
        node: NodeId,
        hooks: &mut H,
    ) -> bool {
        let name = self.tree.nodes[node].name;
        if !self.variable_exist(name) {
            self.declare_variable(name, node, hooks);
        }
        true
    }

    fn process_variable_operator_assignment<H: Hooks<'pr>>(
        &mut self,
        node: NodeId,
        hooks: &mut H,
    ) -> bool {
        let t = self.tree;
        let Some(asgn) = t.child_node(node, 0) else {
            return false;
        };
        if t.ty(asgn) != Type::Lvasgn {
            return false;
        }
        let name = t.nodes[asgn].name;
        if !self.variable_exist(name) {
            self.declare_variable(name, asgn, hooks);
        }
        self.reference_variable(name, node);
        let rhs = if t.ty(node) == Type::OpAsgn { 2 } else { 1 };
        if let Some(rhs) = t.child_node(node, rhs) {
            self.process_node(rhs, hooks);
        }
        self.assign_to_variable(name, asgn);
        true
    }

    fn process_variable_multiple_assignment<H: Hooks<'pr>>(
        &mut self,
        node: NodeId,
        hooks: &mut H,
    ) -> bool {
        let t = self.tree;
        if let Some(rhs) = t.child_node(node, 1) {
            self.process_node(rhs, hooks);
        }
        if let Some(lhs) = t.child_node(node, 0) {
            self.process_node(lhs, hooks);
        }
        true
    }

    fn process_loop<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) -> bool {
        let t = self.tree;
        match t.ty(node) {
            Type::WhilePost | Type::UntilPost => {
                if let Some(body) = t.child_node(node, 1) {
                    self.process_node(body, hooks);
                }
                if let Some(cond) = t.child_node(node, 0) {
                    self.process_node(cond, hooks);
                }
            }
            Type::For => {
                for i in [1, 0, 2] {
                    if let Some(c) = t.child_node(node, i) {
                        self.process_node(c, hooks);
                    }
                }
            }
            _ => self.process_children(node, hooks),
        }
        self.mark_assignments_as_referenced_in_loop(node);
        true
    }

    fn process_rescue<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) -> bool {
        let t = self.tree;
        let contain_retry = t
            .child_nodes(node)
            .filter(|&c| t.ty(c) == Type::Resbody)
            .any(|rb| t.descendants(rb).iter().any(|&d| t.ty(d) == Type::Retry));
        if contain_retry {
            self.process_loop(node, hooks)
        } else {
            false
        }
    }

    fn process_scope<H: Hooks<'pr>>(&mut self, node: NodeId, hooks: &mut H) -> bool {
        let t = self.tree;
        let ty = t.ty(node);
        if ty != Type::Def {
            let mut twisted = vec![t.child_node(node, 0)];
            if ty == Type::Class {
                twisted.push(t.child_node(node, 1));
            }
            for tw in twisted.into_iter().flatten() {
                self.process_node(tw, hooks);
                self.scanned[tw] = true;
            }
        }
        self.push_scope(node, hooks);
        self.process_children(node, hooks);
        self.pop_scope(hooks);
        true
    }

    fn process_send(&mut self, node: NodeId) {
        let t = self.tree;
        if t.nodes[node].name != b"binding" {
            return;
        }
        if let Some(args) = t.child_node(node, 2)
            && !parser_childless(t, args)
        {
            return;
        }
        for v in self.accessible_variables() {
            self.variable_reference(v, node);
        }
    }

    fn mark_assignments_as_referenced_in_loop(&mut self, node: NodeId) {
        let t = self.tree;
        let mut names: Vec<&'pr [u8]> = Vec::new();
        let mut asgn_nodes: Vec<NodeId> = Vec::new();
        for d in t.descendants(node) {
            match t.ty(d) {
                Type::Lvar => names.push(t.nodes[d].name),
                Type::Lvasgn => asgn_nodes.push(d),
                ty if ty.is_operator_assignment() => {
                    if let Some(l) = t.child_node(d, 0).filter(|&l| t.ty(l) == Type::Lvasgn) {
                        names.push(t.nodes[l].name);
                    }
                }
                _ => {}
            }
        }
        for name in names {
            let Some(var) = self.find_variable(name) else {
                continue;
            };
            // `Array#include?` compares nodes structurally.
            let loop_assignments: Vec<AsgnId> = self.variables[var]
                .assignments
                .iter()
                .copied()
                .filter(|&a| {
                    let an = self.assignments[a].node;
                    asgn_nodes.iter().any(|&n| t.parser_eq(n, an))
                })
                .collect();
            if loop_assignments.is_empty() {
                continue;
            }
            for &a in &loop_assignments {
                let an = self.assignments[a].node;
                if t.ancestors(an).any(|x| {
                    matches!(
                        t.ty(x),
                        Type::If | Type::Case | Type::CaseMatch | Type::Rescue
                    )
                }) {
                    self.assignment_reference(a, node);
                }
            }
            self.assignment_reference(*loop_assignments.last().unwrap(), node);
        }
    }
}

/// A numeric literal's value as a reduced fraction (sign, numerator,
/// denominator), negated if `neg`, so that `1 == 1.0 == 1r` and
/// `0.5 == 1/2r` as Ruby's `==` has them. `None` when it does not fit
/// (huge, infinite or NaN), and the caller falls back to `eql?`.
fn exact_value(node: &Node<'_>, neg: bool) -> Option<(bool, u128, u128)> {
    fn int(v: &ruby_prism::Integer<'_>) -> Option<(bool, u128)> {
        let (negative, digits) = v.to_u32_digits();
        let mut out: u128 = 0;
        for &d in digits.iter().rev() {
            out = out.checked_mul(1 << 32)?.checked_add(u128::from(d))?;
        }
        Some((negative, out))
    }
    fn gcd(mut a: u128, mut b: u128) -> u128 {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    }
    let (negative, num, den) = if let Some(n) = node.as_integer_node() {
        let (negative, v) = int(&n.value())?;
        (negative, v, 1)
    } else if let Some(n) = node.as_rational_node() {
        let (negative, num) = int(&n.numerator())?;
        let (_, den) = int(&n.denominator())?;
        (negative, num, den)
    } else {
        let f = node.as_float_node()?.value();
        if !f.is_finite() {
            return None;
        }
        if f == 0.0 {
            return Some((false, 0, 1));
        }
        let bits = f.to_bits();
        let exp = ((bits >> 52) & 0x7ff) as i32;
        let frac = u128::from(bits & ((1 << 52) - 1));
        let (mant, e) = if exp == 0 {
            (frac, -1074)
        } else {
            (frac | (1 << 52), exp - 1075)
        };
        if e >= 0 {
            (
                f < 0.0,
                mant.checked_shl(e as u32).filter(|v| v >> e == mant)?,
                1,
            )
        } else if -e < 127 {
            (f < 0.0, mant, 1u128 << -e)
        } else {
            let shift = mant.trailing_zeros().min((-e) as u32);
            let rest = (-e) as u32 - shift;
            if rest >= 127 {
                return None;
            }
            (f < 0.0, mant >> shift, 1u128 << rest)
        }
    };
    if den == 0 {
        return None;
    }
    let g = gcd(num, den).max(1);
    let (num, den) = (num / g, den / g);
    Some((num != 0 && (negative != neg), num, den))
}

/// `Scope::OUTER_SCOPE_CHILD_INDICES`.
fn outer_scope_child_indices(ty: Type) -> Option<std::ops::RangeInclusive<usize>> {
    match ty {
        Type::Defs | Type::Module | Type::Sclass | Type::Block => Some(0..=0),
        Type::Class => Some(0..=1),
        _ => None,
    }
}

/// Whether the Parser node has no children at all (`args.children.empty?`
/// in `process_send`): `nil`, `true`, `false`, `self`, `[]`, `{}`, `()`,
/// `zsuper`, `retry`, `redo`, anonymous `*`/`**`/`...` forwarding.
fn parser_childless(t: &Tree<'_>, n: NodeId) -> bool {
    let node = &t.nodes[n];
    if node.children.iter().any(|c| !matches!(c, Child::Value(_))) {
        return false;
    }
    if node.ty == Type::Zsuper || node.ty == Type::Splat || node.ty == Type::Retry {
        return true;
    }
    // `(yield)`, `(super)` (`super()`), `(kwbegin)` (`begin; end`), `[]`,
    // `{}`, `()`.
    if matches!(
        node.ty,
        Type::Array | Type::Hash | Type::Begin | Type::Kwbegin | Type::Yield | Type::Super
    ) {
        return node.children.is_empty();
    }
    let Some(p) = &node.prism else {
        return false;
    };
    match p {
        Node::NilNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::SelfNode { .. }
        | Node::RedoNode { .. }
        | Node::ForwardingArgumentsNode { .. } => true,
        Node::AssocSplatNode { .. } => p.as_assoc_splat_node().unwrap().value().is_none(),
        // Parser builds an empty string or symbol with a non-quote opening
        // as a childless `(dstr)` / `(dsym)`: `%()`, `%q()`, `%Q[]`, an empty
        // heredoc, `:""`, `:''`, `%s()`. `''` and `""` are `(str "")`.
        Node::StringNode { .. } => {
            let s = p.as_string_node().unwrap();
            let c = s.content_loc();
            c.as_slice().is_empty()
                && s.opening_loc()
                    .is_some_and(|o| !matches!(o.as_slice(), b"\"" | b"'"))
        }
        Node::InterpolatedStringNode { .. } => p
            .as_interpolated_string_node()
            .unwrap()
            .parts()
            .iter()
            .next()
            .is_none(),
        Node::SymbolNode { .. } => {
            let s = p.as_symbol_node().unwrap();
            s.unescaped().is_empty() && s.opening_loc().is_some_and(|o| o.as_slice() != b":")
        }
        // `(xstr)`: ``` `` ``` and `%x()`.
        Node::XStringNode { .. } => {
            let x = p.as_x_string_node().unwrap();
            let c = x.content_loc();
            c.as_slice().is_empty()
        }
        _ => false,
    }
}
