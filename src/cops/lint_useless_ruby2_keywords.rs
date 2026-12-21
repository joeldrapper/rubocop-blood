//! `Lint/UselessRuby2Keywords`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send` (not `csend`) of
//! `ruby2_keywords`. When its first argument is a `def`, it flags the
//! selector unless the def's arguments are allowed; when it is a `sym`, it
//! searches the send's ancestors, nearest first, for a direct child that is
//! `(def name ...)` or `(any_block (send _ :define_method (sym name)) ...)`,
//! stopping after a `class`/`module`/`sclass` ancestor, and flags the whole
//! send when the first match's arguments are not allowed. Arguments are
//! allowed when they hold a `restarg` and no `kwarg`/`kwoptarg`/`kwrestarg`
//! (an empty argument list never is). Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode, `def` = a DefNode without a receiver
//!   (`defs` has one), `sym` = a SymbolNode (its `unescaped` is the value).
//! * Parser's ancestors are rebuilt from the stack of Prism nodes the walk
//!   is in, and each ancestor's Parser children from the Prism children:
//!   - a StatementsNode of one statement is no node (the statement is a
//!     child of the enclosing node); one of several is a `begin`;
//!   - ElseNode, ArgumentsNode, EnsureNode and ProgramNode are no node
//!     (their contents are children of the enclosing node);
//!   - a call with a literal block is Parser's `block`, whose children are
//!     the `send`, the arguments and the body: walking up from the block
//!     body, the call adds no `send` ancestor; walking up from the receiver
//!     or arguments it adds the `send` and then the `block`. The same holds
//!     for `super`/`zsuper` with a block, and for the `ruby2_keywords` call's
//!     own literal block (its `send`'s parent);
//!   - a BeginNode is `rescue` (its statements, the resbodies, its else),
//!     wrapped in `ensure` (that, or the statements, and the ensure body),
//!     wrapped in `kwbegin` when it has a `begin` keyword; a RescueNode is a
//!     `resbody`, and later RescueNodes, which Prism chains under the first,
//!     are siblings in Parser;
//!   - UnlessNode's children are the condition, the else branch and then the
//!     body (Parser's `if` with the branches swapped).
//! * Arguments: a `def`'s are its ParametersNode (none = empty), a block's
//!   its BlockParametersNode's (numbered and `it` parameters = empty, as
//!   `BlockNode#arguments` is `[]` for them). `restarg` = a
//!   RestParameterNode (an ImplicitRestNode `|a,|` is not one), `kwarg` /
//!   `kwoptarg` = the keywords, `kwrestarg` = a KeywordRestParameterNode
//!   (`**nil` and `...` are not).
//! * The `sym` offense covers the Parser `send` (no literal block):
//!   `util::send_range`.

use super::util::{literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, ParametersNode, Visit};

pub const COP_NAME: &str = "Lint/UselessRuby2Keywords";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessRuby2Keywords),
    notes: "0 diffs: spec corpus, rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config, and with the cop enabled), and stress files for the ancestor search (rescue/ensure/else, unless, blocks, super, define_method, numbered/it params). No options; no autocorrect.",
};

pub struct UselessRuby2Keywords;

pub struct Cfg;

impl super::NativeCop for UselessRuby2Keywords {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let mut offenses = vec![];
        for (id, call) in nodes.calls() {
            if call.name().as_slice() != b"ruby2_keywords" {
                continue;
            }
            // The old walk's stack: the Prism ancestors it entered, which
            // are those `visit` reached plus those of the kinds `Tracker`
            // enters when visited by type.
            let mut stack: Vec<&Node<'_>> = nodes
                .ancestors(id)
                .filter(|&a| nodes.entered(a) || TYPED.contains(&nodes.kind(a)))
                .map(|a| nodes.node(a))
                .collect();
            stack.reverse();
            stack.push(nodes.node(id));
            on_push(&stack, &mut offenses);
        }
        // `add` spelled the name's bytes; quote them as upstream's
        // `format` does (exactly, for a binary source).
        for o in &mut offenses {
            let q = file
                .source
                .quote_bytes(&crate::rstring::unspell(&o.message));
            o.message_state = q.state(crate::rstring::State::FORMATTED_BINARY);
            o.message = q.text;
        }
        offenses
    }
}

/// The kinds `Tracker` enters when Prism's visitor reaches them by type
/// (its `typed!` list).
const TYPED: [super::nodes::Kind; 12] = {
    use super::nodes::Kind;
    [
        Kind::ArgumentsNode,
        Kind::BlockArgumentNode,
        Kind::BlockNode,
        Kind::CallNode,
        Kind::ConstantPathNode,
        Kind::ElseNode,
        Kind::EnsureNode,
        Kind::LocalVariableTargetNode,
        Kind::ParametersNode,
        Kind::RescueNode,
        Kind::SplatNode,
        Kind::StatementsNode,
    ]
};

/// Identifies a node: its variant and its range.
type Key<'pr> = (std::mem::Discriminant<Node<'pr>>, usize, usize);

fn key<'pr>(node: &Node<'pr>) -> Key<'pr> {
    let loc = node.location();
    (
        std::mem::discriminant(node),
        loc.start() as usize,
        loc.end() as usize,
    )
}

fn same<'pr>(a: &Node<'pr>, b: &Node<'pr>) -> bool {
    key(a) == key(b)
}

/// A walk that collects the Prism children of its root: the nodes it
/// enters at depth 2. Prism's visitor enters (`visit_branch_node_enter`)
/// only the nodes it reaches through `visit`; the ones it visits by type
/// are entered by the overrides below (the kinds in [`TYPED`]), unless
/// `visit` has just entered them (`pending`).
struct Tracker<'pr> {
    depth: usize,
    pending: Option<Key<'pr>>,
    out: Vec<Node<'pr>>,
}

impl<'pr> Tracker<'pr> {
    fn enter(&mut self, node: Node<'pr>) {
        self.pending = Some(key(&node));
        self.push(node);
    }

    /// Enters a node visited by type; false when `visit` already did.
    fn typed_enter(&mut self, node: Node<'pr>) -> bool {
        if self.pending.take() == Some(key(&node)) {
            return false;
        }
        self.push(node);
        true
    }

    fn push(&mut self, node: Node<'pr>) {
        self.depth += 1;
        if self.depth == 2 {
            self.out.push(node);
        }
    }

    fn pop(&mut self) {
        self.depth -= 1;
    }
}

macro_rules! typed {
    ($($name:ident: $ty:ident,)*) => {
        $(
            fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
                let pushed = self.typed_enter(node.as_node());
                ruby_prism::$name(self, node);
                if pushed {
                    self.pop();
                }
            }
        )*
    };
}

impl<'pr> Visit<'pr> for Tracker<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.pop();
    }

    typed! {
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
    }
}

/// The Prism children of `node`, in order.
fn prism_kids<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let mut t = Tracker {
        depth: 0,
        pending: None,
        out: vec![],
    };
    t.visit(node);
    t.out
}

/// Parser's children for one Prism child: the nodes it stands for.
fn lift<'pr>(node: Node<'pr>, out: &mut Vec<Node<'pr>>) {
    if let Some(s) = node.as_statements_node() {
        let body = s.body();
        if body.len() == 1 {
            out.extend(body.iter());
        } else if body.len() > 1 {
            out.push(node);
        }
    } else if let Some(e) = node.as_else_node() {
        if let Some(s) = e.statements() {
            lift(s.as_node(), out);
        }
    } else if let Some(a) = node.as_arguments_node() {
        out.extend(a.arguments().iter());
    } else {
        out.push(node);
    }
}

fn lifted<'pr>(node: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    let mut out = vec![];
    if let Some(n) = node {
        lift(n, &mut out);
    }
    out
}

fn on_push(stack: &[&Node<'_>], offenses: &mut Vec<Offense>) {
    let Some(call) = stack.last().and_then(|n| n.as_call_node()) else {
        return;
    };
    if call.name().as_slice() != b"ruby2_keywords" || call.is_safe_navigation() {
        return;
    }
    let Some(first) = call.arguments().and_then(|a| a.arguments().first()) else {
        return;
    };
    if let Some(def) = first.as_def_node().filter(|d| d.receiver().is_none()) {
        if allowed_def(def.parameters()) {
            return;
        }
        let sel = call.message_loc().unwrap();
        add(
            offenses,
            def.name().as_slice(),
            sel.start() as usize,
            sel.end() as usize,
        );
    } else if let Some(sym) = first.as_symbol_node() {
        let name = sym.unescaped().to_vec();
        if find_definition(stack, &name) == Some(false) {
            let (b, e) = send_range(&call);
            add(offenses, &name, b, e);
        }
    }
}

fn add(offenses: &mut Vec<Offense>, name: &[u8], begin: usize, end: usize) {
    if offenses.iter().any(|o| o.begin == begin && o.end == end) {
        return;
    }
    offenses.push(offense(
        COP_NAME,
        Severity::Warning,
        format!(
            "`ruby2_keywords` is unnecessary for method `{}`.",
            crate::rstring::spell(name)
        ),
        begin,
        end,
        None,
    ));
}

enum Step {
    /// The first definition found: whether its arguments are allowed.
    Found(bool),
    Stop,
    Next,
}

/// `find_method_definition` then `allowed_arguments?`: `None` when no
/// definition is found.
fn find_definition(stack: &[&Node<'_>], name: &[u8]) -> Option<bool> {
    let call = stack.last()?.as_call_node()?;
    // The `send`'s parent is its own literal block, if any.
    if let Some(b) = literal_block(&call)
        && let Some(found) = scan(lifted(b.body()), name)
    {
        return Some(found);
    }
    for i in (0..stack.len() - 1).rev() {
        match frames(stack[i], stack[i + 1], name) {
            Step::Found(allowed) => return Some(allowed),
            Step::Stop => return None,
            Step::Next => {}
        }
    }
    None
}

/// The first of `kids` that defines `name`.
fn scan(kids: Vec<Node<'_>>, name: &[u8]) -> Option<bool> {
    kids.iter().find_map(|k| definition(k, name))
}

/// The Parser ancestors the Prism node `anc` stands for, walked up from its
/// child `child`, nearest first.
fn frames(anc: &Node<'_>, child: &Node<'_>, name: &[u8]) -> Step {
    let found = |r: Option<bool>| match r {
        Some(a) => Step::Found(a),
        None => Step::Next,
    };
    if let Some(s) = anc.as_statements_node() {
        if s.body().len() > 1 {
            return found(scan(s.body().iter().collect(), name));
        }
        return Step::Next;
    }
    if anc.as_else_node().is_some()
        || anc.as_arguments_node().is_some()
        || anc.as_program_node().is_some()
        || anc.as_ensure_node().is_some()
    {
        return Step::Next;
    }
    if let Some(r) = anc.as_rescue_node() {
        if r.subsequent().is_some_and(|s| same(&s.as_node(), child)) {
            return Step::Next;
        }
        return found(scan(lifted(r.statements().map(|s| s.as_node())), name));
    }
    if let Some(b) = anc.as_block_node() {
        return found(scan(lifted(b.body()), name));
    }
    if let Some(c) = anc.as_call_node() {
        let block = c.block();
        if block
            .as_ref()
            .is_some_and(|b| b.as_block_node().is_some() && same(b, child))
        {
            return Step::Next;
        }
        let mut kids = vec![];
        if let Some(r) = c.receiver() {
            kids.push(r);
        }
        if let Some(a) = c.arguments() {
            kids.extend(a.arguments().iter());
        }
        if let Some(r) = scan(kids, name) {
            return Step::Found(r);
        }
        if let Some(b) = literal_block(&c) {
            return found(scan(lifted(b.body()), name));
        }
        return Step::Next;
    }
    if let Some(s) = anc.as_super_node() {
        let block = s.block();
        if block
            .as_ref()
            .is_some_and(|b| b.as_block_node().is_some() && same(b, child))
        {
            return Step::Next;
        }
        let kids = s
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(r) = scan(kids, name) {
            return Step::Found(r);
        }
        if let Some(b) = block.and_then(|b| b.as_block_node()) {
            return found(scan(lifted(b.body()), name));
        }
        return Step::Next;
    }
    if anc.as_forwarding_super_node().is_some() {
        return Step::Next;
    }
    if let Some(b) = anc.as_begin_node() {
        return begin_frames(&b, child, name);
    }
    if let Some(u) = anc.as_unless_node() {
        let mut kids = vec![u.predicate()];
        if let Some(e) = u.else_clause() {
            lift(e.as_node(), &mut kids);
        }
        kids.extend(lifted(u.statements().map(|s| s.as_node())));
        return found(scan(kids, name));
    }
    let mut kids = vec![];
    for k in prism_kids(anc) {
        lift(k, &mut kids);
    }
    if let Some(r) = scan(kids, name) {
        return Step::Found(r);
    }
    if anc.as_class_node().is_some()
        || anc.as_module_node().is_some()
        || anc.as_singleton_class_node().is_some()
    {
        return Step::Stop;
    }
    Step::Next
}

/// `rescue`, `ensure` and `kwbegin` for a BeginNode, walked up from
/// `child` (its statements, a resbody, its else or its ensure clause).
fn begin_frames(b: &ruby_prism::BeginNode<'_>, child: &Node<'_>, name: &[u8]) -> Step {
    let found = |r: Option<bool>| match r {
        Some(a) => Step::Found(a),
        None => Step::Next,
    };
    let body = || lifted(b.statements().map(|s| s.as_node()));
    let via_ensure = b.ensure_clause().is_some_and(|e| same(&e.as_node(), child));
    if b.rescue_clause().is_some() && !via_ensure {
        let mut kids = body();
        if let Some(e) = b.else_clause() {
            lift(e.as_node(), &mut kids);
        }
        if let Some(r) = scan(kids, name) {
            return Step::Found(r);
        }
    }
    if let Some(e) = b.ensure_clause() {
        let mut kids = if b.rescue_clause().is_some() {
            vec![]
        } else {
            body()
        };
        kids.extend(lifted(e.statements().map(|s| s.as_node())));
        if let Some(r) = scan(kids, name) {
            return Step::Found(r);
        }
    }
    if b.begin_keyword_loc().is_some() && b.rescue_clause().is_none() && b.ensure_clause().is_none()
    {
        let kids = b
            .statements()
            .map(|s| s.body().iter().collect())
            .unwrap_or_default();
        return found(scan(kids, name));
    }
    Step::Next
}

/// `method_definition(node, name)`, then `allowed_arguments?` of the match.
fn definition(node: &Node<'_>, name: &[u8]) -> Option<bool> {
    if let Some(d) = node.as_def_node() {
        if d.receiver().is_none() && d.name().as_slice() == name {
            return Some(allowed_def(d.parameters()));
        }
        return None;
    }
    let c = node.as_call_node()?;
    let block = literal_block(&c)?;
    if c.is_safe_navigation() || c.name().as_slice() != b"define_method" {
        return None;
    }
    let args = c.arguments()?.arguments();
    if args.len() != 1 {
        return None;
    }
    let sym = args.first()?;
    let sym = sym.as_symbol_node()?;
    if sym.unescaped() != name {
        return None;
    }
    // Numbered and `it` parameters, like none, are an empty list.
    let params = block
        .parameters()
        .and_then(|p| p.as_block_parameters_node())
        .and_then(|bp| bp.parameters());
    Some(allowed_def(params))
}

/// `allowed_arguments?`: a `restarg` and no keyword arguments (an empty
/// argument list is not allowed).
fn allowed_def(params: Option<ParametersNode<'_>>) -> bool {
    let Some(p) = params else {
        return false;
    };
    p.rest()
        .is_some_and(|r| r.as_rest_parameter_node().is_some())
        && p.keywords().is_empty()
        && !p
            .keyword_rest()
            .is_some_and(|k| k.as_keyword_rest_parameter_node().is_some())
}
