//! `Style/SingleLineMethods`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports every single-line, non-endless `def`
//! (an empty one only with `AllowIfMethodIsEmpty: false`). Its correction
//! either breaks the method over lines (`LineBreakCorrector`) or, when
//! `Style/EndlessMethod` allows it and the target Ruby is 3.0+, rewrites it
//! as an endless method (`EndlessMethodBodyHelp` decides whether the body
//! can become one) and ignores the method's nested defs from then on.
//!
//! Parser-vs-Prism mapping:
//!
//! * The def's body: a `StatementsNode` with one statement is that
//!   statement; with more it is Parser's `begin`; an implicit `BeginNode`
//!   (with `rescue`/`ensure`) is a `rescue`/`ensure` node whose range
//!   `eh_range` rebuilds as Parser's `eh_keyword_map` does.
//! * The checks on the def's parents (`captures_following_code?`,
//!   `command_position?`, `argument_receiving_call`) walk Parser's parents,
//!   rebuilt by `frames` from the Prism ancestors: `StatementsNode` with one
//!   statement, `ArgumentsNode`, `ElseNode`, `EnsureNode` and a chained
//!   `RescueNode` are transparent, a `BeginNode` expands into `rescue`,
//!   `ensure` and `kwbegin`, a call with a literal block into `send` and
//!   `block`.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, CallNode, DefNode, Node, RescueNode, Visit};

pub const COP_NAME: &str = "Style/SingleLineMethods";

const MSG: &str = "Avoid single-line method definitions.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&SingleLineMethods),
    notes: "zero diffs: spec corpus (32 groups), 5 repos src + default, AllowIfMethodIsEmpty \
            false and endless/IndentationWidth variants, -a/-A on rails/mastodon/discourse; \
            not yet run: specs -A difftest, cargo test, clippy",
};

pub struct SingleLineMethods;

struct Configured {
    allow_empty: bool,
    width: usize,
    /// `target_ruby_version >= 3.0 && !disallow_endless_method_style?`.
    endless: bool,
    /// `target_ruby_version < 4.0`.
    below_ruby4: bool,
}

impl super::NativeCop for SingleLineMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allow_empty = cop_config
            .get("AllowIfMethodIsEmpty")
            .is_some_and(|v| v.truthy());
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(crate::config::Value::Int(i)) if *i >= 0 => *i as usize,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        let ruby = config.target_ruby_version();
        let endless_enabled = config.cop_enabled_in_config("Style/EndlessMethod");
        let disallow = !endless_enabled
            || config
                .for_cop_owned("Style/EndlessMethod")
                .get("EnforcedStyle")
                .is_some_and(|v| v.to_s() == "disallow");
        Ok(Box::new(Configured {
            allow_empty,
            width,
            endless: ruby >= 3.0 && !disallow,
            below_ruby4: ruby < 4.0,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            stack: Vec::new(),
            ignored: Vec::new(),
            offenses: Vec::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && range(a) == range(b)
}

fn is(c: &Node<'_>, o: Option<Node<'_>>) -> bool {
    o.is_some_and(|o| same(c, &o))
}

/// The def's body as Parser sees it.
enum Body<'pr> {
    None,
    /// One node (possibly a parenthesized `begin`).
    Single(Node<'pr>),
    /// Parser's `begin` of several statements.
    Multi(Vec<Node<'pr>>),
    /// Parser's `rescue`/`ensure` node.
    Eh(BeginNode<'pr>),
}

fn parser_body<'pr>(body: Option<Node<'pr>>) -> Body<'pr> {
    let Some(b) = body else {
        return Body::None;
    };
    if let Some(s) = b.as_statements_node() {
        let mut v: Vec<Node<'pr>> = s.body().iter().collect();
        return match v.len() {
            0 => Body::None,
            1 => Body::Single(v.pop().unwrap()),
            _ => Body::Multi(v),
        };
    }
    if let Some(be) = b.as_begin_node()
        && be.begin_keyword_loc().is_none()
    {
        return Body::Eh(be);
    }
    Body::Single(b)
}

/// The range of a `StatementsNode`'s statements, if any.
fn stmts_range(s: Option<ruby_prism::StatementsNode<'_>>) -> Option<(usize, usize)> {
    let s = s?;
    let body = s.body();
    let first = body.iter().next()?;
    let last = body.iter().last()?;
    Some((range(&first).0, range(&last).1))
}

/// End of a Parser `resbody` (`rescue_body_map`).
fn resbody_end(r: &RescueNode<'_>) -> usize {
    if let Some((_, e)) = stmts_range(r.statements()) {
        return e;
    }
    if let Some(t) = r.then_keyword_loc() {
        return t.end() as usize;
    }
    if let Some(v) = r.reference() {
        return range(&v).1;
    }
    if let Some(x) = r.exceptions().iter().last() {
        return range(&x).1;
    }
    r.keyword_loc().end() as usize
}

/// Parser's `rescue` range for the begin's rescue clauses.
fn rescue_range(b: &BeginNode<'_>) -> Option<(usize, usize)> {
    let r = b.rescue_clause()?;
    let compound = stmts_range(b.statements());
    let begin = compound.map_or(r.keyword_loc().start() as usize, |c| c.0);
    let end = if let Some(el) = b.else_clause() {
        stmts_range(el.statements()).map_or(el.else_keyword_loc().end() as usize, |c| c.1)
    } else {
        let mut last = r;
        while let Some(n) = last.subsequent() {
            last = n;
        }
        resbody_end(&last)
    };
    Some((begin, end))
}

/// Parser's `ensure` range.
fn ensure_range(b: &BeginNode<'_>) -> Option<(usize, usize)> {
    let en = b.ensure_clause()?;
    let result = rescue_range(b).or_else(|| stmts_range(b.statements()));
    let begin = result.map_or(en.ensure_keyword_loc().start() as usize, |r| r.0);
    let end = stmts_range(en.statements()).map_or(en.ensure_keyword_loc().end() as usize, |r| r.1);
    Some((begin, end))
}

/// Parser's range of the begin's `rescue`/`ensure` node.
fn eh_range(b: &BeginNode<'_>) -> (usize, usize) {
    ensure_range(b)
        .or_else(|| rescue_range(b))
        .or_else(|| stmts_range(b.statements()))
        .unwrap_or_else(|| range(&b.as_node()))
}

#[derive(Clone, Copy)]
enum Kind {
    /// `begin`, `kwbegin`, `ensure`.
    Begin,
    Rescue {
        resbody_line: usize,
    },
    Masgn,
    Assign,
    Call {
        setter_last: bool,
    },
    Logical {
        symbolic: bool,
    },
    If {
        ternary: bool,
        cond: bool,
    },
    Range,
    /// A `STATEMENT_BODY_PARENT_TYPES` node: whether the child is its body.
    Stmt {
        in_body: bool,
    },
    Case {
        else_branch: bool,
    },
    Other,
}

struct Frame {
    kind: Kind,
    begin: usize,
    end: usize,
    /// The child is `parent.children.first`.
    first: bool,
}

fn comparison(name: &[u8]) -> bool {
    matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<")
}

fn assignment_method(name: &[u8]) -> bool {
    !comparison(name) && name.ends_with(b"=")
}

/// The value of a Parser assignment (`lvasgn` ... `masgn`, `op_asgn`,
/// `or_asgn`, `and_asgn`): `children.last`.
fn write_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! try_value {
        ($($m:ident),*) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    try_value!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
        as_multi_write_node
    );
    None
}

/// `EndlessMethodBodyHelp#assigned_value`.
fn assigned_value<'pr>(mut n: Node<'pr>) -> Node<'pr> {
    loop {
        if let Some(v) = write_value(&n) {
            n = v;
        } else if let Some(r) = n.as_rescue_modifier_node() {
            n = r.expression();
        } else {
            return n;
        }
    }
}

fn closing_is_paren(l: Option<ruby_prism::Location<'_>>) -> bool {
    l.is_some_and(|l| l.as_slice() == b")")
}

fn operator_method(name: &[u8]) -> bool {
    matches!(
        name,
        b"|" | b"^"
            | b"&"
            | b"<=>"
            | b"=="
            | b"==="
            | b"=~"
            | b">"
            | b">="
            | b"<"
            | b"<="
            | b"<<"
            | b">>"
            | b"+"
            | b"-"
            | b"*"
            | b"/"
            | b"%"
            | b"**"
            | b"~"
            | b"+@"
            | b"-@"
            | b"!@"
            | b"~@"
            | b"[]"
            | b"[]="
            | b"!"
            | b"!="
            | b"!~"
            | b"`"
    )
}

/// `command_call?` of a Parser send (the call without its literal block).
fn command_send(c: &CallNode<'_>) -> bool {
    super::util::has_parser_args(c)
        && !closing_is_paren(c.closing_loc())
        && !operator_method(c.name().as_slice())
        && !c.is_attribute_write()
}

/// `EndlessMethodBodyHelp#command_call?`.
fn command_call(n: &Node<'_>) -> bool {
    if let Some(c) = n.as_call_node() {
        return command_send(&c);
    }
    if let Some(r) = n.as_return_node() {
        return r.arguments().is_some();
    }
    if let Some(s) = n.as_super_node() {
        let args = s.arguments().is_some()
            || s.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        return args && !closing_is_paren(s.rparen_loc());
    }
    if let Some(y) = n.as_yield_node() {
        return y.arguments().is_some() && !closing_is_paren(y.rparen_loc());
    }
    false
}

/// Parser `send` (not `csend`, not wrapped in a `block`).
fn as_send<'pr>(n: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = n.as_call_node()?;
    if c.is_safe_navigation() || super::util::literal_block(&c).is_some() {
        return None;
    }
    Some(c)
}

fn parser_args<'pr>(c: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = c
        .arguments()
        .map_or(vec![], |a| a.arguments().iter().collect());
    if let Some(b) = c.block()
        && b.as_block_argument_node().is_some()
    {
        v.push(b);
    }
    v
}

/// `SingleLineMethods#require_parentheses?`.
fn require_parentheses(n: &Node<'_>) -> bool {
    let Some(c) = as_send(n) else {
        return false;
    };
    let name = c.name().as_slice();
    if matches!(name, b"+" | b"-" | b"*" | b"/" | b"%" | b"**") {
        return false;
    }
    super::util::has_parser_args(&c) && !comparison(name)
}

/// What `each_descendant`/`each_node` over the body find.
struct Scan {
    body_end: usize,
    omitted_hash_value: bool,
    anonymous_argument: bool,
    /// `(keywords?, command_call?(send_node), lambda_literal?)` per block.
    blocks: Vec<(bool, bool, bool)>,
}

impl<'pr> Visit<'pr> for Scan {
    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        let l = node.location();
        if l.as_slice().ends_with(b":") && l.end() as usize == self.body_end {
            self.omitted_hash_value = true;
        }
        ruby_prism::visit_assoc_node(self, node);
    }

    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        if node.expression().is_none() && node.location().end() as usize == self.body_end {
            self.anonymous_argument = true;
        }
        ruby_prism::visit_splat_node(self, node);
    }

    fn visit_assoc_splat_node(&mut self, node: &ruby_prism::AssocSplatNode<'pr>) {
        if node.value().is_none() && node.location().end() as usize == self.body_end {
            self.anonymous_argument = true;
        }
        ruby_prism::visit_assoc_splat_node(self, node);
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        if node.expression().is_none() && node.location().end() as usize == self.body_end {
            self.anonymous_argument = true;
        }
        ruby_prism::visit_block_argument_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(b) = super::util::literal_block(node) {
            let kw = b.closing_loc().as_slice() == b"end";
            self.blocks.push((kw, command_send(node), false));
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            let kw = b.closing_loc().as_slice() == b"end";
            let cmd = node.arguments().is_some() && !closing_is_paren(node.rparen_loc());
            self.blocks.push((kw, cmd, false));
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            let kw = b.closing_loc().as_slice() == b"end";
            self.blocks.push((kw, false, false));
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let kw = node.closing_loc().as_slice() == b"end";
        self.blocks.push((kw, false, true));
        ruby_prism::visit_lambda_node(self, node);
    }
}

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    /// Prism ancestors of the node being visited, itself included.
    stack: Vec<Node<'pr>>,
    /// Ranges of the defs corrected to endless methods (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

macro_rules! typed_visit {
    ($($name:ident, $default:ident, $ty:ident;)*) => {
        $(
            fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
                let pushed = self.enter(node.as_node());
                ruby_prism::$default(self, node);
                if pushed {
                    self.stack.pop();
                }
            }
        )*
    };
}

impl<'pr> Visit<'pr> for Checker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }

    typed_visit! {
        visit_arguments_node, visit_arguments_node, ArgumentsNode;
        visit_block_argument_node, visit_block_argument_node, BlockArgumentNode;
        visit_block_node, visit_block_node, BlockNode;
        visit_call_node, visit_call_node, CallNode;
        visit_constant_path_node, visit_constant_path_node, ConstantPathNode;
        visit_else_node, visit_else_node, ElseNode;
        visit_ensure_node, visit_ensure_node, EnsureNode;
        visit_parameters_node, visit_parameters_node, ParametersNode;
        visit_rescue_node, visit_rescue_node, RescueNode;
        visit_splat_node, visit_splat_node, SplatNode;
        visit_statements_node, visit_statements_node, StatementsNode;
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    /// Pushes a node visited through a typed call (no `visit_branch_node_enter`).
    fn enter(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|t| same(t, &node)) {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn on_def(&mut self, def: &DefNode<'pr>) {
        let src = self.file.source;
        let loc = def.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let idx = src.line_index();
        if idx.line_of(begin) != idx.line_of(end) {
            return;
        }
        if def.equal_loc().is_some() {
            return;
        }
        let body = parser_body(def.body());
        if self.cfg.allow_empty && matches!(body, Body::None) {
            return;
        }
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            ..Default::default()
        };
        if self.file.enabled_lines(COP_NAME, begin, end) {
            let mut corrector = Corrector::new(src.raw.len());
            self.autocorrect(&mut corrector, def, &body);
            if !corrector.is_empty() {
                offense.correctable = true;
                offense.corrector = Some(corrector);
            }
        }
        self.offenses.push(offense);
    }

    fn autocorrect(&mut self, corrector: &mut Corrector, def: &DefNode<'pr>, body: &Body<'pr>) {
        let (begin, end) = range(&def.as_node());
        if self
            .ignored
            .iter()
            .any(|&(ib, ie)| ib <= begin && ie >= end)
        {
            return;
        }
        if let Body::Single(b) = body
            && self.correct_to_endless(def, b)
        {
            self.correct_to_endless_def(corrector, def, b);
            self.ignored.push((begin, end));
        } else {
            self.correct_to_multiline(corrector, def, body);
        }
    }

    fn correct_to_endless(&self, def: &DefNode<'pr>, body: &Node<'pr>) -> bool {
        if !self.cfg.endless {
            return false;
        }
        if assignment_method(def.name().as_slice()) {
            return false;
        }
        let frames = self.frames();
        if captures_following_code(range(&def.as_node()), &frames, self.file.source) {
            return false;
        }
        if body.as_if_node().is_some()
            || body.as_unless_node().is_some()
            || body.as_while_node().is_some()
            || body.as_until_node().is_some()
            || body.as_return_node().is_some()
            || body.as_break_node().is_some()
            || body.as_next_node().is_some()
        {
            return false;
        }
        self.endless_method_body(body, &frames)
    }

    /// `EndlessMethodBodyHelp#endless_method_body?`.
    fn endless_method_body(&self, body: &Node<'pr>, frames: &[Frame]) -> bool {
        if body.as_parentheses_node().is_some()
            || body.as_begin_node().is_some()
            || body.as_rescue_modifier_node().is_some()
            || body.as_multi_write_node().is_some()
        {
            return false;
        }
        // `low_precedence_body?`
        if body.as_match_required_node().is_some() || body.as_match_predicate_node().is_some() {
            return false;
        }
        if body.as_while_node().is_some_and(|w| w.is_begin_modifier())
            || body.as_until_node().is_some_and(|w| w.is_begin_modifier())
        {
            return false;
        }
        if body
            .as_and_node()
            .is_some_and(|a| a.operator_loc().as_slice() == b"and")
            || body
                .as_or_node()
                .is_some_and(|a| a.operator_loc().as_slice() == b"or")
        {
            return false;
        }
        let mut scan = Scan {
            body_end: range(body).1,
            omitted_hash_value: false,
            anonymous_argument: false,
            blocks: vec![],
        };
        scan.visit(body);
        if scan.omitted_hash_value || scan.anonymous_argument {
            return false;
        }
        if write_value(body).is_some() {
            let v = assigned_value(write_value(body).unwrap());
            if v.as_array_node().is_some_and(|a| a.opening_loc().is_none()) {
                return false;
            }
        }
        !self.command_disallowed(body, frames, &scan)
    }

    fn command_disallowed(&self, body: &Node<'pr>, frames: &[Frame], scan: &Scan) -> bool {
        if let Some(v) = write_value(body)
            && command_call(&assigned_value(v))
        {
            return true;
        }
        // `body_disallowed_outside_statement?`
        if let Some(d) = body.as_def_node()
            && d.equal_loc().is_some()
            && let Body::Single(b) = parser_body(d.body())
            && command_call(&b)
        {
            return true;
        }
        let call = self.argument_receiving_call();
        if !require_parentheses(body) && command_call(body) && !command_position(frames) {
            match call {
                None => return true,
                Some((_, nargs)) => {
                    if self.cfg.below_ruby4 || nargs != 1 {
                        return true;
                    }
                }
            }
        }
        if let Some((paren, _)) = call
            && !paren
            && scan.blocks.iter().any(|&(kw, _, lambda)| kw && !lambda)
        {
            return true;
        }
        // `negated_command_call?`
        if let Some(c) = as_send(body)
            && c.name().as_slice() == b"!"
            && c.message_loc().is_some_and(|m| m.as_slice() == b"!")
            && c.receiver().is_some_and(|r| command_call(&r))
        {
            return true;
        }
        scan.blocks.iter().any(|&(kw, cmd, _)| kw && cmd)
    }

    /// `argument_receiving_call(def)`: `(parenthesized?, arguments.size)`.
    fn argument_receiving_call(&self) -> Option<(bool, usize)> {
        let n = self.stack.len();
        if n < 3 {
            return None;
        }
        self.stack[n - 2].as_arguments_node()?;
        let call = self.stack[n - 3].as_call_node()?;
        if !is(&self.stack[n - 2], call.arguments().map(|a| a.as_node())) {
            return None;
        }
        Some((
            closing_is_paren(call.closing_loc()),
            parser_args(&call).len(),
        ))
    }

    /// Parser's parents of the def (the top of the stack), innermost first.
    fn frames(&self) -> Vec<Frame> {
        let st = &self.stack;
        let src = self.file.source;
        let line = |b: usize| src.line_index().line_of(b);
        let mut out: Vec<Frame> = Vec::new();
        let mut push = |kind: Kind, (begin, end): (usize, usize), first: bool| {
            out.push(Frame {
                kind,
                begin,
                end,
                first,
            })
        };
        for i in (0..st.len().saturating_sub(1)).rev() {
            let a = &st[i];
            let c = &st[i + 1];
            let parent = if i > 0 { Some(&st[i - 1]) } else { None };
            let r = range(a);
            if a.as_program_node().is_some() {
                break;
            }
            if let Some(s) = a.as_statements_node() {
                let skip_parent = parent.is_some_and(|p| {
                    p.as_parentheses_node().is_some()
                        || p.as_embedded_statements_node().is_some()
                        || p.as_begin_node().is_some_and(|b| {
                            b.begin_keyword_loc().is_some()
                                && b.rescue_clause().is_none()
                                && b.ensure_clause().is_none()
                        })
                });
                let body = s.body();
                if !skip_parent && body.len() >= 2 {
                    let first = body.iter().next().is_some_and(|f| same(&f, c));
                    push(Kind::Begin, stmts_range(Some(s)).unwrap_or(r), first);
                }
                continue;
            }
            if a.as_parentheses_node().is_some() || a.as_embedded_statements_node().is_some() {
                push(Kind::Begin, r, false);
                continue;
            }
            if let Some(b) = a.as_begin_node() {
                let in_stmts = is(c, b.statements().map(|s| s.as_node()));
                let in_ensure = is(c, b.ensure_clause().map(|e| e.as_node()));
                if !in_ensure && let Some(rr) = rescue_range(&b) {
                    let resbody_line =
                        line(b.rescue_clause().unwrap().keyword_loc().start() as usize);
                    push(Kind::Rescue { resbody_line }, rr, in_stmts);
                }
                if let Some(er) = ensure_range(&b) {
                    push(Kind::Begin, er, !in_ensure);
                }
                if b.begin_keyword_loc().is_some() {
                    push(Kind::Begin, r, false);
                }
                continue;
            }
            if let Some(rs) = a.as_rescue_node() {
                if is(c, rs.subsequent().map(|s| s.as_node())) {
                    continue;
                }
                let in_body = is(c, rs.statements().map(|s| s.as_node()));
                push(
                    Kind::Stmt { in_body },
                    (rs.keyword_loc().start() as usize, resbody_end(&rs)),
                    false,
                );
                continue;
            }
            if a.as_else_node().is_some()
                || a.as_ensure_node().is_some()
                || a.as_arguments_node().is_some()
            {
                continue;
            }
            if let Some(n) = a.as_if_node() {
                let cond = same(c, &n.predicate());
                let ternary = n.if_keyword_loc().is_none();
                push(Kind::If { ternary, cond }, r, cond);
                continue;
            }
            if let Some(n) = a.as_unless_node() {
                let cond = same(c, &n.predicate());
                push(
                    Kind::If {
                        ternary: false,
                        cond,
                    },
                    r,
                    cond,
                );
                continue;
            }
            if let Some(n) = a.as_and_node() {
                let symbolic = n.operator_loc().as_slice() == b"&&";
                push(Kind::Logical { symbolic }, r, same(c, &n.left()));
                continue;
            }
            if let Some(n) = a.as_or_node() {
                let symbolic = n.operator_loc().as_slice() == b"||";
                push(Kind::Logical { symbolic }, r, same(c, &n.left()));
                continue;
            }
            if let Some(n) = a.as_range_node() {
                push(Kind::Range, r, is(c, n.left()));
                continue;
            }
            if let Some(call) = a.as_call_node() {
                if c.as_block_node().is_some() {
                    continue;
                }
                let name = call.name().as_slice();
                let args = parser_args(&call);
                let setter_last = assignment_method(name)
                    && c.as_arguments_node().is_some()
                    && args
                        .last()
                        .is_some_and(|l| range(l) == range(&st[(i + 2).min(st.len() - 1)]));
                push(
                    Kind::Call { setter_last },
                    super::util::send_range(&call),
                    is(c, call.receiver()),
                );
                if super::util::literal_block(&call).is_some() {
                    push(Kind::Other, r, false);
                }
                continue;
            }
            if let Some(blk) = a.as_block_node() {
                let in_body = is(c, blk.body());
                push(Kind::Stmt { in_body }, parent.map_or(r, range), false);
                continue;
            }
            if let Some(l) = a.as_lambda_node() {
                push(
                    Kind::Stmt {
                        in_body: is(c, l.body()),
                    },
                    r,
                    false,
                );
                continue;
            }
            if a.as_super_node().is_some() || a.as_forwarding_super_node().is_some() {
                if c.as_block_node().is_some() {
                    continue;
                }
                push(Kind::Other, r, false);
                continue;
            }
            if let Some(m) = a.as_multi_write_node() {
                let kind = if same(c, &m.value()) {
                    Kind::Masgn
                } else {
                    Kind::Other
                };
                push(kind, r, false);
                continue;
            }
            if let Some(v) = write_value(a) {
                let recv = a
                    .as_call_operator_write_node()
                    .and_then(|n| n.receiver())
                    .or_else(|| a.as_call_or_write_node().and_then(|n| n.receiver()))
                    .or_else(|| a.as_call_and_write_node().and_then(|n| n.receiver()))
                    .or_else(|| a.as_index_operator_write_node().and_then(|n| n.receiver()))
                    .or_else(|| a.as_index_or_write_node().and_then(|n| n.receiver()))
                    .or_else(|| a.as_index_and_write_node().and_then(|n| n.receiver()));
                if !same(c, &v) && recv.is_some() {
                    // The def is in the assignment's `send`.
                    let first = is(c, recv);
                    push(Kind::Call { setter_last: false }, r, first);
                }
                push(Kind::Assign, r, false);
                continue;
            }
            if let Some(w) = a.as_while_node() {
                let kind = if w.is_begin_modifier() {
                    Kind::Other
                } else {
                    Kind::Stmt {
                        in_body: is(c, w.statements().map(|s| s.as_node())),
                    }
                };
                push(kind, r, false);
                continue;
            }
            if let Some(w) = a.as_until_node() {
                let kind = if w.is_begin_modifier() {
                    Kind::Other
                } else {
                    Kind::Stmt {
                        in_body: is(c, w.statements().map(|s| s.as_node())),
                    }
                };
                push(kind, r, false);
                continue;
            }
            let in_body = if let Some(n) = a.as_for_node() {
                Some(is(c, n.statements().map(|s| s.as_node())))
            } else if let Some(n) = a.as_class_node() {
                Some(is(c, n.body()))
            } else if let Some(n) = a.as_module_node() {
                Some(is(c, n.body()))
            } else if let Some(n) = a.as_singleton_class_node() {
                Some(is(c, n.body()))
            } else if let Some(n) = a.as_when_node() {
                Some(is(c, n.statements().map(|s| s.as_node())))
            } else {
                a.as_in_node()
                    .map(|n| is(c, n.statements().map(|s| s.as_node())))
            };
            if let Some(in_body) = in_body {
                push(Kind::Stmt { in_body }, r, false);
                continue;
            }
            if let Some(n) = a.as_case_node() {
                let else_branch = is(c, n.else_clause().map(|e| e.as_node()));
                push(Kind::Case { else_branch }, r, false);
                continue;
            }
            if let Some(n) = a.as_case_match_node() {
                let else_branch = is(c, n.else_clause().map(|e| e.as_node()));
                push(Kind::Case { else_branch }, r, false);
                continue;
            }
            if let Some(n) = a.as_rescue_modifier_node() {
                let resbody_line = line(n.keyword_loc().start() as usize);
                if same(c, &n.expression()) {
                    push(Kind::Rescue { resbody_line }, r, true);
                } else {
                    push(
                        Kind::Stmt { in_body: true },
                        (n.keyword_loc().start() as usize, r.1),
                        false,
                    );
                    push(Kind::Rescue { resbody_line }, r, false);
                }
                continue;
            }
            push(Kind::Other, r, false);
        }
        out
    }

    fn correct_to_endless_def(
        &self,
        corrector: &mut Corrector,
        def: &DefNode<'pr>,
        body: &Node<'pr>,
    ) {
        let src = self.file.source;
        let receiver = if def.receiver().is_some() {
            src.text(
                def.def_keyword_loc().end() as usize,
                def.name_loc().start() as usize,
            )
            .trim_start()
            .to_string()
        } else {
            String::new()
        };
        let body_source = self.method_body_source(body);
        let arguments = match def.parameters() {
            None => "()".to_string(),
            Some(p) => {
                if let (Some(l), Some(rp)) = (def.lparen_loc(), def.rparen_loc()) {
                    src.text(l.start() as usize, rp.end() as usize).into_owned()
                } else {
                    let (b, e) = range(&p.as_node());
                    format!("({})", src.text(b, e))
                }
            }
        };
        let name = String::from_utf8_lossy(def.name().as_slice());
        let replacement = format!("def {receiver}{name}{arguments} = {body_source}");
        let (b, e) = range(&def.as_node());
        let _ = corrector.replace(b, e, replacement);
    }

    fn method_body_source(&self, body: &Node<'pr>) -> String {
        let src = self.file.source;
        let text = |n: &Node<'_>| {
            let (b, e) = range(n);
            src.text(b, e).into_owned()
        };
        if require_parentheses(body) {
            let c = as_send(body).unwrap();
            let args: Vec<String> = parser_args(&c).iter().map(&text).collect();
            let name = String::from_utf8_lossy(c.name().as_slice());
            let body_source = format!("{name}({})", args.join(", "));
            match c.receiver() {
                Some(r) => format!("{}.{body_source}", text(&r)),
                None => body_source,
            }
        } else {
            text(body)
        }
    }

    fn correct_to_multiline(
        &self,
        corrector: &mut Corrector,
        def: &DefNode<'pr>,
        body: &Body<'pr>,
    ) {
        let src = self.file.source;
        let kw_col = super::util::column(src, def.def_keyword_loc().start() as usize);
        let width = self.cfg.width;
        let mut break_before = |(b, e): (usize, usize), steps: usize| {
            let text = format!("\n{}", " ".repeat(kw_col + steps * width));
            let _ = corrector.insert_before(b, e, text);
        };
        match body {
            Body::None => {}
            Body::Single(n) => break_before(range(n), 1),
            Body::Multi(v) => {
                for n in v {
                    break_before(range(n), 1);
                }
            }
            Body::Eh(b) => break_before(eh_range(b), 1),
        }
        if let Some(e) = def.end_keyword_loc() {
            break_before((e.start() as usize, e.end() as usize), 0);
        }
        // `move_comment`
        let (begin, end) = range(&def.as_node());
        let idx = src.line_index();
        let line = idx.line_of(begin);
        let comment = self
            .file
            .parse
            .comments()
            .filter(|c| idx.line_of(c.location().start() as usize) == line)
            .last();
        if let Some(c) = comment {
            let l = c.location();
            let cb = l.start() as usize;
            let mut ce = l.end() as usize;
            if ce > cb && src.raw[ce - 1] == b'\r' {
                ce -= 1;
            }
            let text = format!("{}\n{}", src.text(cb, ce), " ".repeat(kw_col));
            let _ = corrector.insert_before(begin, end, text);
            let _ = corrector.remove(cb, ce);
        }
    }
}

/// `captures_following_code?(def)`.
fn captures_following_code(
    def: (usize, usize),
    frames: &[Frame],
    src: &crate::source::SourceFile,
) -> bool {
    let mut cur = def;
    for f in frames {
        if f.end == cur.1 {
            cur = (f.begin, f.end);
            continue;
        }
        if !f.first {
            return false;
        }
        return match f.kind {
            Kind::Logical { symbolic } => symbolic,
            Kind::If { ternary, .. } => ternary,
            Kind::Rescue { resbody_line } => src.line_index().line_of(cur.0) == resbody_line,
            Kind::Call { .. } | Kind::Range => true,
            _ => false,
        };
    }
    false
}

/// `command_position?(def)`, from the def's Parser parent.
fn command_position(frames: &[Frame]) -> bool {
    let Some(f) = frames.first() else {
        return true;
    };
    match f.kind {
        Kind::Begin | Kind::Rescue { .. } | Kind::Assign => true,
        Kind::Masgn => false,
        Kind::Call { setter_last } => setter_last,
        Kind::Stmt { in_body } => in_body,
        Kind::If { ternary, cond } => !ternary && !cond,
        Kind::Case { else_branch } => else_branch,
        _ => false,
    }
}
