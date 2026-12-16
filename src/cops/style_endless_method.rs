//! `Style/EndlessMethod` (rubocop 1.92.3), matched directly on Prism's AST,
//! with `EndlessMethodRewriter` and `EndlessMethodBodyHelp` ported in
//! [`endless_method_body`] (only what this cop needs).
//!
//! The runner applies `minimum_target_ruby_version 3.0`; the cop itself
//! reads the target Ruby only for `EndlessMethodBodyHelp`'s
//! `target_ruby_version < 4.0`.
//!
//! Parser-vs-Prism mapping:
//!
//! * `def`/`defs` are both a `DefNode`; `endless?` (no `loc.end`) is a
//!   missing `end_keyword_loc`.
//! * Parser's `node.body` is the def body's only statement when Prism's
//!   `StatementsNode` has one; several statements are a Parser `begin`, and
//!   an implicit `BeginNode` (a `rescue`/`ensure` body) is a `rescue` or
//!   `ensure` node: neither can be made endless, so only the single
//!   statement is ever used as a body.
//! * `node.arguments.source` (with parentheses) is `lparen..rparen`; without
//!   parentheses it is the `ParametersNode`'s range. `arguments.any?` is a
//!   `ParametersNode` being present.
//! * `begin`-typed bodies are `ParenthesesNode` and `BeginNode`; `rescue` is
//!   `RescueModifierNode`; `masgn` is `MultiWriteNode`; `any_match_pattern`
//!   is `MatchPredicateNode`/`MatchRequiredNode`; `while_post`/`until_post`
//!   is a `begin_modifier` `WhileNode`/`UntilNode`. Modifier `if`/`unless`/
//!   `while`/`until` have no `end` keyword (a ternary has no `if` keyword).
//! * `assignment?` covers the `*WriteNode`s (`lvasgn` ... `and_asgn`, all
//!   operator/or/and forms) and, for a call, `setter_method?` (a call with
//!   `equal_loc`, whose `children.last` is its last argument).
//! * A Parser `send`'s arguments include a `&blk` block pass (Prism's
//!   `BlockArgumentNode` in `block`); `parenthesized?` is a `)` closing.
//!   A literal block (`BlockNode`) belongs to its call, as Parser's `block`
//!   wraps its `send_node`; `keywords?` is a `do...end` block. `-> do end`
//!   is a `LambdaNode`, whose `send_node` is no call.
//! * The def's Parser parent (`command_position?`, `argument_receiving_call`,
//!   `ambiguous_operation`) is found from the Prism ancestor stack: a
//!   `StatementsNode` with several statements (or a `ParenthesesNode`,
//!   `EmbeddedStatementsNode`, `BeginNode`, `EnsureNode`, `RescueNode`,
//!   `RescueModifierNode`) is a `begin`/`kwbegin`/`rescue`/`ensure`/`resbody`;
//!   a single statement's parent is the node owning the `StatementsNode`; a
//!   def among an `ArgumentsNode` is an argument of the call owning it.
//!
//! Upstream quirks reproduced: a def whose only statement is another def
//! (whose body is a command call) is not in "command position", so the inner
//! def is never made endless; `next if nested_in_multiline_correction?`
//! leaves an empty corrector, so such offenses are not correctable; a def
//! anywhere among a setter call's arguments is in command position, because
//! `assignment?` (a setter) is tested before `setter_call?`'s
//! `last_argument` check, which is therefore never reached.

use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/EndlessMethod";

const MSG: &str = "Avoid endless method definitions.";
const MSG_MULTI_LINE: &str = "Avoid endless method definitions with multiple lines.";
const MSG_REQUIRE_SINGLE: &str = "Use endless method definitions for single line methods.";
const MSG_REQUIRE_ALWAYS: &str = "Use endless method definitions.";

pub struct EndlessMethod;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EndlessMethod),
    notes: "zero diffs (12-05 recheck after the two-sided ambiguous_operation fix): copdiff \
            spec corpus 29 groups + 5 repos src/default (79 offenses), spec suite 114, mini \
            corpus -a/-A; repos -a/-A default and -a require_always/require_single_line/\
            disallow; 191 adversarial files x 5 styles at 3.0/3.2/3.4 prism/3.4 whitequark \
            (modifier if/unless/while/until, ternary, elsif, and/or/&&/||, nested defs, \
            receivers, operators, heredocs, comments, CRLF, multibyte, binary), offenses and \
            -a/-A",
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    AllowSingleLine,
    AllowAlways,
    Disallow,
    RequireSingleLine,
    RequireAlways,
}

pub struct Cfg {
    style: Style,
    /// `configured_indentation_width`.
    indent_width: i64,
    /// `max_line_length` when `Layout/LineLength` is enabled.
    max_line_length: Option<i64>,
    /// `tab_indentation_width`.
    tab_width: i64,
    /// `space_inside_parens?`.
    space_inside_parens: bool,
    target_ruby: f64,
}

/// A width setting that is either unset (`nil`/`false`) or an integer.
fn opt_int(v: Option<&Value>, what: &str) -> Result<Option<i64>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) => Ok(Some(*i)),
        Some(v) => Err(format!("unsupported {what} {}", v.inspect())),
    }
}

impl super::NativeCop for EndlessMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cc: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cc.str("EnforcedStyle") {
            Some("allow_single_line") => Style::AllowSingleLine,
            Some("allow_always") => Style::AllowAlways,
            Some("disallow") => Style::Disallow,
            Some("require_single_line") => Style::RequireSingleLine,
            Some("require_always") => Style::RequireAlways,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let other = |cop: &str, key: &str| config.for_cop_owned(cop).get(key).cloned();
        let indent_width = match opt_int(cc.get("IndentationWidth"), "IndentationWidth")? {
            Some(w) => w,
            None => {
                opt_int(other("Layout/IndentationWidth", "Width").as_ref(), "Width")?.unwrap_or(2)
            }
        };
        if indent_width < 0 {
            return Err(format!("unsupported indentation width {indent_width}"));
        }
        let tab_width = opt_int(
            other("Layout/IndentationStyle", "IndentationWidth").as_ref(),
            "Layout/IndentationStyle IndentationWidth",
        )?
        .unwrap_or(indent_width);
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            match other("Layout/LineLength", "Max") {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => Some(120),
                Some(Value::Int(i)) => Some(i),
                Some(v) => return Err(format!("unsupported Max {}", v.inspect())),
            }
        } else {
            None
        };
        let space_inside_parens = config.cop_enabled_in_config("Layout/SpaceInsideParens")
            && other("Layout/SpaceInsideParens", "EnforcedStyle")
                .as_ref()
                .and_then(Value::as_str)
                != Some("no_space");
        Ok(Box::new(Cfg {
            style,
            indent_width,
            max_line_length,
            tab_width,
            space_inside_parens,
            target_ruby: config.target_ruby_version(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let mut w = Walker {
            cfg: self,
            src: file.source,
            comments,
            stack: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// `EndlessMethodRewriter` and `EndlessMethodBodyHelp`, on Prism nodes that
/// stand for Parser nodes (see the module docs for the mapping).
pub mod endless_method_body {
    use ruby_prism::{CallNode, DefNode, Node, Visit};

    /// `assignment?`: the Parser assignment types, and a setter call.
    pub fn is_assignment(n: &Node<'_>) -> bool {
        assignment_value(n).is_some()
    }

    /// `node.children.last` of an assignment (`assignment?`), the value.
    fn assignment_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
        macro_rules! values {
            ($($as:ident),* $(,)?) => {
                $(if let Some(x) = n.$as() { return Some(x.value()); })*
            };
        }
        values!(
            as_local_variable_write_node,
            as_instance_variable_write_node,
            as_class_variable_write_node,
            as_global_variable_write_node,
            as_constant_write_node,
            as_constant_path_write_node,
            as_multi_write_node,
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
        );
        // A setter (`loc.operator`): `children.last` is the last argument.
        let c = n.as_call_node()?;
        c.equal_loc()?;
        c.arguments()?.arguments().iter().last()
    }

    /// `assigned_value`: `None` when it is `node` itself.
    pub fn assigned_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
        fn step<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
            match n.as_rescue_modifier_node() {
                Some(r) => Some(r.expression()),
                None => assignment_value(n),
            }
        }
        let mut cur = step(node)?;
        while let Some(next) = step(&cur) {
            cur = next;
        }
        Some(cur)
    }

    /// The Parser body of a def: its only statement.
    pub fn single_body<'pr>(d: &DefNode<'pr>) -> Option<Node<'pr>> {
        let s = d.body()?.as_statements_node()?;
        let body = s.body();
        if body.len() == 1 {
            body.iter().next()
        } else {
            None
        }
    }

    /// Parser `parenthesized?` for a `send`: `loc.end` is `)`.
    fn call_parenthesized(c: &CallNode<'_>) -> bool {
        c.closing_loc().is_some_and(|l| l.as_slice() == b")")
    }

    fn arguments_nonempty(a: Option<ruby_prism::ArgumentsNode<'_>>) -> bool {
        a.is_some_and(|a| !a.arguments().is_empty())
    }

    fn block_pass(b: Option<Node<'_>>) -> bool {
        b.is_some_and(|b| b.as_block_argument_node().is_some())
    }

    /// `command_call?`.
    pub fn command_call(node: &Node<'_>) -> bool {
        if let Some(r) = node.as_return_node() {
            return r.arguments().is_some();
        }
        if let Some(c) = node.as_call_node() {
            return (arguments_nonempty(c.arguments()) || block_pass(c.block()))
                && !call_parenthesized(&c)
                && !super::super::util::operator_method(c.name().as_slice())
                && c.equal_loc().is_none();
        }
        if let Some(s) = node.as_super_node() {
            return (arguments_nonempty(s.arguments()) || block_pass(s.block()))
                && !s.rparen_loc().is_some_and(|l| l.as_slice() == b")");
        }
        if let Some(y) = node.as_yield_node() {
            return arguments_nonempty(y.arguments())
                && !y.rparen_loc().is_some_and(|l| l.as_slice() == b")");
        }
        false
    }

    /// `negated_command_call?`.
    pub fn negated_command_call(node: &Node<'_>) -> bool {
        let Some(c) = node.as_call_node() else {
            return false;
        };
        c.name().as_slice() == b"!"
            && !c.is_safe_navigation()
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
            && c.message_loc().is_some_and(|l| l.as_slice() == b"!")
            && c.receiver().is_some_and(|r| command_call(&r))
    }

    /// The Parser `send_node` of each `do...end` block in `node`'s subtree
    /// (`each_node(:any_block)` with `keywords?`), `None` for a lambda
    /// literal's.
    pub fn do_end_blocks<'pr>(node: &Node<'pr>) -> Vec<Option<Node<'pr>>> {
        struct V<'pr> {
            out: Vec<Option<Node<'pr>>>,
        }
        fn do_end(b: Option<Node<'_>>) -> bool {
            b.and_then(|b| b.as_block_node())
                .is_some_and(|b| b.closing_loc().as_slice() == b"end")
        }
        impl<'pr> Visit<'pr> for V<'pr> {
            fn visit_call_node(&mut self, n: &CallNode<'pr>) {
                if do_end(n.block()) {
                    self.out.push(Some(n.as_node()));
                }
                ruby_prism::visit_call_node(self, n);
            }
            fn visit_super_node(&mut self, n: &ruby_prism::SuperNode<'pr>) {
                if do_end(n.block()) {
                    self.out.push(Some(n.as_node()));
                }
                ruby_prism::visit_super_node(self, n);
            }
            fn visit_forwarding_super_node(&mut self, n: &ruby_prism::ForwardingSuperNode<'pr>) {
                if n.block()
                    .is_some_and(|b| b.closing_loc().as_slice() == b"end")
                {
                    self.out.push(Some(n.as_node()));
                }
                ruby_prism::visit_forwarding_super_node(self, n);
            }
            fn visit_lambda_node(&mut self, n: &ruby_prism::LambdaNode<'pr>) {
                if n.closing_loc().as_slice() == b"end" {
                    self.out.push(None);
                }
                ruby_prism::visit_lambda_node(self, n);
            }
        }
        let mut v = V { out: vec![] };
        v.visit(node);
        v.out
    }

    /// `ends_with_omitted_hash_value?` or `ends_with_anonymous_argument?`.
    pub fn ends_with_omission(body: &Node<'_>) -> bool {
        struct V {
            end: usize,
            found: bool,
        }
        impl<'pr> Visit<'pr> for V {
            fn visit_assoc_node(&mut self, n: &ruby_prism::AssocNode<'pr>) {
                if n.value().as_implicit_node().is_some() && n.location().end() as usize == self.end
                {
                    self.found = true;
                }
                ruby_prism::visit_assoc_node(self, n);
            }
            fn visit_splat_node(&mut self, n: &ruby_prism::SplatNode<'pr>) {
                if n.expression().is_none() && n.location().end() as usize == self.end {
                    self.found = true;
                }
                ruby_prism::visit_splat_node(self, n);
            }
            fn visit_assoc_splat_node(&mut self, n: &ruby_prism::AssocSplatNode<'pr>) {
                if n.value().is_none() && n.location().end() as usize == self.end {
                    self.found = true;
                }
                ruby_prism::visit_assoc_splat_node(self, n);
            }
            fn visit_block_argument_node(&mut self, n: &ruby_prism::BlockArgumentNode<'pr>) {
                if n.expression().is_none() && n.location().end() as usize == self.end {
                    self.found = true;
                }
                ruby_prism::visit_block_argument_node(self, n);
            }
        }
        let mut v = V {
            end: body.location().end() as usize,
            found: false,
        };
        v.visit(body);
        v.found
    }

    /// `low_precedence_body?`.
    pub fn low_precedence_body(body: &Node<'_>) -> bool {
        if body.as_match_predicate_node().is_some() || body.as_match_required_node().is_some() {
            return true;
        }
        if let Some(n) = body.as_and_node() {
            return n.operator_loc().as_slice() == b"and";
        }
        if let Some(n) = body.as_or_node() {
            return n.operator_loc().as_slice() == b"or";
        }
        if let Some(n) = body.as_if_node() {
            return n.if_keyword_loc().is_some() && n.end_keyword_loc().is_none();
        }
        if let Some(n) = body.as_unless_node() {
            return n.end_keyword_loc().is_none();
        }
        if let Some(n) = body.as_while_node() {
            return n.is_begin_modifier() || n.end_keyword_loc().is_none();
        }
        if let Some(n) = body.as_until_node() {
            return n.is_begin_modifier() || n.end_keyword_loc().is_none();
        }
        false
    }

    /// `heredoc?` on a string-like node.
    fn heredoc_opening(l: Option<ruby_prism::Location<'_>>) -> bool {
        l.is_some_and(|l| l.as_slice().starts_with(b"<<"))
    }

    /// `use_heredoc?`: a heredoc anywhere in the def's body.
    pub fn use_heredoc(d: &DefNode<'_>) -> bool {
        struct V {
            found: bool,
        }
        impl<'pr> Visit<'pr> for V {
            fn visit_string_node(&mut self, n: &ruby_prism::StringNode<'pr>) {
                self.found |= heredoc_opening(n.opening_loc());
            }
            fn visit_interpolated_string_node(
                &mut self,
                n: &ruby_prism::InterpolatedStringNode<'pr>,
            ) {
                self.found |= heredoc_opening(n.opening_loc());
                ruby_prism::visit_interpolated_string_node(self, n);
            }
            fn visit_x_string_node(&mut self, n: &ruby_prism::XStringNode<'pr>) {
                self.found |= heredoc_opening(Some(n.opening_loc()));
            }
            fn visit_interpolated_x_string_node(
                &mut self,
                n: &ruby_prism::InterpolatedXStringNode<'pr>,
            ) {
                self.found |= heredoc_opening(Some(n.opening_loc()));
                ruby_prism::visit_interpolated_x_string_node(self, n);
            }
        }
        let Some(body) = d.body() else {
            return false;
        };
        let mut v = V { found: false };
        v.visit(&body);
        v.found
    }
}

use endless_method_body as emb;

/// What upstream reads of a def's Parser parent.
#[derive(Debug, Default)]
struct ParentCtx {
    /// `command_position?`.
    command_position: bool,
    /// `argument_receiving_call`: (`parenthesized?`, `arguments.one?`).
    arg_call: Option<(bool, bool)>,
    /// `ambiguous_when_made_endless?`.
    ambiguous: bool,
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    src: &'a SourceFile,
    comments: Vec<(usize, usize)>,
    /// Prism ancestors, the current node last.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
}

fn same<'pr>(a: &Node<'pr>, b: &Node<'pr>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start()
        && la.end() == lb.end()
        && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// `ambiguous_operation(node) && ambiguous_enclosing_operation?(operation)`,
/// given the def's Parser parent. The pattern only asks that the parent
/// holds a def as its `if`/`unless` branch, its `and`/`or` left side or its
/// `while`/`until` body: the def being checked may be any child, so a def in
/// a modifier's condition or on the right of `and`/`or` counts too.
/// `modifier_form?` is an `if`/`unless` keyword (not `elsif` or a ternary)
/// or a `while`/`until` (not `while_post`) without `end`; `operator_keyword?`
/// is any `and`/`or`.
fn ambiguous_operation(p: &Node<'_>) -> bool {
    fn def_body(s: Option<ruby_prism::StatementsNode<'_>>) -> bool {
        s.is_some_and(|s| {
            let body = s.body();
            body.len() == 1 && body.iter().all(|n| n.as_def_node().is_some())
        })
    }
    if let Some(i) = p.as_if_node() {
        // A modifier `if` has no `else` branch.
        return i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
            && i.end_keyword_loc().is_none()
            && def_body(i.statements());
    }
    if let Some(u) = p.as_unless_node() {
        return u.end_keyword_loc().is_none() && def_body(u.statements());
    }
    if let Some(w) = p.as_while_node() {
        return !w.is_begin_modifier() && w.end_keyword_loc().is_none() && def_body(w.statements());
    }
    if let Some(w) = p.as_until_node() {
        return !w.is_begin_modifier() && w.end_keyword_loc().is_none() && def_body(w.statements());
    }
    if let Some(a) = p.as_and_node() {
        return a.left().as_def_node().is_some();
    }
    if let Some(o) = p.as_or_node() {
        return o.left().as_def_node().is_some();
    }
    false
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc_range(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// Ruby's `String#lstrip` set: whitespace and NUL.
fn strip_byte(b: u8) -> bool {
    b == 0 || super::util::is_space(b)
}

impl<'pr> Walker<'_, 'pr> {
    /// Runs `f` with `node` pushed unless it is already the top of the stack
    /// (a child visited through `visit` was pushed by `visit_branch_node_enter`).
    fn with_pushed(&mut self, node: Node<'pr>, f: impl FnOnce(&mut Self)) {
        let pushed = !self.stack.last().is_some_and(|t| same(t, &node));
        if pushed {
            self.stack.push(node);
        }
        f(self);
        if pushed {
            self.stack.pop();
        }
    }

    fn bytes(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = Vec::new();
        self.src.buffer_bytes(begin, end, &mut out);
        out
    }

    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    fn multiline(&self, d: &DefNode<'_>) -> bool {
        let (b, e) = range(&d.as_node());
        self.line(b) != self.line(e)
    }

    /// The Parser parent context of the def on top of the stack.
    fn parent_ctx(&self, d: &DefNode<'pr>) -> ParentCtx {
        let me = d.as_node();
        let n = self.stack.len();
        // The def is the top of the stack; its Prism parent is below it.
        let base = if self.stack.last().is_some_and(|t| same(t, &me)) {
            n - 1
        } else {
            n
        };
        let at = |i: usize| -> Option<&Node<'pr>> {
            if i <= base {
                self.stack.get(base - i)
            } else {
                None
            }
        };
        let mut ctx = ParentCtx::default();
        let Some(p1) = at(1) else {
            ctx.command_position = true;
            return ctx;
        };
        if let Some(s) = p1.as_statements_node() {
            if s.body().len() > 1 {
                ctx.command_position = true;
                return ctx;
            }
            let Some(p2) = at(2) else {
                ctx.command_position = true;
                return ctx;
            };
            ctx.command_position = match p2 {
                Node::ProgramNode { .. }
                | Node::ParenthesesNode { .. }
                | Node::EmbeddedStatementsNode { .. }
                | Node::BeginNode { .. }
                | Node::RescueNode { .. }
                | Node::EnsureNode { .. }
                | Node::UnlessNode { .. }
                | Node::WhenNode { .. }
                | Node::InNode { .. }
                | Node::WhileNode { .. }
                | Node::UntilNode { .. }
                | Node::ForNode { .. }
                | Node::ClassNode { .. }
                | Node::ModuleNode { .. }
                | Node::SingletonClassNode { .. }
                | Node::BlockNode { .. }
                | Node::LambdaNode { .. } => true,
                Node::IfNode { .. } => p2
                    .as_if_node()
                    .is_some_and(|i| i.if_keyword_loc().is_some()),
                Node::ElseNode { .. } => match at(3) {
                    Some(p3) => match p3.as_if_node() {
                        Some(i) => i.if_keyword_loc().is_some(),
                        None => true,
                    },
                    None => false,
                },
                _ => false,
            };
            ctx.ambiguous = ambiguous_operation(p2);
            return ctx;
        }
        if let Some(a) = p1.as_arguments_node() {
            if let Some(c) = at(2).and_then(|p| p.as_call_node()) {
                // A setter is `assignment?`, so `command_position?` holds
                // before its `setter_call?` line is reached; it is still the
                // `argument_receiving_call`.
                ctx.command_position = c.equal_loc().is_some();
                let block_pass = c
                    .block()
                    .is_some_and(|b| b.as_block_argument_node().is_some());
                let count = a.arguments().len() + usize::from(block_pass);
                let parenthesized = c.closing_loc().is_some_and(|l| l.as_slice() == b")");
                ctx.arg_call = Some((parenthesized, count == 1));
            }
            return ctx;
        }
        match p1 {
            Node::ParenthesesNode { .. }
            | Node::RescueModifierNode { .. }
            | Node::BeginNode { .. }
            | Node::EnsureNode { .. }
            | Node::RescueNode { .. } => ctx.command_position = true,
            Node::MultiWriteNode { .. } => {}
            _ => ctx.command_position = emb::is_assignment(p1),
        }
        // The def is a modifier's condition or either side of `and`/`or`.
        ctx.ambiguous = ambiguous_operation(p1);
        ctx
    }

    fn on_def(&mut self, d: &DefNode<'pr>) {
        let name = d.name();
        let name = name.as_slice();
        let comparison = matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<");
        if (!comparison && name.ends_with(b"=")) || emb::use_heredoc(d) {
            return;
        }
        let endless = d.end_keyword_loc().is_none();
        match self.cfg.style {
            Style::AllowSingleLine | Style::AllowAlways => {
                if !endless || !self.multiline(d) || self.cfg.style == Style::AllowAlways {
                    return;
                }
                let edits = self.multiline_edits(d);
                self.add(d, MSG_MULTI_LINE, edits);
            }
            Style::Disallow => {
                if !endless {
                    return;
                }
                let edits = self.multiline_edits(d);
                self.add(d, MSG, edits);
            }
            Style::RequireSingleLine => {
                if endless && self.multiline(d) {
                    let edits = self.multiline_edits(d);
                    self.add(d, MSG_MULTI_LINE, edits);
                } else if let Some(body) = self.convertible(d)
                    && !self.endless_replacement(d, &body).contains(&b'\n')
                {
                    let edits = if self.nested_in_multiline_correction() {
                        None
                    } else {
                        Some(self.endless_edits(d, &body))
                    };
                    self.add(d, MSG_REQUIRE_SINGLE, edits);
                }
            }
            Style::RequireAlways => {
                if let Some(body) = self.convertible(d) {
                    let edits = Some(self.endless_edits(d, &body));
                    self.add(d, MSG_REQUIRE_ALWAYS, edits);
                }
            }
        }
    }

    fn add(&mut self, d: &DefNode<'_>, msg: &str, edits: Option<Vec<Edit>>) {
        let (b, e) = range(&d.as_node());
        if self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            return;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            b,
            e,
            edits,
        ));
    }

    /// `nested_in_multiline_correction?`.
    fn nested_in_multiline_correction(&self) -> bool {
        let n = self.stack.len().saturating_sub(1);
        self.stack[..n].iter().any(|a| {
            let Some(d) = a.as_def_node() else {
                return false;
            };
            if d.end_keyword_loc().is_some() || emb::use_heredoc(&d) {
                return false;
            }
            match self.cfg.style {
                Style::Disallow => true,
                Style::AllowSingleLine | Style::RequireSingleLine => self.multiline(&d),
                _ => false,
            }
        })
    }

    /// The corrector block of a `correct_to_multiline` offense: `None`
    /// (empty corrector) when nested in a multiline correction.
    fn multiline_edits(&self, d: &DefNode<'_>) -> Option<Vec<Edit>> {
        if self.nested_in_multiline_correction() {
            return None;
        }
        Some(vec![self.correct_to_multiline(d)])
    }

    /// `receiver(node)`.
    fn receiver(&self, d: &DefNode<'_>) -> Vec<u8> {
        if d.receiver().is_none() {
            return vec![];
        }
        let r = self.bytes(
            d.def_keyword_loc().end() as usize,
            d.name_loc().start() as usize,
        );
        let lead = r.iter().take_while(|&&b| strip_byte(b)).count();
        r[lead..].to_vec()
    }

    /// `EndlessMethod#arguments(node)`.
    fn arguments(&self, d: &DefNode<'_>) -> Vec<u8> {
        let Some(p) = d.parameters() else {
            return vec![];
        };
        match (d.lparen_loc(), d.rparen_loc()) {
            (Some(l), Some(r)) => self.bytes(l.start() as usize, r.end() as usize),
            _ => {
                let pad: &[u8] = if self.cfg.space_inside_parens {
                    b" "
                } else {
                    b""
                };
                let (b, e) = loc_range(&p.location());
                let mut out = b"(".to_vec();
                out.extend_from_slice(pad);
                out.extend(self.bytes(b, e));
                out.extend_from_slice(pad);
                out.push(b')');
                out
            }
        }
    }

    fn def_head(&self, d: &DefNode<'_>) -> Vec<u8> {
        let mut r = b"def ".to_vec();
        r.extend(self.receiver(d));
        let (nb, ne) = loc_range(&d.name_loc());
        r.extend(self.bytes(nb, ne));
        r.extend(self.arguments(d));
        r
    }

    /// `correct_to_multiline`.
    fn correct_to_multiline(&self, d: &DefNode<'_>) -> Edit {
        let (begin, end) = range(&d.as_node());
        let col = super::util::column(self.src, begin);
        let mut r = self.def_head(d);
        r.push(b'\n');
        r.extend(std::iter::repeat_n(
            b' ',
            col + self.cfg.indent_width as usize,
        ));
        // An endless def's body is one statement: its `StatementsNode`
        // spans exactly `node.body.source`.
        if let Some(body) = d.body() {
            let (bb, be) = range(&body);
            r.extend(self.bytes(bb, be));
        }
        r.push(b'\n');
        r.extend(std::iter::repeat_n(b' ', col));
        r.extend_from_slice(b"end");
        Edit {
            begin,
            end,
            replacement: r,
            replacement_json: None,
        }
    }

    /// `endless_replacement`.
    fn endless_replacement(&self, d: &DefNode<'_>, body: &Node<'_>) -> Vec<u8> {
        let mut r = self.def_head(d);
        r.extend_from_slice(b" = ");
        let (bb, be) = range(body);
        r.extend(self.bytes(bb, be));
        while r.last().is_some_and(|&b| strip_byte(b)) {
            r.pop();
        }
        r
    }

    /// The end of the signature (`signature_to_body_range`'s start).
    fn signature_end(&self, d: &DefNode<'_>) -> usize {
        match d.parameters() {
            Some(p) => match d.rparen_loc() {
                Some(r) if d.lparen_loc().is_some() => r.end() as usize,
                _ => p.location().end() as usize,
            },
            None => d.name_loc().end() as usize,
        }
    }

    /// `convertible_to_endless?`: the Parser body when it holds.
    fn convertible(&self, d: &DefNode<'pr>) -> Option<Node<'pr>> {
        let end_kw = d.end_keyword_loc()?;
        d.body()?;
        let body = emb::single_body(d)?;
        // comment_in_discarded_range?
        let (bb, be) = range(&body);
        let discarded = [(self.signature_end(d), bb), (be, end_kw.end() as usize)];
        if self
            .comments
            .iter()
            .any(|&(cb, ce)| discarded.iter().any(|&(rb, re)| cb >= rb && ce <= re))
        {
            return None;
        }
        let ctx = self.parent_ctx(d);
        if !self.endless_method_body(&body, &ctx) {
            return None;
        }
        if self.too_long(d, &body) || ctx.ambiguous {
            return None;
        }
        Some(body)
    }

    /// `endless_method_body?`.
    fn endless_method_body(&self, body: &Node<'_>, ctx: &ParentCtx) -> bool {
        if matches!(
            body,
            Node::ParenthesesNode { .. }
                | Node::BeginNode { .. }
                | Node::RescueModifierNode { .. }
                | Node::MultiWriteNode { .. }
        ) {
            return false;
        }
        if emb::low_precedence_body(body) || emb::ends_with_omission(body) {
            return false;
        }
        let assignment = emb::is_assignment(body);
        if assignment {
            let v = emb::assigned_value(body);
            if v.as_ref()
                .unwrap_or(body)
                .as_array_node()
                .is_some_and(|a| a.opening_loc().is_none())
            {
                return false;
            }
        }
        !self.command_disallowed(body, ctx, assignment)
    }

    /// `command_disallowed_in_endless_body?`.
    fn command_disallowed(&self, body: &Node<'_>, ctx: &ParentCtx, assignment: bool) -> bool {
        if assignment && emb::command_call(emb::assigned_value(body).as_ref().unwrap_or(body)) {
            return true;
        }
        // body_disallowed_outside_statement?
        if let Some(inner) = body.as_def_node()
            && inner.end_keyword_loc().is_none()
            && emb::single_body(&inner).is_some_and(|b| emb::command_call(&b))
        {
            return true;
        }
        let blocks = emb::do_end_blocks(body);
        if emb::command_call(body) && !ctx.command_position {
            match ctx.arg_call {
                None => return true,
                Some((_, one)) => {
                    if self.cfg.target_ruby < 4.0 || !one {
                        return true;
                    }
                }
            }
        }
        if let Some((parenthesized, _)) = ctx.arg_call
            && !parenthesized
            && blocks.iter().any(Option::is_some)
        {
            return true;
        }
        if emb::negated_command_call(body) {
            return true;
        }
        blocks
            .iter()
            .any(|s| s.as_ref().is_some_and(emb::command_call))
    }

    /// `too_long_when_made_endless?`.
    fn too_long(&self, d: &DefNode<'_>, body: &Node<'_>) -> bool {
        let Some(max) = self.cfg.max_line_length else {
            return false;
        };
        let (Some(end_kw), kw) = (d.end_keyword_loc(), d.def_keyword_loc()) else {
            return false;
        };
        let src = self.src;
        let kw_line = self.line(kw.start() as usize);
        let kw_col = super::util::column(src, kw.start() as usize);
        let end_line = self.line(end_kw.end() as usize);
        let end_col = super::util::column(src, end_kw.end() as usize);
        let mut line: String = src.line_text(kw_line).chars().take(kw_col).collect();
        line.push_str(&String::from_utf8_lossy(&self.endless_replacement(d, body)));
        line.extend(src.line_text(end_line).chars().skip(end_col));
        line_length(&line, self.cfg.tab_width) > max
    }
}

/// `LineLengthHelp#line_length`: characters plus `indentation_difference`.
fn line_length(line: &str, tab_width: i64) -> i64 {
    let chars: Vec<char> = line.chars().collect();
    // `line.match?(/^[^\t]/)`: some line start is followed by a non-tab.
    let any_untabbed = chars
        .iter()
        .enumerate()
        .any(|(i, &c)| (i == 0 || chars[i - 1] == '\n') && c != '\t');
    let index = if any_untabbed {
        0
    } else {
        chars.iter().position(|&c| c != '\t').unwrap_or(0)
    };
    chars.len() as i64 + index as i64 * (tab_width - 1)
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        self.with_pushed(node.as_node(), |w| {
            ruby_prism::visit_statements_node(w, node)
        });
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        self.with_pushed(node.as_node(), |w| {
            ruby_prism::visit_arguments_node(w, node)
        });
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        self.with_pushed(node.as_node(), |w| ruby_prism::visit_else_node(w, node));
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        self.with_pushed(node.as_node(), |w| ruby_prism::visit_ensure_node(w, node));
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.with_pushed(node.as_node(), |w| ruby_prism::visit_rescue_node(w, node));
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.with_pushed(node.as_node(), |w| {
            w.on_def(node);
            ruby_prism::visit_def_node(w, node);
        });
    }
}

impl Walker<'_, '_> {
    /// `correct_to_endless`.
    fn endless_edits(&self, d: &DefNode<'_>, body: &Node<'_>) -> Vec<Edit> {
        let edit = |begin: usize, end: usize, r: &[u8]| Edit {
            begin,
            end,
            replacement: r.to_vec(),
            replacement_json: None,
        };
        let (bb, be) = range(body);
        let end_kw = d.end_keyword_loc().map_or(be, |l| l.end() as usize);
        let mut edits = vec![];
        match d.parameters() {
            Some(p) if d.lparen_loc().is_none() => {
                edits.push(edit(
                    d.name_loc().end() as usize,
                    p.location().start() as usize,
                    b"(",
                ));
                edits.push(edit(self.signature_end(d), bb, b") = "));
            }
            _ => edits.push(edit(self.signature_end(d), bb, b" = ")),
        }
        edits.push(edit(be, end_kw, b""));
        edits
    }
}
