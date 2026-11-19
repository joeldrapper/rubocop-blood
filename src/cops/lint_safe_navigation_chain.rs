//! `Lint/SafeNavigationChain`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`) whose
//! receiver is a `csend`, a block on a `csend`, or a `begin` (parentheses)
//! holding just a `csend`. Parser-vs-Prism mapping:
//!
//! * `send` = a CallNode without `&.` that has a receiver, plus the sends
//!   Parser nests in other nodes: the `recv.m`/`recv[i]` of an operator
//!   assignment (`Call`/`Index` `OperatorWrite`/`OrWrite`/`AndWrite`, method
//!   `m`/`[]`) and multiple-assignment targets (`CallTargetNode` `m=`,
//!   `IndexTargetNode` `[]=`). Its range is `util::send_range` (no literal
//!   block) or up to the selector / `]`.
//! * `csend` = a CallNode with `&.` and no literal block; a block on one is
//!   the CallNode with its BlockNode.
//! * `nil_methods` is `nil.methods` of the upstream process (Ruby 3.3 with
//!   json/psych loaded, below), `to_d` and `AllowedMethods` (+ the
//!   deprecated keys). `rubocop-discourse` loads ActiveSupport's
//!   `object/blank`, adding four more; a `require` of anything but the known
//!   plugin gems could change `nil.methods`, so it goes to the bridge.
//! * Parser's parent of a node (for `require_safe_navigation?`, the ternary
//!   checks and the autocorrect's `command_call_allowed?`) is found from the
//!   Prism ancestor stack: wrappers (Statements, Arguments, Else, Rescue,
//!   Ensure) are skipped, a body slot with two or more statements is a
//!   `begin`, as are parentheses and `#{}`.
//! * Parser's structural `==` (the `&&` receiver and ternary-condition
//!   checks) compares a structural fingerprint of the common receiver
//!   shapes (calls, variables, constants, literals, parentheses) and falls
//!   back to the source text for anything else.

use super::util::{literal_block, offense, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/SafeNavigationChain";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&SafeNavigationChain),
    notes: "nil.methods hardcoded (Ruby 3.3 + json/psych; rubocop-discourse adds ActiveSupport's blank); unknown `require`s go to the bridge",
};

const MSG: &str = "Do not chain ordinary method call after safe navigation operator.";

/// `nil.methods` in an upstream run (Ruby 3.3.6, json and psych loaded),
/// and `other_stdlib_methods` (`to_d`).
const NIL_METHODS: &str = "\
    ! != !~ & <=> == === =~ ^ __id__ __send__ class clone define_singleton_method display \
    dup enum_for eql? equal? extend freeze frozen? hash inspect instance_eval instance_exec \
    instance_of? instance_variable_defined? instance_variable_get instance_variable_set \
    instance_variables is_a? itself kind_of? method methods nil? object_id private_methods \
    protected_methods public_method public_methods public_send rationalize \
    remove_instance_variable respond_to? send singleton_class singleton_method \
    singleton_methods tap then to_a to_c to_enum to_f to_h to_i to_json to_r to_s to_yaml \
    yield_self | to_d";

/// Added to `NilClass` by `active_support/core_ext/object/blank` (which
/// `rubocop-discourse` requires).
const ACTIVE_SUPPORT_BLANK: &[&str] = &["blank?", "duplicable?", "presence", "present?"];

/// Plugin gems that leave `nil.methods` as it is.
const PLAIN_PLUGINS: &[&str] = &[
    "rubocop-capybara",
    "rubocop-factory_bot",
    "rubocop-i18n",
    "rubocop-internal_affairs",
    "rubocop-md",
    "rubocop-minitest",
    "rubocop-packaging",
    "rubocop-performance",
    "rubocop-rails",
    "rubocop-rake",
    "rubocop-rspec",
    "rubocop-rspec_rails",
];

const OPERATOR_METHODS: &str = "\
    | ^ & <=> == === =~ > >= < <= << >> + - * / % ** ~ +@ -@ !@ ~@ [] []= ! != !~ `";

pub struct SafeNavigationChain;

pub struct Cfg {
    nil_methods: HashSet<Vec<u8>>,
}

/// `allowed_methods` (`AllowedMethods`, plus `IgnoredMethods` and
/// `ExcludedMethods` unless one of those holds a regexp), as symbols.
fn allowed_methods(cop_config: &CopConfig) -> Result<Vec<String>, String> {
    let list = |key: &str| cop_config.get(key).map(Value::to_array).unwrap_or_default();
    let mut values = list("AllowedMethods");
    let deprecated: Vec<Value> = [list("IgnoredMethods"), list("ExcludedMethods")].concat();
    if !deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
        values.extend(deprecated);
    }
    values
        .iter()
        .map(|v| match v {
            Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
            // `to_sym` raises upstream.
            other => Err(format!("AllowedMethods: {}", other.inspect())),
        })
        .collect()
}

impl super::NativeCop for SafeNavigationChain {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let mut nil_methods: HashSet<Vec<u8>> = NIL_METHODS
            .split_whitespace()
            .map(|m| m.as_bytes().to_vec())
            .collect();
        let mut loaded = config.plugins();
        loaded.extend(config.requires());
        for gem in &loaded {
            if gem == "rubocop-discourse" {
                nil_methods.extend(ACTIVE_SUPPORT_BLANK.iter().map(|m| m.as_bytes().to_vec()));
            } else if !PLAIN_PLUGINS.contains(&gem.as_str()) {
                return Err(format!("{gem} may change nil.methods"));
            }
        }
        nil_methods.extend(
            allowed_methods(cop_config)?
                .into_iter()
                .map(String::into_bytes),
        );
        Ok(Box::new(Cfg { nil_methods }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            cfg: self,
            stack: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn contains(outer: (usize, usize), inner: (usize, usize)) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

fn in_node(node: Option<Node<'_>>, inner: (usize, usize)) -> bool {
    node.is_some_and(|n| contains(span(&n.location()), inner))
}

fn multi(stmts: &Option<ruby_prism::StatementsNode<'_>>) -> bool {
    stmts.as_ref().is_some_and(|s| s.body().len() >= 2)
}

/// A Parser `send` whose receiver may be a safe navigation.
struct Send<'pr> {
    receiver: Node<'pr>,
    name: &'pr [u8],
    dot: Option<usize>,
    range: (usize, usize),
    /// The arguments' ranges (Parser's, block-pass included).
    args: Vec<(usize, usize)>,
    /// A CallNode without a literal block (the others' Parser parent is
    /// their block or assignment, which the cop never looks at).
    plain: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Branch {
    Cond,
    Then,
    Else,
}

/// The Parser parent of a node, as far as the cop looks at it.
enum Parent<'pr> {
    /// No parent (the only statement of the file).
    Root,
    /// `begin`, `kwbegin`, `rescue`, `ensure`, or a `resbody`'s body.
    Stmt,
    And {
        semantic: bool,
        lhs: Node<'pr>,
        is_rhs: bool,
    },
    Or {
        semantic: bool,
    },
    If {
        ternary: bool,
        branch: Branch,
        cond: Node<'pr>,
    },
    Loop {
        post: bool,
        cond: bool,
        body: bool,
    },
    Case {
        cond: bool,
    },
    /// `block`, `when`, `in_pattern`, `class`, `module`, `sclass`.
    Body {
        is_body: bool,
    },
    Def {
        endless: bool,
    },
    /// The value of a `rescue` modifier.
    ResbodyModifier,
    /// A call taking arguments: a non-assignment non-operator call, `yield`,
    /// `super`, `return`, `break`, `next`.
    ArgTaking {
        nargs: usize,
        first: bool,
        paren_multiline: bool,
    },
    /// An assignment (setter calls included); `idx` is its stack index.
    Assign {
        last: bool,
        idx: usize,
    },
    Other,
}

struct Walker<'a, 'pr> {
    src: &'a [u8],
    cfg: &'a Cfg,
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl<'a, 'pr> Walker<'a, 'pr> {
    fn text(&self, (b, e): (usize, usize)) -> &'a [u8] {
        &self.src[b..e]
    }

    fn multiline(&self, range: (usize, usize)) -> bool {
        self.text(range).contains(&b'\n')
    }

    /// A structural fingerprint standing in for Parser's `Node#==`.
    fn fp(&self, node: &Node<'pr>, out: &mut Vec<u8>) {
        if let Some(c) = node.as_call_node() {
            let blk = literal_block(&c);
            if blk.is_some() {
                out.extend_from_slice(b"block(");
            }
            out.extend_from_slice(if c.is_safe_navigation() {
                b"csend("
            } else {
                b"send("
            });
            match c.receiver() {
                Some(r) => self.fp(&r, out),
                None => out.extend_from_slice(b"nil"),
            }
            out.push(b' ');
            out.extend_from_slice(c.name().as_slice());
            if let Some(a) = c.arguments() {
                for arg in a.arguments().iter() {
                    out.push(b' ');
                    self.fp(&arg, out);
                }
            }
            if let Some(b) = c.block().filter(|b| b.as_block_argument_node().is_some()) {
                out.push(b' ');
                self.fp(&b, out);
            }
            out.push(b')');
            if let Some(b) = blk {
                out.extend_from_slice(self.text(span(&b.location())));
                out.push(b')');
            }
            return;
        }
        if let Some(p) = node.as_parentheses_node() {
            out.extend_from_slice(b"begin(");
            if let Some(b) = p.body() {
                match b.as_statements_node() {
                    Some(s) => {
                        for st in s.body().iter() {
                            self.fp(&st, out);
                            out.push(b' ');
                        }
                    }
                    None => self.fp(&b, out),
                }
            }
            out.push(b')');
            return;
        }
        let (tag, name): (&[u8], &[u8]) = if let Some(n) = node.as_local_variable_read_node() {
            (b"lvar", n.name().as_slice())
        } else if let Some(n) = node.as_instance_variable_read_node() {
            (b"ivar", n.name().as_slice())
        } else if let Some(n) = node.as_class_variable_read_node() {
            (b"cvar", n.name().as_slice())
        } else if let Some(n) = node.as_global_variable_read_node() {
            (b"gvar", n.name().as_slice())
        } else if let Some(n) = node.as_constant_read_node() {
            (b"const(nil)", n.name().as_slice())
        } else if let Some(n) = node.as_constant_path_node() {
            out.extend_from_slice(b"const(");
            match n.parent() {
                Some(p) => self.fp(&p, out),
                None => out.extend_from_slice(b"cbase"),
            }
            (b")", n.name().map_or(&b""[..], |c| c.as_slice()))
        } else if node.as_self_node().is_some() {
            (b"self", b"")
        } else if let Some(n) = node.as_symbol_node() {
            out.extend_from_slice(b"sym:");
            out.extend_from_slice(n.unescaped());
            return;
        } else if let Some(n) = node.as_string_node() {
            out.extend_from_slice(b"str:");
            out.extend_from_slice(n.unescaped());
            return;
        } else {
            (b"src", self.text(span(&node.location())))
        };
        out.extend_from_slice(tag);
        out.push(b':');
        out.extend_from_slice(name);
    }

    fn same(&self, a: &Node<'pr>, b: &Node<'pr>) -> bool {
        let (mut x, mut y) = (vec![], vec![]);
        self.fp(a, &mut x);
        self.fp(b, &mut y);
        x == y
    }

    /// The Parser parent of `stack[idx]`.
    fn parent_of(&self, idx: usize) -> Parent<'pr> {
        let me = span(&self.stack[idx].location());
        let mut j = idx;
        let anc = loop {
            if j == 0 {
                return Parent::Root;
            }
            j -= 1;
            let n = &self.stack[j];
            if n.as_statements_node().is_none()
                && n.as_arguments_node().is_none()
                && n.as_else_node().is_none()
                && n.as_rescue_node().is_none()
                && n.as_ensure_node().is_none()
            {
                break n;
            }
        };
        let within = |n: Option<Node<'pr>>| in_node(n, me);
        let stmts = |s: &Option<ruby_prism::StatementsNode<'pr>>| {
            s.as_ref()
                .is_some_and(|s| contains(span(&s.location()), me))
        };
        let body_of = |body: Option<Node<'pr>>, mk: Parent<'pr>| -> Parent<'pr> {
            match body {
                Some(b) if contains(span(&b.location()), me) => {
                    if b.as_statements_node().is_some_and(|s| s.body().len() >= 2) {
                        Parent::Stmt
                    } else {
                        mk
                    }
                }
                _ => Parent::Other,
            }
        };
        if let Some(p) = anc.as_program_node() {
            return if p.statements().body().len() >= 2 {
                Parent::Stmt
            } else {
                Parent::Root
            };
        }
        if anc.as_parentheses_node().is_some()
            || anc.as_embedded_statements_node().is_some()
            || anc
                .as_rescue_modifier_node()
                .is_some_and(|r| within(Some(r.expression())))
        {
            return Parent::Stmt;
        }
        if anc.as_rescue_modifier_node().is_some() {
            return Parent::ResbodyModifier;
        }
        if let Some(b) = anc.as_begin_node() {
            let mut r = b.rescue_clause();
            while let Some(rc) = r {
                if contains(span(&rc.location()), me) {
                    return if stmts(&rc.statements()) {
                        Parent::Stmt
                    } else {
                        Parent::Other
                    };
                }
                r = rc.subsequent();
            }
            return Parent::Stmt;
        }
        if let Some(a) = anc.as_and_node() {
            return Parent::And {
                semantic: a.operator_loc().as_slice() == b"and",
                lhs: a.left(),
                is_rhs: within(Some(a.right())),
            };
        }
        if let Some(o) = anc.as_or_node() {
            return Parent::Or {
                semantic: o.operator_loc().as_slice() == b"or",
            };
        }
        if let Some(i) = anc.as_if_node() {
            // `in pattern if guard`: Prism's IfNode is Parser's `if_guard`.
            if j > 0
                && self.stack[j - 1]
                    .as_in_node()
                    .is_some_and(|n| span(&n.pattern().location()) == span(&i.location()))
            {
                return Parent::Other;
            }
            let ternary = i.then_keyword_loc().is_some_and(|l| l.as_slice() == b"?");
            let branch = if within(Some(i.predicate())) {
                Branch::Cond
            } else if stmts(&i.statements()) {
                if multi(&i.statements()) {
                    return Parent::Stmt;
                }
                Branch::Then
            } else {
                if i.subsequent()
                    .and_then(|s| s.as_else_node())
                    .is_some_and(|e| multi(&e.statements()))
                {
                    return Parent::Stmt;
                }
                Branch::Else
            };
            return Parent::If {
                ternary,
                branch,
                cond: i.predicate(),
            };
        }
        if let Some(u) = anc.as_unless_node() {
            let branch = if within(Some(u.predicate())) {
                Branch::Cond
            } else if stmts(&u.statements()) {
                if multi(&u.statements()) {
                    return Parent::Stmt;
                }
                Branch::Then
            } else {
                if u.else_clause().is_some_and(|e| multi(&e.statements())) {
                    return Parent::Stmt;
                }
                Branch::Else
            };
            return Parent::If {
                ternary: false,
                branch,
                cond: u.predicate(),
            };
        }
        let lp = |pred: Node<'pr>, s: Option<ruby_prism::StatementsNode<'pr>>, post: bool| {
            if multi(&s) && stmts(&s) {
                return Parent::Stmt;
            }
            Parent::Loop {
                post,
                cond: within(Some(pred)),
                body: stmts(&s),
            }
        };
        if let Some(w) = anc.as_while_node() {
            return lp(w.predicate(), w.statements(), w.is_begin_modifier());
        }
        if let Some(u) = anc.as_until_node() {
            return lp(u.predicate(), u.statements(), u.is_begin_modifier());
        }
        let case = |pred: Option<Node<'pr>>, els: Option<ruby_prism::ElseNode<'pr>>| {
            if els.is_some_and(|e| multi(&e.statements()) && stmts(&e.statements())) {
                return Parent::Stmt;
            }
            Parent::Case { cond: within(pred) }
        };
        if let Some(c) = anc.as_case_node() {
            return case(c.predicate(), c.else_clause());
        }
        if let Some(c) = anc.as_case_match_node() {
            return case(c.predicate(), c.else_clause());
        }
        let stmts_body = |s: Option<ruby_prism::StatementsNode<'pr>>| {
            body_of(s.map(|s| s.as_node()), Parent::Body { is_body: true })
        };
        if let Some(w) = anc.as_when_node() {
            return stmts_body(w.statements());
        }
        if let Some(w) = anc.as_in_node() {
            return stmts_body(w.statements());
        }
        let body = Parent::Body { is_body: true };
        if let Some(b) = anc.as_block_node() {
            return body_of(b.body(), body);
        }
        if let Some(b) = anc.as_lambda_node() {
            return body_of(b.body(), body);
        }
        if let Some(b) = anc.as_class_node() {
            return body_of(b.body(), body);
        }
        if let Some(b) = anc.as_module_node() {
            return body_of(b.body(), body);
        }
        if let Some(b) = anc.as_singleton_class_node() {
            return body_of(b.body(), body);
        }
        if let Some(d) = anc.as_def_node() {
            return body_of(
                d.body(),
                Parent::Def {
                    endless: d.equal_loc().is_some(),
                },
            );
        }
        if let Some(c) = anc.as_call_node() {
            if j > 0 && self.stack[j - 1].as_match_write_node().is_some() {
                return Parent::Other; // `match_with_lvasgn`
            }
            let mut args: Vec<Node<'pr>> = c
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            if let Some(b) = c.block().filter(|b| b.as_block_argument_node().is_some()) {
                args.push(b);
            }
            let setter = c.equal_loc().is_some();
            let is = |n: &Node<'pr>| span(&n.location()) == me;
            if setter {
                return Parent::Assign {
                    last: args.last().is_some_and(is),
                    idx: j,
                };
            }
            let name = c.name().as_slice();
            if OPERATOR_METHODS
                .split_whitespace()
                .any(|m| m.as_bytes() == name)
            {
                return Parent::Other;
            }
            return Parent::ArgTaking {
                nargs: args.len(),
                first: args.first().is_some_and(is),
                paren_multiline: c.closing_loc().is_some_and(|l| l.as_slice() == b")")
                    && self.multiline(send_range(&c)),
            };
        }
        let arg_taking = |args: Option<ruby_prism::ArgumentsNode<'pr>>,
                          extra: Option<Node<'pr>>,
                          paren: bool,
                          range: (usize, usize)| {
            let mut list: Vec<Node<'pr>> = args
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            list.extend(extra);
            Parent::ArgTaking {
                nargs: list.len(),
                first: list.first().is_some_and(|n| span(&n.location()) == me),
                paren_multiline: paren && self.multiline(range),
            }
        };
        if let Some(y) = anc.as_yield_node() {
            return arg_taking(
                y.arguments(),
                None,
                y.rparen_loc().is_some(),
                span(&y.location()),
            );
        }
        if let Some(s) = anc.as_super_node() {
            let blockarg = s.block().filter(|b| b.as_block_argument_node().is_some());
            let mut end = s.keyword_loc().end() as usize;
            for l in [
                s.rparen_loc().map(|l| l.end() as usize),
                s.arguments().map(|a| a.location().end() as usize),
                blockarg.as_ref().map(|b| b.location().end() as usize),
            ]
            .into_iter()
            .flatten()
            {
                end = end.max(l);
            }
            let start = s.location().start() as usize;
            return arg_taking(
                s.arguments(),
                blockarg,
                s.rparen_loc().is_some(),
                (start, end),
            );
        }
        if let Some(r) = anc.as_return_node() {
            return arg_taking(r.arguments(), None, false, (0, 0));
        }
        if let Some(r) = anc.as_break_node() {
            return arg_taking(r.arguments(), None, false, (0, 0));
        }
        if let Some(r) = anc.as_next_node() {
            return arg_taking(r.arguments(), None, false, (0, 0));
        }
        if let Some(value) = assignment_value(anc) {
            return Parent::Assign {
                last: span(&value.location()) == me,
                idx: j,
            };
        }
        Parent::Other
    }

    fn condition(parent: &Parent<'_>) -> bool {
        match parent {
            Parent::And { semantic, .. } | Parent::Or { semantic } => *semantic,
            Parent::If {
                ternary, branch, ..
            } => !ternary && *branch == Branch::Cond,
            Parent::Loop { cond, .. } | Parent::Case { cond } => *cond,
            _ => false,
        }
    }

    fn statement(&self, parent: &Parent<'_>) -> bool {
        match parent {
            Parent::Stmt => true,
            Parent::Body { is_body } => *is_body,
            Parent::Loop { post, body, .. } => !post && *body,
            Parent::If {
                ternary, branch, ..
            } => !ternary && *branch != Branch::Cond,
            Parent::Case { cond } => !cond,
            Parent::Def { endless } => !endless,
            Parent::Assign { last, idx } => {
                *last
                    && match self.parent_of(*idx) {
                        Parent::Root => true,
                        p => self.statement(&p),
                    }
            }
            _ => false,
        }
    }

    fn command_call_allowed(&self, parent: &Parent<'_>, end: usize) -> bool {
        match parent {
            Parent::Root => true,
            Parent::ArgTaking {
                nargs,
                first,
                paren_multiline,
            } => {
                *nargs == 1 && *first && !paren_multiline && {
                    let rest = &self.src[end..];
                    let ws = rest
                        .iter()
                        .take_while(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n' | 0x0c | 0x0b))
                        .count();
                    rest.get(ws) != Some(&b',')
                }
            }
            p => Self::condition(p) || self.statement(p),
        }
    }

    /// `bad_method?`'s safe navigation receiver, and its range.
    fn safe_nav(recv: &Node<'pr>) -> bool {
        if let Some(c) = recv.as_call_node() {
            return c.is_safe_navigation();
        }
        let Some(p) = recv.as_parentheses_node() else {
            return false;
        };
        let Some(s) = p.body().and_then(|b| b.as_statements_node()) else {
            return false;
        };
        let body: Vec<Node<'pr>> = s.body().iter().collect();
        matches!(body.as_slice(), [one] if one.as_call_node().is_some_and(|c| c.is_safe_navigation() && literal_block(&c).is_none()))
    }

    fn check(&mut self, s: Send<'pr>) {
        if !Self::safe_nav(&s.receiver) {
            return;
        }
        let idx = self.stack.len() - 1;
        let parent = if s.plain {
            self.parent_of(idx)
        } else {
            Parent::Other
        };
        // `require_safe_navigation?`
        if let Parent::And {
            lhs, is_rhs: true, ..
        } = &parent
            && lhs_receiver(lhs).is_some_and(|r| self.same(&r, &s.receiver))
        {
            return;
        }
        if self.cfg.nil_methods.contains(s.name) || s.name == b"+@" || s.name == b"-@" {
            return;
        }
        let mut else_branch = false;
        if let Parent::If { branch, cond, .. } = &parent
            && *branch != Branch::Cond
            && self.same(cond, &s.receiver)
        {
            if *branch == Branch::Then {
                return;
            }
            else_branch = true;
        }
        let begin = s.dot.unwrap_or(s.receiver.location().end() as usize);
        let range = (begin, s.range.1);
        if !self.seen.insert(range) {
            return;
        }
        let edits = (!else_branch).then(|| self.correction(&s, range, &parent));
        let o = offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            range.0,
            range.1,
            edits,
        );
        self.offenses.push(o);
    }

    fn correction(&self, s: &Send<'pr>, range: (usize, usize), parent: &Parent<'pr>) -> Vec<Edit> {
        let brackets = s.name == b"[]" || s.name == b"[]=";
        let mut repl: Vec<u8> = if brackets {
            let mut r = s.name.to_vec();
            r.push(b'(');
            for (i, a) in s.args.iter().enumerate() {
                if i > 0 {
                    r.extend_from_slice(b", ");
                }
                r.extend_from_slice(self.text(*a));
            }
            r.push(b')');
            r
        } else {
            self.text(range).to_vec()
        };
        if !repl.starts_with(b".") {
            repl.insert(0, b'.');
        }
        repl.insert(0, b'&');
        let edit = |begin, end, replacement: Vec<u8>| Edit {
            begin,
            end,
            replacement,
            replacement_json: None,
        };
        let main = edit(range.0, range.1, repl);
        if s.dot.is_none() && !brackets && !self.command_call_allowed(parent, s.range.1) {
            vec![
                edit(s.range.0, s.range.0, b"(".to_vec()),
                main,
                edit(s.range.1, s.range.1, b")".to_vec()),
            ]
        } else {
            vec![main]
        }
    }
}

/// `lhs.receiver`: a call's receiver, or the receiver of a block's call.
fn lhs_receiver<'pr>(lhs: &Node<'pr>) -> Option<Node<'pr>> {
    lhs.as_call_node().and_then(|c| c.receiver())
}

/// The value of a Prism node Parser makes an assignment (`lvasgn`, ...,
/// `masgn`, `op_asgn`, `or_asgn`, `and_asgn`); its last child.
fn assignment_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),*) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node
    );
    None
}

fn arg_spans(
    args: Option<ruby_prism::ArgumentsNode<'_>>,
    block: Option<Node<'_>>,
) -> Vec<(usize, usize)> {
    let mut v: Vec<(usize, usize)> = args
        .map(|a| a.arguments().iter().map(|n| span(&n.location())).collect())
        .unwrap_or_default();
    v.extend(block.map(|b| span(&b.location())));
    v
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let (false, Some(receiver)) = (node.is_safe_navigation(), node.receiver()) {
            let blockarg = node
                .block()
                .filter(|b| b.as_block_argument_node().is_some());
            self.check(Send {
                receiver,
                name: node.name().as_slice(),
                dot: node.call_operator_loc().map(|l| l.start() as usize),
                range: send_range(node),
                args: arg_spans(node.arguments(), blockarg),
                plain: literal_block(node).is_none(),
            });
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.op_call(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.call_operator_loc(),
            node.message_loc(),
            &node.location(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.op_call(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.call_operator_loc(),
            node.message_loc(),
            &node.location(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.op_call(
            node.is_safe_navigation(),
            node.receiver(),
            node.read_name().as_slice(),
            node.call_operator_loc(),
            node.message_loc(),
            &node.location(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.op_call(
            node.is_safe_navigation(),
            Some(node.receiver()),
            node.name().as_slice(),
            Some(node.call_operator_loc()),
            Some(node.message_loc()),
            &node.location(),
        );
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.op_index(
            node.is_safe_navigation(),
            node.receiver(),
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
            node.closing_loc(),
        );
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.op_index(
            node.is_safe_navigation(),
            node.receiver(),
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
            node.closing_loc(),
        );
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.op_index(
            node.is_safe_navigation(),
            node.receiver(),
            b"[]",
            node.arguments(),
            node.block().map(|b| b.as_node()),
            node.closing_loc(),
        );
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.op_index(
            node.is_safe_navigation(),
            Some(node.receiver()),
            b"[]=",
            node.arguments(),
            node.block().map(|b| b.as_node()),
            node.closing_loc(),
        );
        ruby_prism::visit_index_target_node(self, node);
    }
}

impl<'pr> Walker<'_, 'pr> {
    /// The `recv.name` send inside an operator assignment or a target.
    fn op_call(
        &mut self,
        safe: bool,
        receiver: Option<Node<'pr>>,
        name: &'pr [u8],
        dot: Option<Location<'pr>>,
        message: Option<Location<'pr>>,
        whole: &Location<'pr>,
    ) {
        let (Some(receiver), false) = (receiver, safe) else {
            return;
        };
        let end = message.map_or(whole.end() as usize, |m| m.end() as usize);
        self.check(Send {
            range: (receiver.location().start() as usize, end),
            receiver,
            name,
            dot: dot.map(|l| l.start() as usize),
            args: vec![],
            plain: false,
        });
    }

    /// The `recv[args]` send inside an index operator assignment or target.
    fn op_index(
        &mut self,
        safe: bool,
        receiver: Option<Node<'pr>>,
        name: &'pr [u8],
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<Node<'pr>>,
        closing: Location<'pr>,
    ) {
        let (Some(receiver), false) = (receiver, safe) else {
            return;
        };
        self.check(Send {
            range: (receiver.location().start() as usize, closing.end() as usize),
            receiver,
            name,
            dot: None,
            args: arg_spans(args, block),
            plain: false,
        });
    }
}
