//! `Lint/UnusedMethodArgument`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and includes
//! `UnusedArgument`: after leaving each scope it walks the scope's variables
//! (`scope.variables.each_value`, declaration order, the last declaration
//! of a name) and flags a method argument (an argument declared in a
//! `def`/`defs` scope) that is never referenced, unless its name starts with
//! `_`, it is a keyword argument under `AllowUnusedKeywordArguments`, the
//! method body is empty (`IgnoreEmptyMethods`) or a bare `raise <allowed
//! exception>` / `fail ...` (`IgnoreNotImplementedMethods`), or it is a
//! block argument and the body yields. References include the implicit
//! ones the force records for `super` without arguments and `binding`.
//!
//! Parser-vs-Prism mapping: the force's [`Tree`] (see
//! `mixins/variable_force.rs`) is a Parser-shaped mirror of Prism's AST.
//! What this file relies on:
//!
//! * argument declarations: `arg` (RequiredParameterNode, or one inside a
//!   destructuring MultiTargetNode), `optarg`, `restarg` (also a SplatNode
//!   in a destructuring parameter), `kwarg`, `kwoptarg`, `kwrestarg`,
//!   `blockarg`; anonymous `*`, `**`, `&` and `...` declare nothing. The
//!   offense is the declaration's `loc.name` (a keyword's name without its
//!   colon).
//! * `scope.node.body` is the `def`'s third / the `defs`'s fourth child: a
//!   Prism body of one statement is that statement, several are a `begin`,
//!   none is `nil`, a `rescue`/`ensure` body is a `rescue`/`ensure` node.
//! * `not_implemented?` matches a body that is a Parser `send` (a Prism
//!   CallNode without a literal block) with no receiver named `raise` whose
//!   first Parser argument (Prism's first argument, else its block-pass) is
//!   a constant (ConstantReadNode / ConstantPathNode) whose `const_name` is
//!   listed, or named `fail`. `const_name` joins the path with `::`, drops a
//!   leading `::` (cbase) and turns a non-constant namespace into an empty
//!   name (`foo::Bar` is `"::Bar"`), as rubocop-ast's does.
//! * `block_argument_with_yield?`: the body is, or contains anywhere
//!   (nested blocks and `def`s included), a `yield` (Prism's YieldNode).
//!
//! Autocorrection (`UnusedArgCorrector`): nothing for `kwarg`/`kwoptarg`
//! (an empty corrector: the offense is not correctable); `remove` of a
//! `blockarg` with the spaces, tabs and newlines on its left and then any
//! commas left of those (Parser's buffer, so a CRLF counts as one newline);
//! `replace` of `loc.name` with `_` plus the name (`optarg`) or plus the
//! declaration's source without its leading `*`s (others, so `* a` becomes
//! `* _ a`, as upstream does). Names reach messages and replacements
//! transcoded to UTF-8, as Parser's symbols and buffer are.
//!
//! Known gap (shared with the other VariableForce cops): upstream's joined
//! cops share one force, so `Lint/UselessAssignment`'s `HookError` (a
//! `for` with a nested `mlhs`) also stops this cop for the rest of the
//! file; here it does not.

use super::mixins::variable_force::{Hooks, NodeId, ScopeId, Tree, Type, VarId, VariableForce};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::Node;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/UnusedMethodArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnusedMethodArgument),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), every option \
            (AllowUnusedKeywordArguments, IgnoreEmptyMethods, \
            IgnoreNotImplementedMethods, NotImplementedExceptions), edge files \
            (2.7/3.4, CRLF, Shift_JIS), autocorrect -a/-A on rails/mastodon/\
            discourse and the spec corpus; on the shared VariableForce \
            (mixins/variable_force.rs). Gap: Lint/UselessAssignment's \
            HookError does not stop this cop",
};

pub struct UnusedMethodArgument;

pub struct Cfg {
    allow_unused_keyword_arguments: bool,
    ignore_empty_methods: bool,
    ignore_not_implemented_methods: bool,
    /// `Array(cop_config.fetch('NotImplementedExceptions', []))`: only
    /// strings can equal a `const_name`.
    not_implemented_exceptions: Vec<String>,
}

impl super::NativeCop for UnusedMethodArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        let not_implemented_exceptions = cop_config
            .get("NotImplementedExceptions")
            .map(|v| {
                v.to_array()
                    .into_iter()
                    .filter_map(|v| match v {
                        Value::Str(s) => Some(s),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        Ok(Box::new(Cfg {
            allow_unused_keyword_arguments: truthy("AllowUnusedKeywordArguments"),
            ignore_empty_methods: truthy("IgnoreEmptyMethods"),
            ignore_not_implemented_methods: truthy("IgnoreNotImplementedMethods"),
            not_implemented_exceptions,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let tree = Tree::for_file(file);
        let mut checker = Checker {
            cfg: self,
            file,
            tree: &tree,
            offenses: Vec::new(),
            locations: HashSet::new(),
        };
        VariableForce::run(&tree, &mut checker);
        checker.offenses
    }
}

struct Checker<'t, 'f, 'pr> {
    cfg: &'t Cfg,
    file: &'t super::FileContext<'f>,
    tree: &'t Tree<'pr>,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    locations: HashSet<(usize, usize)>,
}

impl<'pr> Hooks<'pr> for Checker<'_, '_, 'pr> {
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        for &v in &vf.scopes[scope].variables {
            self.check_argument(vf, v);
        }
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn check_argument(&mut self, vf: &VariableForce<'_, 'pr>, v: VarId) {
        if !vf.method_argument(v) {
            return;
        }
        if vf.keyword_argument(v) && self.cfg.allow_unused_keyword_arguments {
            return;
        }
        let body = vf.scope_body_node(vf.variables[v].scope);
        if self.ignored_method(body) || self.block_argument_with_yield(vf, v, body) {
            return;
        }
        // `UnusedArgument#check_argument`.
        if vf.should_be_unused(v) || vf.variable_referenced(v) {
            return;
        }
        let t = self.tree;
        let decl = vf.variables[v].declaration_node;
        let range = t.nodes[decl].name_loc.unwrap_or(t.range(decl));
        if !self.locations.insert(range) {
            return;
        }
        let message = self.message(vf, v);
        let edits = self.autocorrect(decl);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message,
            begin: range.0,
            end: range.1,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }

    fn ignored_method(&self, body: Option<NodeId>) -> bool {
        (self.cfg.ignore_empty_methods && body.is_none())
            || (self.cfg.ignore_not_implemented_methods
                && body.is_some_and(|b| self.not_implemented(b)))
    }

    /// `{(send nil? :raise #allowed_exception_class? ...) (send nil? :fail ...)}`.
    fn not_implemented(&self, body: NodeId) -> bool {
        let t = self.tree;
        if t.ty(body) != Type::Send {
            return false;
        }
        let Some(call) = t.nodes[body].prism.as_ref().and_then(|n| n.as_call_node()) else {
            return false;
        };
        if call.receiver().is_some() {
            return false;
        }
        match call.name().as_slice() {
            b"fail" => true,
            b"raise" => {
                let first = call.arguments().and_then(|a| a.arguments().iter().next());
                first.is_some_and(|f| self.allowed_exception_class(&f))
            }
            _ => false,
        }
    }

    fn allowed_exception_class(&self, node: &Node<'pr>) -> bool {
        let Some(name) = self.const_name(node) else {
            return false;
        };
        self.cfg.not_implemented_exceptions.contains(&name)
    }

    /// rubocop-ast's `const_name`, `None` for a non-`const` node.
    fn const_name(&self, node: &Node<'pr>) -> Option<String> {
        let decode = |b: &[u8]| self.file.source.decode_bytes(b).into_owned();
        if let Some(c) = node.as_constant_read_node() {
            return Some(decode(c.name().as_slice()));
        }
        let p = node.as_constant_path_node()?;
        let short = decode(p.name()?.as_slice());
        Some(match p.parent() {
            None => short,
            Some(ns) => format!("{}::{}", self.const_name(&ns).unwrap_or_default(), short),
        })
    }

    fn block_argument_with_yield(
        &self,
        vf: &VariableForce<'_, 'pr>,
        v: VarId,
        body: Option<NodeId>,
    ) -> bool {
        let t = self.tree;
        if t.ty(vf.variables[v].declaration_node) != Type::Blockarg {
            return false;
        }
        let Some(body) = body else {
            return false;
        };
        t.ty(body) == Type::Yield || t.descendants(body).iter().any(|&d| t.ty(d) == Type::Yield)
    }

    fn message(&self, vf: &VariableForce<'_, 'pr>, v: VarId) -> String {
        let source = self.file.source;
        let name = source.decode_bytes(vf.variables[v].name);
        let mut message = format!("Unused method argument - `{name}`.");
        if !vf.keyword_argument(v) {
            message.push_str(&format!(
                " If it's necessary, use `_` or `_{name}` as an argument name to indicate \
                 that it won't be used. If it's unnecessary, remove it."
            ));
        }
        let scope = &vf.scopes[vf.variables[v].scope];
        let none_referenced = scope
            .variables
            .iter()
            .filter(|&&a| vf.method_argument(a))
            .all(|&a| !vf.variable_referenced(a));
        if none_referenced {
            let scope_name = source.decode_bytes(self.tree.nodes[scope.node].name);
            message.push_str(&format!(
                " You can also write as `{scope_name}(*)` if you want the method to accept any \
                 arguments but don't care about them."
            ));
        }
        message
    }

    /// `UnusedArgCorrector.correct`, as edits (it only calls `replace` and
    /// `remove`).
    fn autocorrect(&self, decl: NodeId) -> Vec<Edit> {
        let t = self.tree;
        let source = self.file.source;
        let ty = t.ty(decl);
        if matches!(ty, Type::Kwarg | Type::Kwoptarg) {
            return Vec::new();
        }
        if ty == Type::Blockarg {
            let (b, e) = t.range(decl);
            return vec![Edit {
                begin: self.space_and_comma_left(b),
                end: e,
                replacement: Vec::new(),
                replacement_json: None,
            }];
        }
        let mut replacement = vec![b'_'];
        if ty == Type::Optarg {
            replacement.extend_from_slice(source.decode_bytes(t.nodes[decl].name).as_bytes());
        } else {
            // `node.source.gsub(/\A\*+/, '')`.
            let (b, e) = t.range(decl);
            let mut src = Vec::new();
            source.buffer_bytes(b, e, &mut src);
            let stars = src.iter().take_while(|&&c| c == b'*').count();
            replacement.extend_from_slice(&src[stars..]);
        }
        let (b, e) = t.nodes[decl].name_loc.unwrap_or(t.range(decl));
        vec![Edit {
            begin: b,
            end: e,
            replacement,
            replacement_json: None,
        }]
    }

    /// The begin of `range_with_surrounding_comma(range_with_surrounding_space(
    /// range, side: :left), :left)`: spaces and tabs, then newlines (a CRLF
    /// is one newline in Parser's buffer), then commas.
    fn space_and_comma_left(&self, mut b: usize) -> usize {
        let src = &self.file.source.raw;
        while b > 0 && matches!(src[b - 1], b' ' | b'\t') {
            b -= 1;
        }
        while b > 0 && src[b - 1] == b'\n' {
            b -= 1;
            if b > 0 && src[b - 1] == b'\r' {
                b -= 1;
            }
        }
        while b > 0 && src[b - 1] == b',' {
            b -= 1;
        }
        b
    }
}
