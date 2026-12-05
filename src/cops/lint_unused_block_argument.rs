//! `Lint/UnusedBlockArgument`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and, after leaving each
//! scope (`UnusedArgument#after_leaving_scope`), checks the scope's
//! variables in declaration order. A variable is flagged when it is a block
//! argument (`argument?` and its scope is a `block`: never a `numblock` or
//! `itblock`), the block is not empty under `IgnoreEmptyBlocks`, it is not a
//! keyword argument under `AllowUnusedKeywordArguments`, it is not an
//! explicit block local (`|a; b|`) that is assigned, its name does not start
//! with `_`, and it has no reference (explicit, or implicit through a bare
//! `binding`).
//!
//! Parser-vs-Prism mapping: all of it lives in the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST (see `mixins/variable_force.rs`).
//! What this file relies on:
//!
//! * the scope node is `(block send args body)` for a `BlockNode` on a
//!   `CallNode`/`SuperNode`/`ForwardingSuperNode`, and for a `LambdaNode`
//!   (`->` is `(send nil :lambda)`: RuboCop's builder does not
//!   `emit_lambda`); `_1` and (Ruby 3.4+) `it` blocks are
//!   `numblock`/`itblock`, which `block_argument?` rejects;
//! * `lambda?` is `send_node.method?(:lambda)`: the block's call is a
//!   `send`/`csend` named `lambda` (so `-> {}`, `lambda {}` and
//!   `x.lambda {}`); `define_method_call?` destructures the call
//!   (`_, method, = *call`), true only for a `send`/`csend` named
//!   `define_method` (a `super`'s second child is a node, never the
//!   symbol);
//! * `empty_block?` is a `nil` body slot (no Prism body);
//! * parameters: `RequiredParameterNode` = `arg`, `OptionalParameterNode` =
//!   `optarg`, `RestParameterNode` (and `SplatNode` in a destructuring
//!   `MultiTargetNode`) = `restarg`, `RequiredKeywordParameterNode` /
//!   `OptionalKeywordParameterNode` = `kwarg` / `kwoptarg` (`loc.name`
//!   without the colon), `KeywordRestParameterNode` = `kwrestarg`,
//!   `BlockParameterNode` = `blockarg`, `BlockLocalVariableNode` =
//!   `shadowarg`; the offense is at `loc.name`;
//! * `UnusedArgCorrector`: nothing for `kwarg`/`kwoptarg` (an empty
//!   corrector, so not correctable); for a `blockarg`, `remove` of its range
//!   widened left over spaces/tabs, then newlines
//!   (`range_with_surrounding_space(side: :left)`), then commas
//!   (`range_with_surrounding_comma(range, :left)`), walked on Parser's
//!   buffer (a raw CRLF counts as one newline); otherwise `replace` of
//!   `loc.name` with `_` plus the node's source without its leading `*`s
//!   (`node_parts[0]` for an `optarg`), which keeps upstream's `_ a` for
//!   `* a`.
//!
//! Known gap (as in `Lint/UselessAssignment`): upstream's VariableForce cops
//! share one force, so a hook error in one of them stops the others for the
//! rest of the file. This cop raises none itself; only a
//! `Lint/UselessAssignment` error, with both cops enabled, would cut this
//! cop's offenses short upstream.

use super::mixins::variable_force::{Hooks, NodeId, ScopeId, Tree, Type, VarId, VariableForce};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/UnusedBlockArgument";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnusedBlockArgument),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), \
            IgnoreEmptyBlocks/AllowUnusedKeywordArguments variants, edge \
            files (2.7/3.4, lambdas, define_method, block locals, \
            destructuring, binding, CRLF, Shift_JIS), autocorrect -a/-A on \
            rails/mastodon/discourse and -A on the spec corpus; on the shared \
            VariableForce (mixins/variable_force.rs)",
};

pub struct UnusedBlockArgument;

pub struct Cfg {
    ignore_empty_blocks: bool,
    allow_unused_keyword_arguments: bool,
}

impl super::NativeCop for UnusedBlockArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        Ok(Box::new(Cfg {
            ignore_empty_blocks: truthy("IgnoreEmptyBlocks"),
            allow_unused_keyword_arguments: truthy("AllowUnusedKeywordArguments"),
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
        if self.allowed_block(vf, v)
            || (vf.keyword_argument(v) && self.cfg.allow_unused_keyword_arguments)
            || (vf.explicit_block_local_variable(v) && !vf.variables[v].assignments.is_empty())
        {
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
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }

    /// `allowed_block?`.
    fn allowed_block(&self, vf: &VariableForce<'_, 'pr>, v: VarId) -> bool {
        if !vf.block_argument(v) {
            return true;
        }
        let block = vf.scopes[vf.variables[v].scope].node;
        // `empty_block?`: `_send, _args, body = *node; body.nil?`.
        self.cfg.ignore_empty_blocks && self.tree.child_node(block, 2).is_none()
    }

    fn message(&self, vf: &VariableForce<'_, 'pr>, v: VarId) -> String {
        let name = self.file.source.decode_bytes(vf.variables[v].name);
        if vf.explicit_block_local_variable(v) {
            return format!("Unused block local variable - `{name}`.");
        }
        let message = format!("Unused block argument - `{name}`.");
        let scope = &vf.scopes[vf.variables[v].scope];
        let all_arguments: Vec<VarId> = scope
            .variables
            .iter()
            .copied()
            .filter(|&a| vf.block_argument(a))
            .collect();
        let none_referenced = all_arguments.iter().all(|&a| !vf.variable_referenced(a));
        let underscore = format!(
            "If it's necessary, use `_` or `_{name}` as an argument name to indicate that it \
             won't be used."
        );
        let call = self.tree.child_node(scope.node, 0);
        let augmentation = if call.is_some_and(|c| self.send_named(c, b"lambda")) {
            if none_referenced {
                format!(
                    "{underscore} Also consider using a proc without arguments instead of a \
                     lambda if you want it to accept any arguments but don't care about them."
                )
            } else {
                underscore
            }
        } else if none_referenced && !call.is_some_and(|c| self.send_named(c, b"define_method")) {
            if all_arguments.len() > 1 {
                "You can omit all the arguments if you don't care about them.".to_string()
            } else {
                "You can omit the argument if you don't care about it.".to_string()
            }
        } else {
            underscore
        };
        format!("{message} {augmentation}")
    }

    /// A `send`/`csend` with this method name (`method?(name)`, or the
    /// second child of `*call` being the name).
    fn send_named(&self, n: NodeId, name: &[u8]) -> bool {
        let t = self.tree;
        matches!(t.ty(n), Type::Send | Type::Csend) && t.nodes[n].name == name
    }

    /// `UnusedArgCorrector.correct`.
    fn autocorrect(&self, decl: NodeId) -> Option<Vec<Edit>> {
        let t = self.tree;
        let src = &self.file.source;
        let (b, e) = t.range(decl);
        match t.ty(decl) {
            Type::Kwarg | Type::Kwoptarg => None,
            Type::Blockarg => {
                let raw = &src.raw[..];
                let mut begin = b;
                // `range_with_surrounding_space(side: :left)`: spaces and
                // tabs, then newlines (a CRLF is one buffer newline).
                while begin > 0 && matches!(raw[begin - 1], b' ' | b'\t') {
                    begin -= 1;
                }
                while begin > 0 && raw[begin - 1] == b'\n' {
                    begin -= 1;
                    if begin > 0 && raw[begin - 1] == b'\r' {
                        begin -= 1;
                    }
                }
                // `range_with_surrounding_comma(range, :left)`.
                while begin > 0 && raw[begin - 1] == b',' {
                    begin -= 1;
                }
                Some(vec![Edit {
                    begin,
                    end: e,
                    replacement: Vec::new(),
                    replacement_json: None,
                }])
            }
            ty => {
                let (nb, ne) = t.nodes[decl].name_loc.unwrap_or((b, e));
                let mut replacement = b"_".to_vec();
                if ty == Type::Optarg {
                    src.buffer_bytes(nb, ne, &mut replacement);
                } else {
                    let mut text = Vec::new();
                    src.buffer_bytes(b, e, &mut text);
                    let stars = text.iter().take_while(|&&c| c == b'*').count();
                    replacement.extend_from_slice(&text[stars..]);
                }
                Some(vec![Edit {
                    begin: nb,
                    end: ne,
                    replacement,
                    replacement_json: None,
                }])
            }
        }
    }
}
