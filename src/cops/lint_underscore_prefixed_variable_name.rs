//! `Lint/UnderscorePrefixedVariableName`, on the shared VariableForce
//! (`mixins/variable_force.rs`).
//!
//! Upstream (rubocop 1.92.3) joins VariableForce and, after leaving each
//! scope, checks every variable of the scope in declaration order: a
//! variable whose name starts with `_` (`should_be_unused?`) that has at
//! least one explicit reference (an `lvar`, or an operator assignment; not
//! the implicit references of a bare `super` or a `binding` call) is an
//! offense, unless `AllowKeywordBlockArguments` is set and it is a keyword
//! argument (`kwarg`/`kwoptarg`) of a `block` (not `numblock`/`itblock`,
//! which have no declared arguments anyway). The offense covers the
//! declaration node's `loc.name`, or, for a regexp named capture
//! (`match_with_lvasgn`), the whole regexp literal. No autocorrect.
//!
//! Parser -> Prism mapping: the force works on the Parser-shaped arena that
//! `Tree::for_file` builds from Prism (see the mixin's module docs). The
//! declaration nodes this cop locates are:
//!
//! * `lvasgn` (`LocalVariableWriteNode`, `LocalVariableTargetNode` in a
//!   multiple assignment / `for` index / `rescue => _e`, and the `lvasgn`
//!   left-hand side of an operator assignment `_a += 1`): `loc.name` is the
//!   variable name.
//! * Arguments (`arg`, `optarg`, `restarg`, `kwarg`, `kwoptarg`,
//!   `kwrestarg`, `blockarg`, `shadowarg` from Prism's parameter nodes):
//!   `loc.name` is the name without sigils or the `:` of a keyword.
//! * `match_var` (`LocalVariableTargetNode` in a pattern, including `=> _a`
//!   and `{_a:}` shorthand): `loc.name`.
//! * `match_with_lvasgn` (`/(?<_a>.)/ =~ x`, Prism's `MatchWriteNode`): its
//!   first child, the regexp.
//!
//! The arena records `loc.name` as `name_loc` (byte offsets into the source
//! Prism parsed), so ranges come straight from it.

use super::mixins::variable_force::{Hooks, ScopeId, Type, VarId, VariableForce};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Lint/UnderscorePrefixedVariableName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnderscorePrefixedVariableName),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), \
            AllowKeywordBlockArguments: true on the default repos, the 7 other \
            VariableForce cops' spec snippets at Ruby 2.7 and 3.4, edge files \
            (2.7/3.4, both option values: all argument kinds, masgn, named \
            captures, implicit super/binding references, pattern variables, \
            CRLF, Shift_JIS); on the shared VariableForce \
            (mixins/variable_force.rs). No autocorrect upstream",
};

const MSG: &str = "Do not use prefix `_` for a variable that is used.";

pub struct UnderscorePrefixedVariableName;

pub struct Cfg {
    allow_keyword_block_arguments: bool,
}

impl super::NativeCop for UnderscorePrefixedVariableName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allow_keyword_block_arguments: cop_config
                .get("AllowKeywordBlockArguments")
                .is_some_and(|v| v.truthy()),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let tree = file.variable_force_tree();
        let mut checker = Checker {
            cfg: self,
            offenses: Vec::new(),
        };
        VariableForce::run_joined(&tree, &mut checker, COP_NAME, file);
        checker.offenses
    }
}

struct Checker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Hooks<'pr> for Checker<'_> {
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        for &v in &vf.scopes[scope].variables {
            self.check_variable(vf, v);
        }
    }
}

impl Checker<'_> {
    fn check_variable(&mut self, vf: &VariableForce<'_, '_>, v: VarId) {
        if !vf.should_be_unused(v) {
            return;
        }
        let var = &vf.variables[v];
        if !var.references.iter().any(|r| vf.reference_explicit(r)) {
            return;
        }
        if self.allowed_keyword_block_argument(vf, v) {
            return;
        }
        let t = vf.tree;
        let node = var.declaration_node;
        let (begin, end) = if t.ty(node) == Type::MatchWithLvasgn {
            match t.child_node(node, 0) {
                Some(re) => t.range(re),
                None => return,
            }
        } else {
            match t.nodes[node].name_loc {
                Some(loc) => loc,
                None => return,
            }
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    fn allowed_keyword_block_argument(&self, vf: &VariableForce<'_, '_>, v: VarId) -> bool {
        vf.block_argument(v) && vf.keyword_argument(v) && self.cfg.allow_keyword_block_arguments
    }
}
