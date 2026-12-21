//! `Gemspec/RequiredRubyVersion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3):
//!
//! * `on_new_investigation` adds the global offense `` `required_ruby_version`
//!   should be specified. `` unless the AST holds a Parser
//!   `(send _ :required_ruby_version= _)`: a non-safe-navigation send with
//!   exactly one argument. `spec&.required_ruby_version = ...` (a `csend`)
//!   does not count, so such a file gets the global offense.
//! * `on_send` (no `csend` alias) for every `required_ruby_version=` send
//!   takes its first argument `version_def`. With no argument (a
//!   multiple-assignment, `for` or `rescue =>` target) `dynamic_version?(nil)`
//!   raises `NoMethodError` (rescued by `Commissioner`), reproduced with
//!   [`super::FileContext::cop_error`]. It skips a "dynamic" `version_def`: a
//!   receiverless Parser `send`, a variable (`lvar`/`ivar`/`cvar`/`gvar`), or
//!   anything with a `send` or variable descendant. Otherwise it extracts a
//!   version from `(str _)` (its digits), `(array (str _) (str _))` or
//!   `Gem::Requirement.new(str+)` (the first string matching `/[>=]/`): the
//!   first two digits joined by `.` (so `>= 2.10` gives `2.1`). Unless that
//!   equals `target_ruby_version.to_s` (the configured `TargetRubyVersion`,
//!   or whatever `TargetRuby` detected: for a gem, usually its own gemspec's
//!   `required_ruby_version`) it reports `version_def` with the not-equal
//!   message. Severity is the department default (`warning` comes from
//!   `default.yml`, applied by the runner); there is no autocorrect.
//!
//! Parser shapes over Prism (RuboCop's builder does not emit `index` or
//! `lambda` nodes, so `a[1]` is a `send` and `-> {}` is a block on
//! `(send nil :lambda)`):
//!
//! * Parser `send`s are non-safe-navigation `CallNode`s (minus the `- 1`
//!   that parser_whitequark folds into a numeric literal, and the `=~` of a
//!   `MatchWriteNode`, which is `match_with_lvasgn`), the implicit sends of
//!   `Call*WriteNode`/`Index*WriteNode`, `CallTargetNode`/`IndexTargetNode`,
//!   and `LambdaNode`. A call with a literal block is a Parser `block` whose
//!   child `send` is a descendant, so as `version_def` it is dynamic.
//! * Variables are the variable read nodes (`it` is a send or an `lvar`,
//!   dynamic either way); `$1`/`$&` are `nth_ref`/`back_ref`, not `gvar`.
//! * Whether a literal is a Parser `str` (not a `dstr` of several lines)
//!   comes from [`super::util::ParserEq`]; `__FILE__` is a `str` holding the
//!   path.

use super::nodes::Kind;
use super::util::{ParserEq, literal_block, offense, signed_numeric};
use crate::config::value::ruby_float_to_s;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Gemspec/RequiredRubyVersion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequiredRubyVersion),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), no autocorrect upstream; \
            fixtures (offenses + error lines, TargetRubyVersion 2.7/3.4, parser_whitequark/parser_prism) for \
            str/array/%w/Gem::Requirement.new (str+, ::Gem, array arg, .freeze, no args, splat, dstr), \
            >=/~>/</>/!=/bare/blank/2.10, dstr/xstr/sym/heredoc/escapes/line continuation, consts/cbase/ivar/gvar/cvar/nth_ref, \
            csend, masgn/for/rescue targets (NoMethodError), _1/it blocks, directives, CRLF, latin1/invalid UTF-8, \
            missing/empty/comment-only/syntax-error files; TargetRuby detection from .rubocop.yml vs gemspec \
            (str/array/~>/Gem::Requirement/.freeze/unsatisfiable/unparsable/several/subdir), .ruby-version, \
            .tool-versions, mise.toml, Gemfile.lock RUBY VERSION, default",
};

const MISSING_MSG: &str = "`required_ruby_version` should be specified.";

pub struct RequiredRubyVersion;

struct Cfg;

impl super::NativeCop for RequiredRubyVersion {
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
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut w = Walker {
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: false,
                numblock: true,
            },
            path: file.path.as_os_str().as_bytes(),
            whitequark,
            target: ruby_float_to_s(file.config.target_ruby_version()),
            found: false,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::CallTargetNode]) {
            let node = nodes.node(id);
            if let Some(c) = node.as_call_node() {
                w.on_call(&c);
            } else if let Some(t) = node.as_call_target_node() {
                w.on_call_target(&t);
            }
        }
        if !w.found {
            w.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MISSING_MSG.to_string(),
                global: true,
                ..Default::default()
            });
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    eq: ParserEq<'a>,
    path: &'a [u8],
    whitequark: bool,
    target: String,
    /// The AST holds `(send _ :required_ruby_version= _)`.
    found: bool,
    offenses: Vec<Offense>,
}

/// Parser's arguments of a `send`: Prism's plus a `&blk`.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    super::util::parser_args(call.arguments(), call.block())
}

impl<'a> Walker<'a, '_> {
    /// `on_send` for a `required_ruby_version=` send whose first Parser
    /// argument is `arg` (`None`: no argument, upstream raises).
    fn on_send(&mut self, send_start: usize, arg: Option<Node<'_>>) {
        let Some(version_def) = arg else {
            let (line, column) = self.file.source.line_index().line_col(send_start);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `send_type?' for nil".into(),
            });
            return;
        };
        if self.dynamic_version(&version_def) {
            return;
        }
        let version = self.extract_ruby_version(&version_def);
        if version.as_deref() == Some(self.target.as_str()) {
            return;
        }
        let loc = version_def.location();
        let msg = format!(
            "`required_ruby_version` and `TargetRubyVersion` ({}, which may be specified in .rubocop.yml) should be equal.",
            self.target
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            msg,
            loc.start() as usize,
            loc.end() as usize,
            None,
        ));
    }

    /// Whether the call is a Parser `send` (not `csend`, not a folded
    /// `- 1` literal).
    fn is_send(&self, call: &CallNode<'_>) -> bool {
        !call.is_safe_navigation() && !(self.whitequark && signed_numeric(call).is_some())
    }

    /// `dynamic_version?`.
    fn dynamic_version(&self, node: &Node<'_>) -> bool {
        if is_variable(node) {
            return true;
        }
        if let Some(call) = node.as_call_node()
            && self.is_send(&call)
            // A receiverless `send`, or a `block` whose `send` is a descendant.
            && (call.receiver().is_none() || literal_block(&call).is_some())
        {
            return true;
        }
        if node.as_lambda_node().is_some() {
            return true;
        }
        let mut d = Descendants {
            whitequark: self.whitequark,
            found: false,
        };
        d.visit_children(node);
        d.found
    }

    /// The `str` content when `node` is a Parser `str`.
    fn str_content(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return Some(self.path.to_vec());
        }
        let s = node.as_string_node()?;
        self.eq
            .sexp(node)
            .starts_with(b"(str ")
            .then(|| s.unescaped().to_vec())
    }

    /// `extract_ruby_version(defined_ruby_version(node))`.
    fn extract_ruby_version(&self, node: &Node<'_>) -> Option<String> {
        let content = if let Some(c) = self.str_content(node) {
            c
        } else if let Some(arr) = node.as_array_node() {
            let elems: Vec<Node<'_>> = arr.elements().iter().collect();
            if elems.len() != 2 {
                return None;
            }
            let strs = elems
                .iter()
                .map(|e| self.str_content(e))
                .collect::<Option<Vec<_>>>()?;
            strs.into_iter().find(|s| has_gt_or_eq(s))?
        } else {
            let call = node.as_call_node()?;
            if !self.is_send(&call)
                || literal_block(&call).is_some()
                || call.name().as_slice() != b"new"
                || !call.receiver().is_some_and(|r| is_gem_requirement(&r))
            {
                return None;
            }
            let args = parser_args(&call);
            if args.is_empty() {
                return None;
            }
            let strs = args
                .iter()
                .map(|e| self.str_content(e))
                .collect::<Option<Vec<_>>>()?;
            strs.into_iter().find(|s| has_gt_or_eq(s))?
        };
        let digits: Vec<String> = content
            .iter()
            .filter(|b| b.is_ascii_digit())
            .take(2)
            .map(|&b| (b as char).to_string())
            .collect();
        Some(digits.join("."))
    }
}

fn has_gt_or_eq(s: &[u8]) -> bool {
    s.iter().any(|&b| b == b'>' || b == b'=')
}

/// `(const (const nil? :Gem) :Requirement)`.
fn is_gem_requirement(node: &Node<'_>) -> bool {
    let Some(p) = node.as_constant_path_node() else {
        return false;
    };
    p.name().is_some_and(|n| n.as_slice() == b"Requirement")
        && p.parent().is_some_and(|g| {
            g.as_constant_read_node()
                .is_some_and(|c| c.name().as_slice() == b"Gem")
        })
}

/// `Node#variable?`: `lvar`, `ivar`, `cvar`, `gvar` (and `it`, which is an
/// `lvar` or a `send`).
fn is_variable(node: &Node<'_>) -> bool {
    node.as_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
}

/// Finds a Parser `send` or variable below a node
/// (`each_descendant(:send, *VARIABLES).any?`).
struct Descendants {
    whitequark: bool,
    found: bool,
}

impl Descendants {
    fn visit_children(&mut self, node: &Node<'_>) {
        // Visit the node's children only: the node itself is no descendant.
        struct Kids<'d> {
            d: &'d mut Descendants,
            root: bool,
        }
        impl<'pr> Visit<'pr> for Kids<'_> {
            fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
                if !self.root {
                    self.d.check(&node);
                }
                self.root = false;
            }
            fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
                if !self.root {
                    self.d.check(&node);
                }
                self.root = false;
            }
            fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
                // `match_with_lvasgn`: its `=~` is no `send`.
                let call = node.call();
                if let Some(r) = call.receiver() {
                    self.visit(&r);
                }
                if let Some(a) = call.arguments() {
                    self.visit_arguments_node(&a);
                }
            }
        }
        let mut k = Kids {
            d: self,
            root: true,
        };
        k.visit(node);
    }

    fn check(&mut self, node: &Node<'_>) {
        if self.found {
            return;
        }
        let send = if let Some(c) = node.as_call_node() {
            !c.is_safe_navigation() && !(self.whitequark && signed_numeric(&c).is_some())
        } else if let Some(n) = node.as_call_operator_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_call_and_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_call_or_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_index_operator_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_index_and_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_index_or_write_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_call_target_node() {
            !n.is_safe_navigation()
        } else if let Some(n) = node.as_index_target_node() {
            !n.is_safe_navigation()
        } else {
            node.as_lambda_node().is_some()
        };
        self.found = send || is_variable(node);
    }
}

impl Walker<'_, '_> {
    fn on_call(&mut self, node: &CallNode<'_>) {
        if !node.is_safe_navigation() && node.name().as_slice() == b"required_ruby_version=" {
            let args = parser_args(node);
            if args.len() == 1 {
                self.found = true;
            }
            self.on_send(node.location().start() as usize, args.into_iter().next());
        }
    }

    fn on_call_target(&mut self, node: &ruby_prism::CallTargetNode<'_>) {
        if !node.is_safe_navigation() && node.name().as_slice() == b"required_ruby_version=" {
            self.on_send(node.location().start() as usize, None);
        }
    }
}
