//! `Naming/VariableNumber`, matched directly on Prism's AST.
//!
//! Upstream checks the names of `arg`, `lvasgn`, `ivasgn`, `cvasgn` and
//! `gvasgn` nodes, of `def`/`defs` (`CheckMethodNames`) and the value of
//! `sym` nodes (`CheckSymbols`), against the numbering format of the
//! `EnforcedStyle` (`ConfigurableNumbering`), unless the name is one of
//! `AllowedIdentifiers` or matches `AllowedPatterns`. The Parser nodes, in
//! Prism terms:
//!
//! * `arg` is only a required parameter (`RequiredParameterNode`), in a
//!   method, block or lambda, including those inside a destructuring
//!   `(a, b)`, but not the splat of one (`(a, *b)` makes `b` a `restarg`).
//!   Optional, rest, keyword, block and block-local parameters are other
//!   node types upstream does not look at; numbered and `it` parameters
//!   have no node at all.
//! * `lvasgn` is a local variable write, its `op_asgn`/`or_asgn`/`and_asgn`
//!   forms, and a `LocalVariableTargetNode` in a multiple assignment, a
//!   `rescue => e` or a `for` index. In a pattern a capture is a
//!   `match_var`, and the named captures of `/(?<a>)/ =~ s` belong to a
//!   `match_with_lvasgn`: neither is looked at.
//! * `ivasgn`/`cvasgn`/`gvasgn` are every write or target of those
//!   variables (they cannot occur in patterns).
//! * `sym` is a `SymbolNode`, except the key of a `{a:}` shorthand in a hash
//!   pattern (a `match_var`) and a quoted symbol whose content spans
//!   several physical lines (a `dsym` of one `str` per line). A label's
//!   range leaves out its colon (`a` of `a:`, `"a"` of `"a":`).
//!
//! The offense covers the name (`loc.name`), or the whole symbol.
//! `class_emitter_method?` (a `defs` named like a class defined next to it)
//! and its `NoMethodError` for a `defs` nested as the sole statement of a
//! sole top-level `defs` are reproduced (`configurable_formatting.rs`).

use super::mixins::allowed_identifiers::Identifiers;
use super::mixins::allowed_methods::AllowedMethods;
use super::mixins::configurable_formatting::{class_emitter_method, enforced_style};
use super::mixins::configurable_numbering::NumberingStyle;
use super::nodes::{Id, Kind as NodeKind};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Naming/VariableNumber";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&VariableNumber),
    notes: "0 diffs (2026-12-05): spec corpus g01-g10 (53), default/* and src/* (7629), repo difftest, spec-suite difftest (94); stress: normalcase/snake_case/non_integer, CheckMethodNames/CheckSymbols off, AllowedIdentifiers, AllowedPatterns, Ruby 2.7 and 3.4 on rails/rubocop-rspec/mastodon and edge cases (quoted/multiline symbols, setters/operators, ivars/cvars/gvars, pattern captures, numbered params, CRLF, non-ASCII); class emitter and its NoMethodError reproduced; Preview disables it; no autocorrect upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct VariableNumber;

struct Settings {
    style: NumberingStyle,
    check_method_names: bool,
    check_symbols: bool,
    allowed_identifiers: Identifiers,
    allowed_patterns: AllowedMethods,
}

impl super::NativeCop for VariableNumber {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = enforced_style(cop_config)?;
        let style = NumberingStyle::from_name(&style)
            .ok_or_else(|| format!("no numbering format for style {style}"))?;
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        Ok(Box::new(Settings {
            style,
            check_method_names: truthy("CheckMethodNames"),
            check_symbols: truthy("CheckSymbols"),
            allowed_identifiers: Identifiers::from_config(cop_config, "AllowedIdentifiers")?,
            allowed_patterns: AllowedMethods::from_config(cop_config)?,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            stack: Vec::new(),
            offenses: Vec::new(),
            seen: HashSet::new(),
            errors: Vec::new(),
        };
        let index = file.nodes();
        // The old walk's stack: the branch nodes its enter hooks saw, plus
        // the `StatementsNode`s and `RescueNode`s it reached through typed
        // fields (it pushed those itself), outermost first.
        let on_stack = |a: Id| {
            index.entered(a)
                || matches!(
                    index.kind(a),
                    NodeKind::StatementsNode | NodeKind::RescueNode
                )
        };
        for id in index.ids_of_any(KINDS) {
            let node = index.node(id);
            w.stack.clear();
            if index.kind(id) == NodeKind::DefNode {
                // A branch node: on the stack itself (when entered), and
                // `class_emitter_method` reads the whole stack.
                w.stack.extend(
                    index
                        .ancestors(id)
                        .filter(|&a| on_stack(a))
                        .map(|a| dup(index.node(a))),
                );
                w.stack.reverse();
                if index.entered(id) {
                    w.stack.push(dup(node));
                }
            } else {
                // The rest read at most their parent and grandparent there.
                w.stack.extend(
                    index
                        .ancestors(id)
                        .filter(|&a| on_stack(a))
                        .take(2)
                        .map(|a| dup(index.node(a))),
                );
                w.stack.reverse();
            }
            w.on_node(node);
        }
        if !w.errors.is_empty() {
            let idx = file.source.line_index();
            for begin in w.errors {
                let (line, column) = idx.line_col(begin);
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `defs_type?' for nil".into(),
                });
            }
        }
        w.offenses
    }
}

#[derive(Clone, Copy)]
enum IdentifierType {
    Variable,
    MethodName,
    Symbol,
}

impl IdentifierType {
    fn name(self) -> &'static str {
        match self {
            IdentifierType::Variable => "variable",
            IdentifierType::MethodName => "method name",
            IdentifierType::Symbol => "symbol",
        }
    }
}

struct Walker<'a, 'pr> {
    cfg: &'a Settings,
    /// The old walk's stack at the current node (see `investigate`),
    /// outermost first: the whole of it for a `def`, else the innermost two.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// Start offsets of the `defs` nodes whose callback raised.
    errors: Vec<usize>,
}

impl<'pr> Walker<'_, 'pr> {
    /// `on_arg` (and its aliases): `check_name(node, node.name, node.loc.name)`.
    fn variable(&mut self, name: &[u8], loc: Location<'pr>) {
        if self.allowed_identifier(name) {
            return;
        }
        self.check_name(
            name,
            loc.start() as usize,
            loc.end() as usize,
            IdentifierType::Variable,
        );
    }

    /// `check_name` without the class emitter half of `valid_name?` (only
    /// a `defs` can be one).
    fn check_name(&mut self, name: &[u8], begin: usize, end: usize, kind: IdentifierType) {
        if self.cfg.style.matches(name) || self.allowed_pattern(name) {
            return;
        }
        self.add_offense(begin, end, kind);
    }

    /// `allowed_identifier?(name)`.
    fn allowed_identifier(&self, name: &[u8]) -> bool {
        self.cfg
            .allowed_identifiers
            .include(&String::from_utf8_lossy(name))
    }

    fn allowed_pattern(&self, name: &[u8]) -> bool {
        self.cfg
            .allowed_patterns
            .matches_allowed_pattern(&String::from_utf8_lossy(name))
    }

    fn add_offense(&mut self, begin: usize, end: usize, kind: IdentifierType) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use {} for {} numbers.", self.cfg.style.name(), kind.name()),
            begin,
            end,
            ..Default::default()
        });
    }

    /// The Prism parent of a leaf node (`n == 1`) or of the current branch
    /// node (`n == 2`), and further up.
    fn ancestor(&self, n: usize) -> Option<&Node<'pr>> {
        self.stack.len().checked_sub(n).map(|i| &self.stack[i])
    }
}

/// Whether a `LocalVariableTargetNode` whose parent is `parent` (and
/// grandparent `grand`) is an `lvasgn` in Parser.
fn lvasgn_target(parent: Option<&Node<'_>>, grand: Option<&Node<'_>>) -> bool {
    let assignment =
        |n: &Node<'_>| n.as_multi_write_node().is_some() || n.as_multi_target_node().is_some();
    match parent {
        Some(p) if assignment(p) => true,
        Some(p) if p.as_rescue_node().is_some() || p.as_for_node().is_some() => true,
        Some(p) if p.as_splat_node().is_some() => grand.is_some_and(assignment),
        _ => false,
    }
}

/// Whether a quoted symbol is a `dsym` in Parser: its content spans
/// several physical lines (Prism's `string_nodes_from_line_continuations`
/// gives one `str` per line; in an interpolating literal a `\`-newline line
/// continuation does not start a new one).
fn multiline_dsym(opening: &[u8], content: &[u8]) -> bool {
    if !content.contains(&b'\n') {
        return false;
    }
    let lines: Vec<&[u8]> = content.split_inclusive(|&b| b == b'\n').collect();
    if opening.ends_with(b"'") || opening.starts_with(b"%s") {
        return lines.len() > 1;
    }
    // Chunks of lines glued by line continuations (an odd number of
    // backslashes before the newline).
    let continued = |line: &[u8]| {
        let body = line.strip_suffix(b"\n").unwrap_or(line);
        let body = body.strip_suffix(b"\r").unwrap_or(body);
        line.ends_with(b"\n") && body.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
    };
    let mut chunks = 1;
    for line in &lines[..lines.len() - 1] {
        if !continued(line) {
            chunks += 1;
        }
    }
    chunks > 1
}

/// Another handle to `n` (the old walk's stack held owned nodes).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

/// The kinds the old visitor overrode (`Walker::on_node`).
const KINDS: &[NodeKind] = &[
    NodeKind::RequiredParameterNode,
    NodeKind::LocalVariableWriteNode,
    NodeKind::LocalVariableOperatorWriteNode,
    NodeKind::LocalVariableOrWriteNode,
    NodeKind::LocalVariableAndWriteNode,
    NodeKind::LocalVariableTargetNode,
    NodeKind::InstanceVariableWriteNode,
    NodeKind::InstanceVariableOperatorWriteNode,
    NodeKind::InstanceVariableOrWriteNode,
    NodeKind::InstanceVariableAndWriteNode,
    NodeKind::InstanceVariableTargetNode,
    NodeKind::ClassVariableWriteNode,
    NodeKind::ClassVariableOperatorWriteNode,
    NodeKind::ClassVariableOrWriteNode,
    NodeKind::ClassVariableAndWriteNode,
    NodeKind::ClassVariableTargetNode,
    NodeKind::GlobalVariableWriteNode,
    NodeKind::GlobalVariableOperatorWriteNode,
    NodeKind::GlobalVariableOrWriteNode,
    NodeKind::GlobalVariableAndWriteNode,
    NodeKind::GlobalVariableTargetNode,
    NodeKind::DefNode,
    NodeKind::SymbolNode,
];

impl<'pr> Walker<'_, 'pr> {
    /// The old visitor's `visit_*` overrides, for a node of one of `KINDS`.
    fn on_node(&mut self, node: &Node<'pr>) {
        match node {
            Node::RequiredParameterNode { .. } => {
                self.on_required_parameter_node(&node.as_required_parameter_node().unwrap())
            }
            Node::LocalVariableWriteNode { .. } => {
                self.on_local_variable_write_node(&node.as_local_variable_write_node().unwrap())
            }
            Node::LocalVariableOperatorWriteNode { .. } => self
                .on_local_variable_operator_write_node(
                    &node.as_local_variable_operator_write_node().unwrap(),
                ),
            Node::LocalVariableOrWriteNode { .. } => self
                .on_local_variable_or_write_node(&node.as_local_variable_or_write_node().unwrap()),
            Node::LocalVariableAndWriteNode { .. } => self.on_local_variable_and_write_node(
                &node.as_local_variable_and_write_node().unwrap(),
            ),
            Node::LocalVariableTargetNode { .. } => {
                self.on_local_variable_target_node(&node.as_local_variable_target_node().unwrap())
            }
            Node::InstanceVariableWriteNode { .. } => self
                .on_instance_variable_write_node(&node.as_instance_variable_write_node().unwrap()),
            Node::InstanceVariableOperatorWriteNode { .. } => self
                .on_instance_variable_operator_write_node(
                    &node.as_instance_variable_operator_write_node().unwrap(),
                ),
            Node::InstanceVariableOrWriteNode { .. } => self.on_instance_variable_or_write_node(
                &node.as_instance_variable_or_write_node().unwrap(),
            ),
            Node::InstanceVariableAndWriteNode { .. } => self.on_instance_variable_and_write_node(
                &node.as_instance_variable_and_write_node().unwrap(),
            ),
            Node::InstanceVariableTargetNode { .. } => self.on_instance_variable_target_node(
                &node.as_instance_variable_target_node().unwrap(),
            ),
            Node::ClassVariableWriteNode { .. } => {
                self.on_class_variable_write_node(&node.as_class_variable_write_node().unwrap())
            }
            Node::ClassVariableOperatorWriteNode { .. } => self
                .on_class_variable_operator_write_node(
                    &node.as_class_variable_operator_write_node().unwrap(),
                ),
            Node::ClassVariableOrWriteNode { .. } => self
                .on_class_variable_or_write_node(&node.as_class_variable_or_write_node().unwrap()),
            Node::ClassVariableAndWriteNode { .. } => self.on_class_variable_and_write_node(
                &node.as_class_variable_and_write_node().unwrap(),
            ),
            Node::ClassVariableTargetNode { .. } => {
                self.on_class_variable_target_node(&node.as_class_variable_target_node().unwrap())
            }
            Node::GlobalVariableWriteNode { .. } => {
                self.on_global_variable_write_node(&node.as_global_variable_write_node().unwrap())
            }
            Node::GlobalVariableOperatorWriteNode { .. } => self
                .on_global_variable_operator_write_node(
                    &node.as_global_variable_operator_write_node().unwrap(),
                ),
            Node::GlobalVariableOrWriteNode { .. } => self.on_global_variable_or_write_node(
                &node.as_global_variable_or_write_node().unwrap(),
            ),
            Node::GlobalVariableAndWriteNode { .. } => self.on_global_variable_and_write_node(
                &node.as_global_variable_and_write_node().unwrap(),
            ),
            Node::GlobalVariableTargetNode { .. } => {
                self.on_global_variable_target_node(&node.as_global_variable_target_node().unwrap())
            }
            Node::DefNode { .. } => self.on_def_node(&node.as_def_node().unwrap()),
            Node::SymbolNode { .. } => self.on_symbol_node(&node.as_symbol_node().unwrap()),
            _ => {}
        }
    }

    // `arg`

    fn on_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        // `(a, *b)` in parameters: `b` is a `restarg`.
        if self
            .ancestor(1)
            .is_some_and(|p| p.as_splat_node().is_some())
        {
            return;
        }
        self.variable(node.name().as_slice(), node.location());
    }

    // `lvasgn`

    fn on_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_local_variable_target_node(&mut self, node: &ruby_prism::LocalVariableTargetNode<'pr>) {
        if lvasgn_target(self.ancestor(1), self.ancestor(2)) {
            self.variable(node.name().as_slice(), node.location());
        }
    }

    // `ivasgn`

    fn on_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_instance_variable_and_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableAndWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_instance_variable_target_node(
        &mut self,
        node: &ruby_prism::InstanceVariableTargetNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.location());
    }

    // `cvasgn`

    fn on_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_class_variable_and_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableAndWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_class_variable_target_node(&mut self, node: &ruby_prism::ClassVariableTargetNode<'pr>) {
        self.variable(node.name().as_slice(), node.location());
    }

    // `gvasgn`

    fn on_global_variable_write_node(&mut self, node: &ruby_prism::GlobalVariableWriteNode<'pr>) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_global_variable_and_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableAndWriteNode<'pr>,
    ) {
        self.variable(node.name().as_slice(), node.name_loc());
    }

    fn on_global_variable_target_node(&mut self, node: &ruby_prism::GlobalVariableTargetNode<'pr>) {
        self.variable(node.name().as_slice(), node.location());
    }

    // `def` / `defs`

    fn on_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        let name = node.name().as_slice();
        if !self.allowed_identifier(name)
            && self.cfg.check_method_names
            && !self.cfg.style.matches(name)
        {
            // `valid_name?`: `super` (format, then class emitter), then
            // `matches_allowed_pattern?`.
            match class_emitter_method(&self.stack, name) {
                Err(()) => self.errors.push(node.location().start() as usize),
                Ok(true) => {}
                Ok(false) => {
                    if !self.allowed_pattern(name) {
                        let loc = node.name_loc();
                        self.add_offense(
                            loc.start() as usize,
                            loc.end() as usize,
                            IdentifierType::MethodName,
                        );
                    }
                }
            }
        }
    }

    // `sym`

    fn on_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
        let value = node.unescaped();
        // Prism parses a quoted empty hash key (`{ "": value }`) as an empty
        // symbol node (and `:""` is a `dsym` in Parser).
        if value.is_empty() || self.allowed_identifier(value) || !self.cfg.check_symbols {
            return;
        }
        // `in {a:}`: a `match_var`, no `sym`.
        if let (Some(assoc), Some(pattern)) = (self.ancestor(1), self.ancestor(2))
            && pattern.as_hash_pattern_node().is_some()
            && let Some(assoc) = assoc.as_assoc_node()
            && assoc.value().as_implicit_node().is_some()
        {
            return;
        }
        let loc = node.location();
        let mut end = loc.end() as usize;
        if let Some(closing) = node.closing_loc() {
            if let Some(opening) = node.opening_loc()
                && multiline_dsym(opening.as_slice(), node.content_loc().as_slice())
            {
                return;
            }
            // A label: the range leaves out the colon.
            if closing.as_slice().ends_with(b":") {
                end -= 1;
            }
        }
        self.check_name(value, loc.start() as usize, end, IdentifierType::Symbol);
    }
}
