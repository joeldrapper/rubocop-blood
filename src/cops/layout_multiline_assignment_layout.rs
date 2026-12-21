//! `Layout/MultilineAssignmentLayout`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) hooks every assignment through `CheckAssignment`
//! (`lvasgn`, `ivasgn`, `cvasgn`, `gvasgn`, `casgn`, `masgn`, `op_asgn`,
//! `or_asgn`, `and_asgn`, and every `send`) and checks the right-hand side
//! (`extract_rhs`) when its type is one of `SupportedTypes` and it spans
//! several lines (a one-line `block` only counts when it opens on a later
//! line than the assignment starts). `new_line` wants the rhs to start on a
//! line after the operator, `same_line` on the operator's line.
//!
//! The assignments in Prism:
//!
//! * `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn`: the
//!   `{LocalVariable,InstanceVariable,ClassVariable,GlobalVariable,Constant,ConstantPath}WriteNode`s;
//! * `masgn`: `MultiWriteNode`;
//! * `op_asgn`/`or_asgn`/`and_asgn`: the `*OperatorWriteNode`s,
//!   `*OrWriteNode`s and `*AndWriteNode`s of those targets, plus
//!   `Call*WriteNode` (`a.b += 1`, also with `&.`) and `Index*WriteNode`
//!   (`a[1] ||= 2`);
//! * `send`: `on_send` (not `on_csend`) only gets past `loc.operator == '='`
//!   for a setter built by Parser's `assign`, i.e. a `CallNode` with an
//!   `equal_loc` (`a.b = 1`, `a::b = 1`, `a[1] = 2`) and no `&.`. Every other
//!   Parser send has no `loc.operator`: plain calls, the sends inside
//!   `a.b += 1`, and the targets `a.b, c = ...` / `rescue => a[1]`
//!   (`CallTargetNode`/`IndexTargetNode`). The targets inside a `masgn` or an
//!   op-assign (`lvasgn` without a value) have no rhs, so they never count.
//!
//! The rhs types (`supported_types`; `block` stands for `block`, `numblock`
//! and `itblock`): a call (`CallNode`, `SuperNode`, `ForwardingSuperNode`)
//! with a literal block or a `LambdaNode` is a `block` (a `numblock` with
//! numbered parameters from Ruby 2.7, an `itblock` with `it` from 3.4);
//! `case` is `CaseNode` (not `case ... in`); `class`/`module` are
//! `ClassNode`/`ModuleNode`; `if` is `IfNode`/`UnlessNode` (ternaries too);
//! `kwbegin` is a `BeginNode` with a `begin` keyword. Beyond the defaults,
//! `array` (`ArrayNode`, also the implicit `a = 1, 2` / `a = *b`), `hash`
//! (`HashNode`), `sclass` (`SingletonClassNode`) and `case_match`
//! (`CaseMatchNode`) are native too; any other type in `SupportedTypes`
//! sends the configuration to the bridge.
//!
//! No tokens: only node locations and lines.

use super::nodes::Kind;
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/MultilineAssignmentLayout";

const NEW_LINE_OFFENSE: &str =
    "Right hand side of multi-line assignment is on the same line as the assignment operator `=`.";

const SAME_LINE_OFFENSE: &str = "Right hand side of multi-line assignment is not on the same line as the assignment operator `=`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineAssignmentLayout),
    notes: "0 diffs incl. -a/-A: spec corpus (8 groups), 5 default repos, both EnforcedStyles and SupportedTypes subsets (incl. array/hash/sclass/case_match, Ruby 3.4 itblock), edge cases (all write nodes, setters, CRLF, BOM, multibyte, heredocs); other SupportedTypes go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineAssignmentLayout;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    NewLine,
    SameLine,
}

/// The Parser types of a right-hand side this cop knows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RhsType {
    Block,
    Numblock,
    Itblock,
    Case,
    Class,
    If,
    Kwbegin,
    Module,
    Array,
    Hash,
    Sclass,
    CaseMatch,
}

struct Settings {
    style: Style,
    /// `supported_types`.
    types: Vec<RhsType>,
    /// The target Ruby has `numblock` (2.7) / `itblock` (3.4).
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for MultilineAssignmentLayout {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = cop_config
            .str("EnforcedStyle")
            .ok_or("unsupported EnforcedStyle")?;
        let style = match name {
            "new_line" => Style::NewLine,
            "same_line" => Style::SameLine,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        // `supported_types`: `type.to_sym`, `block` expanded to the block
        // types. Anything else (another node type, a non-list) goes to the
        // bridge.
        let Some(Value::Array(list)) = cop_config.get("SupportedTypes") else {
            return Err("unsupported SupportedTypes".into());
        };
        let mut types = vec![];
        for v in list.iter() {
            let (Value::Str(s) | Value::Sym(s)) = v else {
                return Err(format!("unsupported SupportedTypes entry {}", v.inspect()));
            };
            match s.as_str() {
                "block" => types.extend([RhsType::Block, RhsType::Numblock, RhsType::Itblock]),
                "numblock" => types.push(RhsType::Numblock),
                "itblock" => types.push(RhsType::Itblock),
                "case" => types.push(RhsType::Case),
                "class" => types.push(RhsType::Class),
                "if" => types.push(RhsType::If),
                "kwbegin" => types.push(RhsType::Kwbegin),
                "module" => types.push(RhsType::Module),
                "array" => types.push(RhsType::Array),
                "hash" => types.push(RhsType::Hash),
                "sclass" => types.push(RhsType::Sclass),
                "case_match" => types.push(RhsType::CaseMatch),
                other => return Err(format!("unsupported SupportedTypes entry {other}")),
            }
        }
        let ruby = config.target_ruby_version();
        Ok(Box::new(Settings {
            style,
            types,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            src: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        // The old walk checked every node its enter hook saw.
        for id in nodes.ids_of_any(ASSIGNMENT_KINDS) {
            let node = nodes.node(id);
            if nodes.entered(id)
                && let Some((op, rhs)) = assignment(node)
            {
                v.check_assignment(node, &op, &rhs);
            }
        }
        v.offenses
    }
}

struct Checker<'a> {
    cfg: &'a Settings,
    src: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

/// The kinds [`assignment`] accepts.
const ASSIGNMENT_KINDS: &[Kind] = &[
    Kind::CallNode,
    Kind::LocalVariableWriteNode,
    Kind::InstanceVariableWriteNode,
    Kind::ClassVariableWriteNode,
    Kind::GlobalVariableWriteNode,
    Kind::ConstantWriteNode,
    Kind::ConstantPathWriteNode,
    Kind::MultiWriteNode,
    Kind::LocalVariableOperatorWriteNode,
    Kind::InstanceVariableOperatorWriteNode,
    Kind::ClassVariableOperatorWriteNode,
    Kind::GlobalVariableOperatorWriteNode,
    Kind::ConstantOperatorWriteNode,
    Kind::ConstantPathOperatorWriteNode,
    Kind::CallOperatorWriteNode,
    Kind::IndexOperatorWriteNode,
    Kind::LocalVariableOrWriteNode,
    Kind::InstanceVariableOrWriteNode,
    Kind::ClassVariableOrWriteNode,
    Kind::GlobalVariableOrWriteNode,
    Kind::ConstantOrWriteNode,
    Kind::ConstantPathOrWriteNode,
    Kind::CallOrWriteNode,
    Kind::IndexOrWriteNode,
    Kind::LocalVariableAndWriteNode,
    Kind::InstanceVariableAndWriteNode,
    Kind::ClassVariableAndWriteNode,
    Kind::GlobalVariableAndWriteNode,
    Kind::ConstantAndWriteNode,
    Kind::ConstantPathAndWriteNode,
    Kind::CallAndWriteNode,
    Kind::IndexAndWriteNode,
];

/// `CheckAssignment#on_lvasgn` / `#on_send` with `extract_rhs`: the
/// assignment's operator (`loc.operator`) and rhs, for the Prism nodes that
/// are Parser assignments with a value (see the module docs).
fn assignment<'pr>(node: &Node<'pr>) -> Option<(Location<'pr>, Node<'pr>)> {
    // `on_send`: only a setter has `loc.operator` `=`; its rhs is
    // `last_argument`.
    if let Some(call) = node.as_call_node() {
        if call.is_safe_navigation() {
            return None; // a `csend`: no `on_csend`
        }
        let eq = call.equal_loc()?;
        let rhs = call.arguments()?.arguments().iter().last()?;
        return Some((eq, rhs));
    }
    assignment_write(node)
}

/// The write nodes: `(operator, value)`.
fn assignment_write<'pr>(node: &Node<'pr>) -> Option<(Location<'pr>, Node<'pr>)> {
    macro_rules! arms {
        ($node:expr; $($as:ident => $op:ident),* $(,)?) => {{
            $(if let Some(n) = $node.$as() {
                return Some((n.$op(), n.value()));
            })*
            None
        }};
    }
    arms!(node;
        // lvasgn / ivasgn / cvasgn / gvasgn / casgn
        as_local_variable_write_node => operator_loc,
        as_instance_variable_write_node => operator_loc,
        as_class_variable_write_node => operator_loc,
        as_global_variable_write_node => operator_loc,
        as_constant_write_node => operator_loc,
        as_constant_path_write_node => operator_loc,
        // masgn
        as_multi_write_node => operator_loc,
        // op_asgn
        as_local_variable_operator_write_node => binary_operator_loc,
        as_instance_variable_operator_write_node => binary_operator_loc,
        as_class_variable_operator_write_node => binary_operator_loc,
        as_global_variable_operator_write_node => binary_operator_loc,
        as_constant_operator_write_node => binary_operator_loc,
        as_constant_path_operator_write_node => binary_operator_loc,
        as_call_operator_write_node => binary_operator_loc,
        as_index_operator_write_node => binary_operator_loc,
        // or_asgn
        as_local_variable_or_write_node => operator_loc,
        as_instance_variable_or_write_node => operator_loc,
        as_class_variable_or_write_node => operator_loc,
        as_global_variable_or_write_node => operator_loc,
        as_constant_or_write_node => operator_loc,
        as_constant_path_or_write_node => operator_loc,
        as_call_or_write_node => operator_loc,
        as_index_or_write_node => operator_loc,
        // and_asgn
        as_local_variable_and_write_node => operator_loc,
        as_instance_variable_and_write_node => operator_loc,
        as_class_variable_and_write_node => operator_loc,
        as_global_variable_and_write_node => operator_loc,
        as_constant_and_write_node => operator_loc,
        as_constant_path_and_write_node => operator_loc,
        as_call_and_write_node => operator_loc,
        as_index_and_write_node => operator_loc,
    )
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        super::util::line0(self.src, byte)
    }

    /// The rhs's Parser type, if it is one this cop knows, with the
    /// block's `loc.begin` and `loc.end` (`{`/`}`, `do`/`end`) for a block
    /// type.
    fn rhs_type(&self, rhs: &Node<'_>) -> Option<(RhsType, Option<(usize, usize)>)> {
        let block = |params: Option<Node<'_>>, opening: Location<'_>, closing: Location<'_>| {
            let kind = match params {
                Some(p) if p.as_numbered_parameters_node().is_some() && self.cfg.numblock => {
                    RhsType::Numblock
                }
                Some(p) if p.as_it_parameters_node().is_some() && self.cfg.itblock => {
                    RhsType::Itblock
                }
                _ => RhsType::Block,
            };
            Some((
                kind,
                Some((opening.start() as usize, closing.start() as usize)),
            ))
        };
        let literal = |b: Option<Node<'_>>| {
            let b = b?.as_block_node()?;
            block(b.parameters(), b.opening_loc(), b.closing_loc())
        };
        match rhs {
            Node::CallNode { .. } => literal(rhs.as_call_node()?.block()),
            Node::SuperNode { .. } => literal(rhs.as_super_node()?.block()),
            Node::ForwardingSuperNode { .. } => {
                let b = rhs.as_forwarding_super_node()?.block()?;
                block(b.parameters(), b.opening_loc(), b.closing_loc())
            }
            Node::LambdaNode { .. } => {
                let l = rhs.as_lambda_node()?;
                block(l.parameters(), l.opening_loc(), l.closing_loc())
            }
            Node::CaseNode { .. } => Some((RhsType::Case, None)),
            Node::ClassNode { .. } => Some((RhsType::Class, None)),
            Node::ModuleNode { .. } => Some((RhsType::Module, None)),
            Node::IfNode { .. } | Node::UnlessNode { .. } => Some((RhsType::If, None)),
            Node::ArrayNode { .. } => Some((RhsType::Array, None)),
            Node::HashNode { .. } => Some((RhsType::Hash, None)),
            Node::SingletonClassNode { .. } => Some((RhsType::Sclass, None)),
            Node::CaseMatchNode { .. } => Some((RhsType::CaseMatch, None)),
            Node::BeginNode { .. } if rhs.as_begin_node()?.begin_keyword_loc().is_some() => {
                Some((RhsType::Kwbegin, None))
            }
            _ => None,
        }
    }

    /// `check_assignment(node, rhs)`.
    fn check_assignment(&mut self, node: &Node<'_>, op: &Location<'_>, rhs: &Node<'_>) {
        let Some((ty, block_locs)) = self.rhs_type(rhs) else {
            return;
        };
        if !self.cfg.types.contains(&ty) {
            return;
        }
        let node_loc = node.location();
        let rhs_loc = rhs.location();
        let rhs_first = self.line(rhs_loc.start() as usize);
        // `rhs.single_line?`: `BlockNode#single_line?` (every block type)
        // compares the lines of `loc.begin` and `loc.end`, not of the whole
        // expression.
        let rhs_single = match block_locs {
            Some((open, close)) => self.line(open) == self.line(close),
            None => rhs_first == self.line(rhs_loc.end() as usize),
        };
        // `return if rhs.single_line? && (!rhs.block_type? ||
        // same_line?(node, rhs.loc.begin))`: only a plain `block` (not a
        // numblock/itblock) opening below the assignment's start counts.
        if rhs_single
            && (ty != RhsType::Block
                || block_locs.is_some_and(|(open, _)| {
                    self.line(node_loc.start() as usize) == self.line(open)
                }))
        {
            return;
        }
        let op_line = self.line(op.start() as usize);
        let (begin, end) = (node_loc.start() as usize, node_loc.end() as usize);
        match self.cfg.style {
            // `check_new_line_offense`
            Style::NewLine => {
                if op_line != rhs_first || !self.seen.insert((begin, end)) {
                    return;
                }
                let mut c = Corrector::new(self.src.raw.len());
                // `corrector.insert_after(node.loc.operator, "\n")`
                let _ = c.insert_after(op.start() as usize, op.end() as usize, "\n");
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: NEW_LINE_OFFENSE.to_string(),
                    begin,
                    end,
                    correctable: true,
                    corrector: Some(c),
                    ..Offense::default()
                });
            }
            // `check_same_line_offense`
            Style::SameLine => {
                if op_line == rhs_first || !self.seen.insert((begin, end)) {
                    return;
                }
                // `corrector.replace(range_between(operator.end_pos,
                // rhs.begin_pos), ' ')`
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: SAME_LINE_OFFENSE.to_string(),
                    begin,
                    end,
                    correctable: true,
                    edits: vec![Edit {
                        begin: op.end() as usize,
                        end: rhs_loc.start() as usize,
                        replacement: b" ".to_vec(),
                        replacement_json: None,
                    }],
                    ..Offense::default()
                });
            }
        }
    }
}
