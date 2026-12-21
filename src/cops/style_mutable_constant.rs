//! `Style/MutableConstant`, matched on Prism's AST.
//!
//! Upstream's `on_casgn` checks the value of every constant assignment
//! (`CONST = v`, `A::CONST = v`, and `CONST ||= v` through its `or_asgn`
//! parent); in Prism those are the `Constant(Path)WriteNode` and
//! `Constant(Path)OrWriteNode` values. The checks run on the Parser node
//! types the value would have, reconstructed here ([`ptype`]): `__FILE__` is
//! a `str`, `__LINE__` an `int`, `__ENCODING__` a `const`, a parenthesized
//! expression a `begin`, a `KeywordHashNode` a brace-less `hash`, a
//! call with a literal block a `block` (or `numblock`/`itblock` for the
//! target Ruby), a lambda a `block`.
//!
//! The `FrozenStringLiteral` mixin (magic comments among the lines before
//! the first non-comment token, then `AllCops: StringLiteralsFrozenByDefault`)
//! and the cop's `ShareableConstantValue` module (the last line up to the
//! node's last line that parses as a valid `shareable_constant_value` magic
//! comment) are reproduced with `MagicComment`'s Emacs / Vim / simple rules,
//! applied to every source line as upstream does.
//!
//! `Recursive: true`: `mutable_nodes` descends into an explicitly frozen
//! literal (`[...].freeze`, `{...}.freeze`) and checks each of its
//! `literal_children` (array elements but not splats or percent-literal
//! words; hash pair keys and values, `{a:}` values as the label's name);
//! each correction also freezes the nested mutable literals. A nested
//! correction whose `pair` source ends with `:` (`{k => ?:}`, `{a:}`) runs
//! `expand_omitted_hash_value`, which prints `pair.key.value`: a str/sym
//! value (read from the UTF-8 buffer), a dstr's joined child values or
//! sources, a number's `to_s` (`Float`, `Rational` and `Complex`
//! formatting), `__LINE__`; any other key raises `NoMethodError`
//! (reproduced as a cop error at the `casgn`, like the `ClobberingError` a
//! clashing nested correction raises). An xstr key prints its first child's
//! s-expression and `__FILE__` the buffer name: files that could hold
//! those with such a pair go to the bridge ([`Cfg::bridges_file`]).

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node};
use std::cell::OnceCell;
use std::collections::HashSet;
use std::sync::OnceLock;

pub const COP_NAME: &str = "Style/MutableConstant";

const MSG: &str = "Freeze mutable objects assigned to constants.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MutableConstant),
    notes: "zero diffs (offenses, cop errors, -a/-A): spec corpus, 5 repos src/default, default repos with EnforcedStyle literals/strict x Recursive false/true at Ruby 2.7 and 3.4, edge files (CRLF, BOM, Latin-1, Shift_JIS, binary, heredocs, __END__, &., numblock/it, comments, directives, frozen_string_literal true/false/absent, StringLiteralsFrozenByDefault, shareable_constant_value, `{k => ?:}` keys of every literal type) at TargetRubyVersion 2.7/3.0/3.4; Recursive files with an xstr or __FILE__ key beside `?:` go to the bridge",
};

pub struct MutableConstant;

#[derive(Clone, Copy, Debug)]
pub struct Cfg {
    pub strict: bool,
    /// `target_ruby_version`.
    pub ruby: f64,
    /// `Config#it_block`: `it` blocks are `itblock`s.
    pub itblock: bool,
    /// `AllCops: StringLiteralsFrozenByDefault` (truthy).
    pub frozen_by_default: bool,
    /// `safe_autocorrect?`.
    pub safe: bool,
    /// `Recursive` (truthy).
    pub recursive: bool,
    /// parser_whitequark: a spaced sign folds into the numeric literal
    /// below any postfix calls (`- 1` is `(int -1)`, `- 1.abs` is `(send
    /// (int -1) :abs)`), where Prism has a `-@`/`+@` CallNode around the
    /// operand (`util::signed_numeric_operand`).
    pub whitequark: bool,
}

impl super::NativeCop for MutableConstant {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let strict = match cop_config.get("EnforcedStyle") {
            None => false,
            Some(v) => match v.as_str() {
                Some("literals") => false,
                Some("strict") => true,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        // `cop_config.fetch('Recursive', false)`, used for its truthiness.
        let recursive = cop_config.get("Recursive").is_some_and(|v| v.truthy());
        let not_false = |k: &str| cop_config.get(k).and_then(|v| v.as_bool()) != Some(false);
        Ok(Box::new(Cfg {
            strict,
            ruby: config.target_ruby_version(),
            itblock: config.it_block(),
            frozen_by_default: config
                .all_cops("StringLiteralsFrozenByDefault")
                .is_some_and(|v| v.truthy()),
            safe: not_false("Safe") && not_false("SafeAutoCorrect"),
            whitequark: config.parser_engine() == "parser_whitequark",
            recursive,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let first_code_line = || {
            let tokens = file.tokens();
            tokens
                .as_slice()
                .iter()
                .find(|t| !t.comment())
                .map(|t| file.source.line_index().line_of(t.begin))
        };
        let enabled = |b: usize, e: usize| file.enabled_lines(COP_NAME, b, e);
        let (offenses, errors) =
            check(file.source, file.nodes(), *self, &first_code_line, &enabled);
        for e in errors {
            file.cop_error(e);
        }
        offenses
    }

    /// With `Recursive`, `expand_omitted_hash_value` prints a pair key's
    /// `value` for any pair whose source ends with `:` (`{k => ?:}`). An
    /// xstr key prints its first child's s-expression and a `__FILE__` key
    /// the buffer name; files that could hold either go to the bridge.
    fn bridges_file(&self, raw: &[u8]) -> bool {
        let has = |n: &[u8]| raw.windows(n.len()).any(|w| w == n);
        self.recursive
            && (has(b"?:") || has(b"?\\:"))
            && (raw.contains(&b'`') || has(b"%x") || has(b"__FILE__"))
    }
}

pub fn check(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: Cfg,
    first_code_line: &dyn Fn() -> Option<usize>,
    enabled_lines: &dyn Fn(usize, usize) -> bool,
) -> (Vec<Offense>, Vec<super::CopError>) {
    let mut v = Checker {
        source,
        cfg,
        first_code_line,
        enabled_lines,
        frozen_enabled: OnceCell::new(),
        shareable: OnceCell::new(),
        seen: HashSet::new(),
        offenses: vec![],
        errors: vec![],
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::ConstantWriteNode,
        super::nodes::Kind::ConstantPathWriteNode,
        super::nodes::Kind::ConstantOrWriteNode,
        super::nodes::Kind::ConstantPathOrWriteNode,
    ]) {
        v.on_node(nodes.node(id));
    }
    (v.offenses, v.errors)
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: Cfg,
    first_code_line: &'a dyn Fn() -> Option<usize>,
    /// `Base#enabled_lines?` for a range.
    enabled_lines: &'a dyn Fn(usize, usize) -> bool,
    /// `frozen_string_literals_enabled?`.
    frozen_enabled: OnceCell<bool>,
    /// Per 0-based line: whether the most recent valid
    /// `shareable_constant_value` comment at or above it enables the feature
    /// (`None`: no valid comment yet).
    shareable: OnceCell<Vec<Option<bool>>>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
    errors: Vec<super::CopError>,
}

/// A value as upstream's cop sees it: the node and its Parser range.
struct Val<'pr> {
    node: Node<'pr>,
    begin: usize,
    end: usize,
    /// The parent `pair` (a hash element reached by `literal_children`):
    /// its Parser range and its key.
    pair: Option<(usize, usize, Node<'pr>)>,
}

impl<'pr> Val<'pr> {
    fn of(node: Node<'pr>) -> Val<'pr> {
        let loc = node.location();
        Val {
            node,
            begin: loc.start() as usize,
            end: loc.end() as usize,
            pair: None,
        }
    }
}

/// An exception raised by the corrector block.
enum CorrErr {
    Corrector(crate::corrector::CorrectorError),
    /// `NoMethodError` for `value` on an instance of this class.
    NoValue(&'static str),
}

impl From<crate::corrector::CorrectorError> for CorrErr {
    fn from(e: crate::corrector::CorrectorError) -> Self {
        CorrErr::Corrector(e)
    }
}

/// Parser node types this cop distinguishes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PType {
    Str,
    Dstr,
    Xstr,
    Array,
    Hash,
    Regexp,
    Range,
    Int,
    Float,
    Sym,
    Dsym,
    True,
    False,
    Nil,
    Complex,
    Rational,
    Other,
}

fn ptype(node: &Node<'_>) -> PType {
    match node {
        Node::StringNode { .. } | Node::SourceFileNode { .. } => PType::Str,
        Node::InterpolatedStringNode { .. } => PType::Dstr,
        Node::XStringNode { .. } | Node::InterpolatedXStringNode { .. } => PType::Xstr,
        Node::ArrayNode { .. } => PType::Array,
        Node::HashNode { .. } | Node::KeywordHashNode { .. } => PType::Hash,
        Node::RegularExpressionNode { .. } | Node::InterpolatedRegularExpressionNode { .. } => {
            PType::Regexp
        }
        Node::RangeNode { .. } => PType::Range,
        Node::IntegerNode { .. } | Node::SourceLineNode { .. } => PType::Int,
        Node::FloatNode { .. } => PType::Float,
        Node::SymbolNode { .. } => PType::Sym,
        Node::InterpolatedSymbolNode { .. } => PType::Dsym,
        Node::TrueNode { .. } => PType::True,
        Node::FalseNode { .. } => PType::False,
        Node::NilNode { .. } => PType::Nil,
        Node::ImaginaryNode { .. } => PType::Complex,
        Node::RationalNode { .. } => PType::Rational,
        _ => PType::Other,
    }
}

/// The children of a Parser `begin` (a parenthesized expression), or
/// `None` when the node is not one.
fn begin_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let paren = node.as_parentheses_node()?;
    Some(match paren.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

/// `range_enclosed_in_parentheses?`: `(begin (range _ _))`.
fn range_enclosed_in_parentheses(node: &Node<'_>) -> bool {
    matches!(begin_children(node).as_deref(), Some([inner]) if inner.as_range_node().is_some())
}

/// A Parser `send` (not `csend`, not under a literal block).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || super::util::literal_block(&call).is_some() {
        return None;
    }
    Some(call)
}

/// Number of Parser arguments (a `&blk` counts).
fn parser_arg_count(call: &CallNode<'_>) -> usize {
    call.arguments().map_or(0, |a| a.arguments().len())
        + usize::from(
            call.block()
                .is_some_and(|b| b.as_block_argument_node().is_some()),
        )
}

fn first_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    match call.arguments() {
        Some(a) => a.arguments().iter().next(),
        None => call.block(),
    }
}

/// `(send (const {nil? cbase} :ENV) :[] _)`.
fn env_index(node: &Node<'_>) -> bool {
    as_send(node).is_some_and(|c| {
        c.name().as_slice() == b"[]"
            && c.receiver()
                .is_some_and(|r| super::util::is_global_const(&r, &[b"ENV"]))
            && parser_arg_count(&c) == 1
    })
}

/// `Node#assignment?`: the `ASSIGNMENTS` types, plus send and csend nodes
/// whose `setter_method?` holds (rubocop-ast aliases `assignment?` to it in
/// `MethodDispatchNode`). That is `loc?(:operator)`, which Parser sets only for
/// attribute and index writes such as `a.b = x`, `a&.b = x` and `a[0] = x`;
/// Prism records the same `=` as the call's `equal_loc`. Explicit forms like
/// `a.[]=(0, x)` or `a.send(:b=, x)` have no operator and are not assignments.
fn is_assignment(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        return call.equal_loc().is_some();
    }
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::ShareableConstantNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// Whether an interpolated string's parts have a `begin`, `ivar`, `cvar` or
/// `gvar` descendant in Parser's AST (`#$1` and `#$&` do not count).
fn has_interpolation(parts: &ruby_prism::NodeList<'_>) -> bool {
    parts.iter().any(|p| match &p {
        Node::EmbeddedStatementsNode { .. } => true,
        Node::EmbeddedVariableNode { .. } => {
            let v = p.as_embedded_variable_node().unwrap().variable();
            matches!(
                v,
                Node::InstanceVariableReadNode { .. }
                    | Node::ClassVariableReadNode { .. }
                    | Node::GlobalVariableReadNode { .. }
            )
        }
        Node::InterpolatedStringNode { .. } => {
            has_interpolation(&p.as_interpolated_string_node().unwrap().parts())
        }
        _ => false,
    })
}

impl<'a> Checker<'a> {
    fn ruby(&self) -> f64 {
        self.cfg.ruby
    }

    /// The Parser node for `node` and its range: under parser_whitequark a
    /// sign call folded into a literal is its operand, from the sign.
    fn val<'pr>(&self, node: Node<'pr>) -> Val<'pr> {
        if self.cfg.whitequark
            && let Some((operand, _)) = node
                .as_call_node()
                .and_then(|c| super::util::signed_numeric_operand(&c))
        {
            return Val {
                begin: node.location().start() as usize,
                end: node.location().end() as usize,
                node: operand,
                pair: None,
            };
        }
        Val::of(node)
    }

    /// `ptype`, with a bare spaced signed literal (`- 1`) folded under
    /// parser_whitequark.
    fn ptype(&self, node: &Node<'_>) -> PType {
        if self.cfg.whitequark
            && let Some(lit) = node
                .as_call_node()
                .and_then(|c| super::util::signed_numeric(&c))
        {
            return ptype(&lit);
        }
        ptype(node)
    }

    /// `on_casgn` for the assignment starting at `casgn` with this value.
    fn on_assignment(&mut self, casgn: usize, value: Node<'_>) {
        let mut nodes = vec![];
        self.mutable_nodes(self.val(value), &mut nodes);
        for v in nodes {
            // `add_offense`: the location is recorded before the block runs.
            if !self.seen.insert((v.begin, v.end)) {
                continue;
            }
            let mut c = Corrector::new(self.source.raw.len());
            if (self.enabled_lines)(v.begin, v.end)
                && let Err(err) = self.autocorrect(&mut c, &v)
            {
                // Rescued by `Commissioner` for the `on_casgn` callback:
                // this offense and the remaining nodes are dropped.
                self.cop_error(casgn, err);
                return;
            }
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: v.begin,
                end: v.end,
                correctable: true,
                corrector: Some(c),
                correction_safe: self.cfg.safe,
                ..Default::default()
            });
        }
    }

    fn cop_error(&mut self, casgn: usize, err: CorrErr) {
        let (line, column) = self.source.line_index().line_col(casgn);
        let (class, message) = match err {
            CorrErr::Corrector(crate::corrector::CorrectorError::Clobbering) => (
                "Parser::ClobberingError",
                "Parser::Source::TreeRewriter detected clobbering".to_string(),
            ),
            CorrErr::Corrector(crate::corrector::CorrectorError::OutOfBounds) => (
                "IndexError",
                "The range is outside the bounds of the source".to_string(),
            ),
            CorrErr::NoValue(class) => (
                "NoMethodError",
                format!("undefined method `value' for an instance of RuboCop::AST::{class}"),
            ),
        };
        self.errors.push(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: class.into(),
            message,
        });
    }

    /// `mutable_nodes`.
    fn mutable_nodes<'pr>(&self, value: Val<'pr>, out: &mut Vec<Val<'pr>>) {
        if self.cfg.recursive
            && let Some(receiver) = self.explicitly_frozen_literal(&value.node)
        {
            for child in self.literal_children(&receiver) {
                self.mutable_nodes(child, out);
            }
            return;
        }
        let offending = if self.cfg.strict {
            self.strict_check(&value)
        } else {
            self.literal_check(&value)
        };
        if offending {
            out.push(value);
        }
    }

    /// `explicitly_frozen_literal?`: a `send` of `freeze` whose receiver
    /// is a mutable literal. Returns the receiver.
    fn explicitly_frozen_literal<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        let call = as_send(node)?;
        if call.name().as_slice() != b"freeze" {
            return None;
        }
        let receiver = call.receiver()?;
        self.mutable_literal(&receiver).then_some(receiver)
    }

    /// `literal_children`: an array's elements (not for a percent literal;
    /// splats skipped) or a hash's pair keys and values.
    fn literal_children<'pr>(&self, node: &Node<'pr>) -> Vec<Val<'pr>> {
        if let Some(a) = node.as_array_node() {
            if a.opening_loc()
                .is_some_and(|l| l.as_slice().starts_with(b"%"))
            {
                return vec![];
            }
            return a
                .elements()
                .iter()
                .filter(|e| e.as_splat_node().is_none())
                .map(|e| self.val(e))
                .collect();
        }
        let elements = match node {
            Node::HashNode { .. } => node.as_hash_node().unwrap().elements(),
            Node::KeywordHashNode { .. } => node.as_keyword_hash_node().unwrap().elements(),
            _ => return vec![],
        };
        let mut out = vec![];
        for e in elements.iter() {
            let Some(assoc) = e.as_assoc_node() else {
                continue;
            };
            let loc = assoc.location();
            let pair = |key| Some((loc.start() as usize, loc.end() as usize, key));
            let mut key = self.val(assoc.key());
            key.pair = pair(assoc.key());
            let value = assoc.value();
            let mut value = match value.as_implicit_node() {
                // `{a:}`: Parser's value node spans the label's name.
                Some(implicit) => {
                    let inner = implicit.value();
                    let b = inner.location().start() as usize;
                    let mut e = inner.location().end() as usize;
                    if self.source.raw.get(e.wrapping_sub(1)) == Some(&b':') {
                        e -= 1;
                    }
                    Val {
                        node: inner,
                        begin: b,
                        end: e,
                        pair: None,
                    }
                }
                None => self.val(value),
            };
            value.pair = pair(assoc.key());
            out.push(key);
            out.push(value);
        }
        out
    }

    fn strict_check(&self, value: &Val<'_>) -> bool {
        let node = &value.node;
        !(is_assignment(node)
            || self.immutable_literal(node)
            || self.operation_produces_immutable_object(node)
            || self.frozen_string_literal(node)
            || self.shareable_constant_value(value)
            || self.parenthesized_immutable_value(node))
    }

    fn literal_check(&self, value: &Val<'_>) -> bool {
        self.mutable_or_unfrozen_range(&value.node)
            && !self.frozen_string_literal(&value.node)
            && !self.shareable_constant_value(value)
    }

    fn mutable_or_unfrozen_range(&self, node: &Node<'_>) -> bool {
        self.mutable_literal(node) || (self.ruby() <= 2.7 && range_enclosed_in_parentheses(node))
    }

    fn frozen_regexp_or_range_literals(&self, node: &Node<'_>) -> bool {
        self.ruby() >= 3.0 && matches!(self.ptype(node), PType::Regexp | PType::Range)
    }

    fn mutable_literal(&self, node: &Node<'_>) -> bool {
        !self.frozen_regexp_or_range_literals(node)
            && matches!(
                self.ptype(node),
                PType::Str
                    | PType::Dstr
                    | PType::Xstr
                    | PType::Array
                    | PType::Hash
                    | PType::Regexp
                    | PType::Range
            )
    }

    fn immutable_literal(&self, node: &Node<'_>) -> bool {
        self.frozen_regexp_or_range_literals(node)
            || matches!(
                self.ptype(node),
                PType::Int
                    | PType::Float
                    | PType::Sym
                    | PType::Dsym
                    | PType::True
                    | PType::False
                    | PType::Nil
                    | PType::Complex
                    | PType::Rational
            )
    }

    fn operation_produces_immutable_object(&self, node: &Node<'_>) -> bool {
        use super::util::is_global_const;
        match node {
            Node::ConstantReadNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::SourceEncodingNode { .. } => true,
            Node::OrNode { .. } => env_index(&node.as_or_node().unwrap().left()),
            Node::CallNode { .. } => {
                let call = node.as_call_node().unwrap();
                if call.is_safe_navigation() {
                    return false;
                }
                let name = call.name().as_slice();
                let recv = call.receiver();
                let class_ctor = match name {
                    b"new" => recv
                        .as_ref()
                        .is_some_and(|r| is_global_const(r, &[b"Struct"])),
                    b"define" => recv
                        .as_ref()
                        .is_some_and(|r| is_global_const(r, &[b"Data"])),
                    _ => false,
                };
                let sizing = matches!(name, b"count" | b"length" | b"size");
                if let Some(block) = super::util::literal_block(&call) {
                    let kind = match super::util::block_kind(&block) {
                        super::util::BlockKind::Numblock if self.ruby() < 2.7 => {
                            super::util::BlockKind::Block
                        }
                        super::util::BlockKind::Itblock if !self.cfg.itblock => {
                            super::util::BlockKind::Block
                        }
                        k => k,
                    };
                    return (class_ctor && kind == super::util::BlockKind::Block) || sizing;
                }
                if class_ctor || sizing {
                    return true;
                }
                let argc = parser_arg_count(&call);
                if name == b"freeze" {
                    return argc == 0;
                }
                if argc != 1 {
                    return false;
                }
                let numeric = |n: &Node<'_>| matches!(self.ptype(n), PType::Int | PType::Float);
                if matches!(name, b"+" | b"-" | b"*" | b"**" | b"/" | b"%" | b"<<")
                    && recv.as_ref().is_some_and(numeric)
                {
                    return true;
                }
                if matches!(name, b"+" | b"-" | b"*" | b"**" | b"/" | b"%")
                    && first_arg(&call).as_ref().is_some_and(numeric)
                {
                    return true;
                }
                if matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b"<" | b">") {
                    return true;
                }
                env_index(node)
            }
            _ => false,
        }
    }

    fn parenthesized_immutable_value(&self, node: &Node<'_>) -> bool {
        let Some(children) = begin_children(node) else {
            return false;
        };
        if children.len() != 1 {
            return false;
        }
        let inner = children.into_iter().next().unwrap();
        !is_assignment(&inner) && !self.strict_check(&self.val(inner))
    }

    /// `frozen_string_literal?` (the `FrozenStringLiteral` mixin).
    fn frozen_string_literal(&self, node: &Node<'_>) -> bool {
        let t = ptype(node);
        let frozen_string = if self.ruby() >= 3.0 {
            match t {
                PType::Str => true,
                PType::Dstr => {
                    !has_interpolation(&node.as_interpolated_string_node().unwrap().parts())
                }
                _ => false,
            }
        } else {
            matches!(t, PType::Str | PType::Dstr)
        };
        frozen_string && self.frozen_string_literals_enabled()
    }

    fn frozen_string_literals_enabled(&self) -> bool {
        *self.frozen_enabled.get_or_init(|| {
            let n = match (self.first_code_line)() {
                Some(l) => l,
                None => self.source.line_count(),
            };
            for i in 0..n {
                let line = self.line(i);
                if let Some(setting) = frozen_string_literal_setting(&line) {
                    return setting.to_lowercase() == "true";
                }
            }
            self.cfg.frozen_by_default
        })
    }

    /// `processed_source.lines[line0]` as the magic comment regexps see it:
    /// UTF-8 (upstream's buffer is re-encoded), except that in a binary
    /// source a non-ASCII byte matches nothing (`/i` folds only ASCII there,
    /// and `[[:alnum:]]` is ASCII), so it becomes U+FFFD.
    fn line(&self, line0: usize) -> String {
        let mut s = if self.source.encoding().is_binary() {
            let bytes = self.source.line_bytes(line0);
            bytes
                .iter()
                .map(|&b| if b.is_ascii() { b as char } else { '\u{fffd}' })
                .collect()
        } else {
            self.source.line_text(line0).into_owned()
        };
        if s.ends_with('\r') {
            s.pop();
        }
        s
    }

    /// `shareable_constant_value?`.
    fn shareable_constant_value(&self, value: &Val<'_>) -> bool {
        if self.ruby() < 3.0 {
            return false;
        }
        let recent = self.shareable.get_or_init(|| {
            let mut state = None;
            (0..self.source.line_count())
                .map(|i| {
                    if let Some(v) = shareable_constant_value_setting(&self.line(i))
                        && matches!(
                            v.as_str(),
                            "none" | "literal" | "experimental_everything" | "experimental_copy"
                        )
                    {
                        state = Some(v != "none");
                    }
                    state
                })
                .collect()
        });
        // `node.last_line`: Parser's line of the range's end position.
        let last_line = self.source.line_index().line_of(value.end);
        recent
            .get(last_line)
            .or(recent.last())
            .copied()
            .flatten()
            .unwrap_or(false)
    }

    fn autocorrect(&self, c: &mut Corrector, v: &Val<'_>) -> Result<(), CorrErr> {
        let (b, e) = (v.begin, v.end);
        if let Some(splat) = splat_value(&v.node) {
            let loc = splat.location();
            let mut text = vec![];
            self.source
                .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut text);
            let replacement = if range_enclosed_in_parentheses(&splat) {
                [text, b".to_a".to_vec()].concat()
            } else {
                [b"(".to_vec(), text, b").to_a".to_vec()].concat()
            };
            c.replace(b, e, replacement)?;
            c.insert_after(b, e, ".freeze")?;
            return Ok(());
        }
        // `omitted_hash_value?`: the parent pair's source ends with `:`.
        if let Some((pb, pe, key)) = &v.pair
            && pe > pb
            && self.source.raw.get(pe - 1) == Some(&b':')
        {
            // `expand_omitted_hash_value`: `"#{key}: #{key}.freeze"` with
            // `key = pair.key.value`.
            let key = self.key_value(key)?;
            let text = [key.as_slice(), b": ", key.as_slice(), b".freeze"].concat();
            c.replace(*pb, *pe, text)?;
            return Ok(());
        }
        self.wrap_for_freeze(c, &v.node, b, e)?;
        c.insert_after(b, e, ".freeze")?;
        if self.cfg.recursive {
            self.freeze_nested_literals(c, &v.node)?;
        }
        Ok(())
    }

    /// `freeze_nested_literals`.
    fn freeze_nested_literals(&self, c: &mut Corrector, node: &Node<'_>) -> Result<(), CorrErr> {
        for child in self.literal_children(node) {
            if let Some(receiver) = self.explicitly_frozen_literal(&child.node) {
                self.freeze_nested_literals(c, &receiver)?;
            } else if self.freezable_nested_literal(&child) {
                self.autocorrect(c, &child)?;
            }
        }
        Ok(())
    }

    /// `freezable_nested_literal?`.
    fn freezable_nested_literal(&self, v: &Val<'_>) -> bool {
        !self.frozen_string_literal(&v.node)
            && !self.shareable_constant_value(v)
            && self.mutable_literal(&v.node)
    }

    /// `pair.key.value`, interpolated into a string.
    fn key_value(&self, key: &Node<'_>) -> Result<Vec<u8>, CorrErr> {
        // parser_whitequark folds a spaced sign into the literal.
        if self.cfg.whitequark
            && let Some(call) = key.as_call_node()
            && let Some(lit) = super::util::signed_numeric(&call)
        {
            let neg = call.name().as_slice() == b"-@";
            return Ok(numeric_to_s(&lit, neg, self.source).into_bytes());
        }
        match key {
            Node::StringNode { .. } => {
                let s = key.as_string_node().unwrap();
                Ok(self.literal_value(s.unescaped(), s.content_loc(), key, false))
            }
            Node::SymbolNode { .. } => {
                let s = key.as_symbol_node().unwrap();
                Ok(self.literal_value(s.unescaped(), s.content_loc(), key, false))
            }
            Node::InterpolatedStringNode { .. } => {
                Ok(self.dstr_value(&key.as_interpolated_string_node().unwrap()))
            }
            Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SourceLineNode { .. } => Ok(numeric_to_s(key, false, self.source).into_bytes()),
            Node::XStringNode { .. } => {
                // A one-line xstr is `(xstr (str "..."))`; others bridge.
                let x = key.as_x_string_node().unwrap();
                let value = x.unescaped();
                if value.is_empty() {
                    return Ok(vec![]);
                }
                let mut out = b"(str ".to_vec();
                out.extend_from_slice(
                    super::util::ruby_inspect::utf8_inspect(
                        value,
                        super::util::ruby_inspect::utf8_external(),
                    )
                    .as_bytes(),
                );
                out.push(b')');
                Ok(out)
            }
            _ => Err(CorrErr::NoValue(parser_class(key))),
        }
    }

    /// A `str`/`sym` value as Parser builds it: from the buffer (the
    /// source re-encoded to UTF-8, CRLF as LF). A literal written as its
    /// value is copied from the buffer; one with escapes in a transcoded
    /// source, or spanning a CRLF, is re-parsed from its buffer text
    /// (`part`: a dstr part, re-parsed inside double quotes).
    fn literal_value(
        &self,
        unescaped: &[u8],
        content: ruby_prism::Location<'_>,
        node: &Node<'_>,
        part: bool,
    ) -> Vec<u8> {
        let (cb, ce) = (content.start() as usize, content.end() as usize);
        let mut buf = vec![];
        if &self.source.raw[cb..ce] == unescaped {
            self.source.buffer_bytes(cb, ce, &mut buf);
            return buf;
        }
        let enc = self.source.encoding();
        let transcoded = !enc.is_binary() && !matches!(enc.name, "UTF-8" | "US-ASCII");
        let loc = node.location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        if !(transcoded && !unescaped.is_ascii() || self.source.raw[b..e].contains(&b'\r')) {
            return unescaped.to_vec();
        }
        if part {
            buf.push(b'"');
        }
        self.source.buffer_bytes(b, e, &mut buf);
        if part {
            buf.push(b'"');
        }
        let parse = ruby_prism::parse(&buf);
        let first = parse
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next());
        let reparsed = first.and_then(|n| match &n {
            Node::StringNode { .. } => Some(n.as_string_node().unwrap().unescaped().to_vec()),
            Node::SymbolNode { .. } => Some(n.as_symbol_node().unwrap().unescaped().to_vec()),
            _ => None,
        });
        reparsed.unwrap_or_else(|| unescaped.to_vec())
    }

    /// `DstrNode#value`: each child's `value`, or its source.
    fn dstr_value(&self, node: &ruby_prism::InterpolatedStringNode<'_>) -> Vec<u8> {
        let mut out = vec![];
        for part in node.parts().iter() {
            match &part {
                Node::StringNode { .. } => {
                    let s = part.as_string_node().unwrap();
                    out.extend(self.literal_value(s.unescaped(), s.content_loc(), &part, true))
                }
                Node::InterpolatedStringNode { .. } => {
                    out.extend(self.dstr_value(&part.as_interpolated_string_node().unwrap()))
                }
                Node::EmbeddedVariableNode { .. } => {
                    let l = part
                        .as_embedded_variable_node()
                        .unwrap()
                        .variable()
                        .location();
                    self.source
                        .buffer_bytes(l.start() as usize, l.end() as usize, &mut out)
                }
                _ => {
                    let l = part.location();
                    self.source
                        .buffer_bytes(l.start() as usize, l.end() as usize, &mut out)
                }
            }
        }
        out
    }

    fn wrap_for_freeze(
        &self,
        c: &mut Corrector,
        node: &Node<'_>,
        b: usize,
        e: usize,
    ) -> Result<(), CorrErr> {
        if let Some(a) = node.as_array_node() {
            if a.opening_loc().is_none() {
                c.wrap(b, e, "[", "]")?;
            }
            return Ok(());
        }
        if node.as_keyword_hash_node().is_some() {
            c.wrap(b, e, "{ ", " }")?;
            return Ok(());
        }
        if requires_parentheses(node) {
            c.wrap(b, e, "(", ")")?;
        }
        Ok(())
    }
}

/// Decimal digits of a Prism integer.
fn integer_to_s(i: &ruby_prism::Integer<'_>) -> (bool, String) {
    let (neg, digits) = i.to_u32_digits();
    let mut limbs: Vec<u32> = digits.to_vec();
    let mut chunks = vec![];
    while limbs.iter().any(|&d| d != 0) {
        let mut rem: u64 = 0;
        for d in limbs.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*d);
            *d = (cur / 1_000_000_000) as u32;
            rem = cur % 1_000_000_000;
        }
        chunks.push(rem as u32);
    }
    let mut s = match chunks.pop() {
        None => "0".to_string(),
        Some(top) => top.to_string(),
    };
    for c in chunks.iter().rev() {
        s.push_str(&format!("{c:09}"));
    }
    (neg && s != "0", s)
}

/// `to_s` of a numeric literal's `value` (`neg`: a sign parser_whitequark
/// folded in).
fn numeric_to_s(node: &Node<'_>, neg: bool, source: &SourceFile) -> String {
    let sign = |negative: bool| if negative { "-" } else { "" };
    match node {
        Node::IntegerNode { .. } => {
            let (n, digits) = integer_to_s(&node.as_integer_node().unwrap().value());
            let n = n != neg && digits != "0";
            format!("{}{digits}", sign(n))
        }
        Node::SourceLineNode { .. } => (source
            .line_index()
            .line_of(node.location().start() as usize)
            + 1)
        .to_string(),
        Node::FloatNode { .. } => {
            let f = node.as_float_node().unwrap().value();
            crate::config::value::ruby_float_to_s(if neg { -f } else { f })
        }
        Node::RationalNode { .. } => {
            let r = node.as_rational_node().unwrap();
            let (n, num) = integer_to_s(&r.numerator());
            let (_, den) = integer_to_s(&r.denominator());
            let n = n != neg && num != "0";
            format!("{}{num}/{den}", sign(n))
        }
        Node::ImaginaryNode { .. } => {
            // `Complex#to_s`: real, the imaginary part's sign and `abs`,
            // `*` unless that ends with a digit, `i`.
            let inner = node.as_imaginary_node().unwrap().numeric();
            let imag = numeric_to_s(&inner, neg, source);
            let (negative, abs) = match imag.strip_prefix('-') {
                Some(abs) => (true, abs.to_string()),
                None => (false, imag),
            };
            let star = if abs.ends_with(|c: char| c.is_ascii_digit()) {
                ""
            } else {
                "*"
            };
            format!("0{}{abs}{star}i", if negative { "-" } else { "+" })
        }
        _ => String::new(),
    }
}

/// The rubocop-ast class of the Parser node for a hash key that has no
/// `value` method.
fn parser_class(node: &Node<'_>) -> &'static str {
    match node {
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            if super::util::literal_block(&call).is_some() {
                "BlockNode"
            } else if call.is_safe_navigation() {
                "CsendNode"
            } else {
                "SendNode"
            }
        }
        Node::LambdaNode { .. } => "BlockNode",
        Node::LocalVariableReadNode { .. }
        | Node::InstanceVariableReadNode { .. }
        | Node::ClassVariableReadNode { .. }
        | Node::GlobalVariableReadNode { .. } => "VarNode",
        Node::ConstantReadNode { .. }
        | Node::ConstantPathNode { .. }
        | Node::SourceEncodingNode { .. } => "ConstNode",
        Node::ArrayNode { .. } => "ArrayNode",
        Node::HashNode { .. } => "HashNode",
        Node::RegularExpressionNode { .. } | Node::InterpolatedRegularExpressionNode { .. } => {
            "RegexpNode"
        }
        Node::RangeNode { .. } => "RangeNode",
        Node::IfNode { .. } | Node::UnlessNode { .. } => "IfNode",
        Node::AndNode { .. } => "AndNode",
        Node::OrNode { .. } => "OrNode",
        Node::DefinedNode { .. } => "DefinedNode",
        Node::YieldNode { .. } => "YieldNode",
        Node::SuperNode { .. } | Node::ForwardingSuperNode { .. } => "SuperNode",
        Node::CaseNode { .. } => "CaseNode",
        Node::CaseMatchNode { .. } => "CaseMatchNode",
        Node::WhileNode { .. } => "WhileNode",
        Node::UntilNode { .. } => "UntilNode",
        Node::ForNode { .. } => "ForNode",
        Node::DefNode { .. } => "DefNode",
        Node::ClassNode { .. } => "ClassNode",
        Node::ModuleNode { .. } => "ModuleNode",
        Node::SingletonClassNode { .. } => "SelfClassNode",
        Node::LocalVariableWriteNode { .. }
        | Node::InstanceVariableWriteNode { .. }
        | Node::ClassVariableWriteNode { .. }
        | Node::GlobalVariableWriteNode { .. } => "AsgnNode",
        Node::ConstantWriteNode { .. } | Node::ConstantPathWriteNode { .. } => "CasgnNode",
        Node::MultiWriteNode { .. } => "MasgnNode",
        Node::LocalVariableOperatorWriteNode { .. }
        | Node::InstanceVariableOperatorWriteNode { .. }
        | Node::ClassVariableOperatorWriteNode { .. }
        | Node::GlobalVariableOperatorWriteNode { .. }
        | Node::ConstantOperatorWriteNode { .. }
        | Node::ConstantPathOperatorWriteNode { .. }
        | Node::CallOperatorWriteNode { .. }
        | Node::IndexOperatorWriteNode { .. } => "OpAsgnNode",
        Node::LocalVariableOrWriteNode { .. }
        | Node::InstanceVariableOrWriteNode { .. }
        | Node::ClassVariableOrWriteNode { .. }
        | Node::GlobalVariableOrWriteNode { .. }
        | Node::ConstantOrWriteNode { .. }
        | Node::ConstantPathOrWriteNode { .. }
        | Node::CallOrWriteNode { .. }
        | Node::IndexOrWriteNode { .. } => "OrAsgnNode",
        Node::LocalVariableAndWriteNode { .. }
        | Node::InstanceVariableAndWriteNode { .. }
        | Node::ClassVariableAndWriteNode { .. }
        | Node::GlobalVariableAndWriteNode { .. }
        | Node::ConstantAndWriteNode { .. }
        | Node::ConstantPathAndWriteNode { .. }
        | Node::CallAndWriteNode { .. }
        | Node::IndexAndWriteNode { .. } => "AndAsgnNode",
        Node::BeginNode { .. } => "KeywordBeginNode",
        _ => "Node",
    }
}

/// `splat_value`: `(array (splat $_))`.
fn splat_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let a = node.as_array_node()?;
    let elements = a.elements();
    if elements.len() != 1 {
        return None;
    }
    elements.iter().next()?.as_splat_node()?.expression()
}

fn requires_parentheses(node: &Node<'_>) -> bool {
    match node {
        Node::RangeNode { .. } | Node::AndNode { .. } | Node::OrNode { .. } => true,
        Node::CallNode { .. } => {
            let call = node.as_call_node().unwrap();
            if super::util::literal_block(&call).is_some() {
                return false; // a `block`
            }
            call.call_operator_loc().is_none()
                || (super::util::has_parser_args(&call)
                    && call.closing_loc().is_none_or(|l| l.as_slice() != b")"))
        }
        Node::IfNode { .. } => node.as_if_node().unwrap().if_keyword_loc().is_none(),
        _ => false,
    }
}

/// `MagicComment.parse(line)`'s flavour.
enum Magic<'a> {
    /// The text between `-*-` markers.
    Emacs(&'a str),
    Vim,
    Simple,
}

fn magic(line: &str) -> Magic<'_> {
    if let Some(t) = emacs_token(line) {
        return Magic::Emacs(t);
    }
    if vim_comment(line) {
        return Magic::Vim;
    }
    Magic::Simple
}

/// `/-\*-(?<token>.+)-\*-/`: from the first `-*-` that has a later one at
/// least one character on, to the last such one.
fn emacs_token(line: &str) -> Option<&str> {
    // Overlapping occurrences count (`-*-*-` has marks at 0 and 2).
    let marks: Vec<usize> = line
        .as_bytes()
        .windows(3)
        .enumerate()
        .filter(|(_, w)| *w == b"-*-")
        .map(|(i, _)| i)
        .collect();
    for &i in &marks {
        let start = i + 3;
        if let Some(&j) = marks.iter().rev().find(|&&j| j > start) {
            return Some(&line[start..j]);
        }
    }
    None
}

/// `/#\s*vim:\s*(?<token>.+)/`.
fn vim_comment(line: &str) -> bool {
    let bytes = line.as_bytes();
    bytes.iter().enumerate().any(|(i, &b)| {
        if b != b'#' {
            return false;
        }
        let rest = trim_start_ws(&line[i + 1..]);
        rest.strip_prefix("vim:").is_some_and(|r| !r.is_empty())
    })
}

/// Ruby's `\s`.
fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r')
}

fn trim_start_ws(s: &str) -> &str {
    s.trim_start_matches(is_ws)
}

/// `MagicComment::TOKEN`, as group 1.
const TOKEN: &str = r"([[:alnum:]\-_]+)";

/// One of upstream's magic comment patterns, compiled with Onigmo's
/// semantics (`/i` folds `ſ`, `ﬅ`/`ﬆ` and the Kelvin sign as Ruby does).
fn regex(cell: &'static OnceLock<onig::Regex>, source: &str, options: i64) -> &'static onig::Regex {
    cell.get_or_init(|| crate::config::regex::compile(source, options).expect("built-in regexp"))
}

/// A magic comment keyword (`frozen_string_literal`, `shareable_constant_value`).
#[derive(Clone, Copy)]
enum Keyword {
    Frozen,
    Shareable,
}

impl Keyword {
    /// `MagicComment::KEYWORDS`.
    fn pattern(self) -> &'static str {
        match self {
            Keyword::Frozen => "frozen[_-]string[_-]literal",
            Keyword::Shareable => "shareable[_-]constant[_-]value",
        }
    }

    /// `SimpleComment`: `/\A\s*#\s*#{keyword}:\s*#{TOKEN}\s*\z/io`.
    fn simple(self) -> &'static onig::Regex {
        static FROZEN: OnceLock<onig::Regex> = OnceLock::new();
        static SHAREABLE: OnceLock<onig::Regex> = OnceLock::new();
        let cell = match self {
            Keyword::Frozen => &FROZEN,
            Keyword::Shareable => &SHAREABLE,
        };
        let source = format!(r"\A\s*#\s*{}:\s*{TOKEN}\s*\z", self.pattern());
        regex(cell, &source, 1)
    }

    /// `EditorComment#match`: `/\A#{keyword}\s*:\s*#{TOKEN}\z/` (no `/i`).
    fn emacs(self) -> &'static onig::Regex {
        static FROZEN: OnceLock<onig::Regex> = OnceLock::new();
        static SHAREABLE: OnceLock<onig::Regex> = OnceLock::new();
        let cell = match self {
            Keyword::Frozen => &FROZEN,
            Keyword::Shareable => &SHAREABLE,
        };
        let source = format!(r"\A{}\s*:\s*{TOKEN}\z", self.pattern());
        regex(cell, &source, 0)
    }
}

/// `SimpleComment#extract`: the token of the line's `keyword` comment.
fn simple_extract(line: &str, keyword: Keyword) -> Option<&str> {
    keyword.simple().captures(line)?.at(1)
}

/// `EditorComment#match`: the first `;`-separated token that matches,
/// its value downcased.
fn emacs_match(token: &str, keyword: Keyword) -> Option<String> {
    for t in token.split(';') {
        let t = t.trim_matches(|c: char| is_ws(c) || c == '\0');
        if let Some(v) = keyword.emacs().captures(t).and_then(|c| c.at(1)) {
            return Some(v.to_lowercase());
        }
    }
    None
}

/// `MagicComment.parse(line)`'s raw `frozen_string_literal` setting, when
/// specified.
fn frozen_string_literal_setting(line: &str) -> Option<String> {
    match magic(line) {
        Magic::Emacs(t) => emacs_match(t, Keyword::Frozen),
        Magic::Vim => None,
        Magic::Simple => simple_extract(line, Keyword::Frozen).map(str::to_string),
    }
}

/// `MagicComment.parse(line).shareable_constant_value`.
fn shareable_constant_value_setting(line: &str) -> Option<String> {
    match magic(line) {
        Magic::Emacs(t) => emacs_match(t, Keyword::Shareable),
        Magic::Vim => None,
        Magic::Simple => simple_extract(line, Keyword::Shareable).map(str::to_string),
    }
}

impl Checker<'_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_constant_write_node() {
            let node = &node;
            self.on_assignment(node.location().start() as usize, node.value());
        } else if let Some(node) = node.as_constant_path_write_node() {
            let node = &node;
            self.on_assignment(node.location().start() as usize, node.value());
        } else if let Some(node) = node.as_constant_or_write_node() {
            let node = &node;
            self.on_assignment(node.location().start() as usize, node.value());
        } else if let Some(node) = node.as_constant_path_or_write_node() {
            let node = &node;
            self.on_assignment(node.location().start() as usize, node.value());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn cfg(strict: bool, ruby: f64) -> Cfg {
        Cfg {
            strict,
            ruby,
            itblock: ruby >= 3.4,
            frozen_by_default: false,
            safe: false,
            whitequark: false,
            recursive: false,
        }
    }

    fn run(src: &str, cfg: Cfg) -> Vec<(String, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let tokens = crate::tokens::Tokens::new(&file);
        let first = || {
            tokens
                .as_slice()
                .iter()
                .find(|t| !t.comment())
                .map(|t| file.line_index().line_of(t.begin))
        };
        let mut out: Vec<(String, String)> = check(
            &file,
            &super::super::nodes::NodeIndex::build(&result.node()),
            cfg,
            &first,
            &|_, _| true,
        )
        .0
        .into_iter()
        .map(|o| {
            let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
            (
                src[o.begin..o.end].to_string(),
                String::from_utf8(fixed).unwrap(),
            )
        })
        .collect();
        out.sort();
        out
    }

    /// Parser's `Ruby34` grammar has no `itblock`: under parser_whitequark
    /// `Struct.new { it }` is a plain `block`, an immutable class.
    #[test]
    fn it_block_under_whitequark_34() {
        let src = "X = Struct.new(:a) { it }";
        assert_eq!(run(src, cfg(true, 3.4)).len(), 1);
        assert_eq!(run(src, cfg(true, 3.3)).len(), 0);
        let wq = Cfg {
            whitequark: true,
            itblock: false,
            ..cfg(true, 3.4)
        };
        assert!(run(src, wq).is_empty());
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        let wq = Cfg {
            whitequark: true,
            ..cfg(true, 2.7)
        };
        assert!(run("X = - 1", wq).is_empty());
        assert!(run("X = - 1 + foo", wq).is_empty());
        assert!(run("X = foo - - 1.0", wq).is_empty());
        assert!(run("X = - 1.freeze", wq).is_empty());
        assert!(run("X = (- 1)", wq).is_empty());
        assert_eq!(
            run("X = - 1.abs", wq),
            vec![("- 1.abs".into(), "X = - 1.abs.freeze".into())]
        );
        assert_eq!(run("X = - 1", cfg(true, 2.7))[0].1, "X = (- 1).freeze");
    }

    #[test]
    fn literals() {
        let c = cfg(false, 3.4);
        assert_eq!(
            run("X = [1, 2]", c),
            vec![("[1, 2]".into(), "X = [1, 2].freeze".into())]
        );
        assert_eq!(run("X = 1, 2", c)[0].1, "X = [1, 2].freeze");
        assert_eq!(run("X = *a", c)[0].1, "X = (a).to_a.freeze");
        assert_eq!(run("X = *(1..2)", c)[0].1, "X = (1..2).to_a.freeze");
        assert!(run("X = 1..2", c).is_empty());
        assert_eq!(run("X = 1..2", cfg(false, 2.7))[0].1, "X = (1..2).freeze");
        assert_eq!(run("X ||= 'a'", c)[0].1, "X ||= 'a'.freeze");
        assert!(run("# frozen_string_literal: true\nX = 'a'", c).is_empty());
        assert_eq!(
            run("# frozen_string_literal: true\nX = \"#{a}\"", c).len(),
            1
        );
        assert!(run("# frozen_string_literal: true\nX = \"#$1\"", c).is_empty());
        assert_eq!(
            run(
                "# frozen_string_literal: true\nX = \"#{a}\"",
                cfg(false, 2.7)
            )
            .len(),
            0
        );
        assert!(run("# shareable_constant_value: literal\nX = [1]", c).is_empty());
        assert_eq!(run("# shareable_constant_value: none\nX = [1]", c).len(), 1);
        assert_eq!(
            run(
                "# shareable_constant_value: literal\nX = [1]",
                cfg(false, 2.7)
            )
            .len(),
            1
        );
        assert!(run("# -*- shareable_constant_value: literal -*-\nX = [1]", c).is_empty());
        assert!(run("# -*- frozen_string_literal: true -*-\nX = 'a'", c).is_empty());
    }

    #[test]
    fn strict() {
        let c = cfg(true, 3.4);
        assert_eq!(run("X = foo", c)[0].1, "X = (foo).freeze");
        assert_eq!(run("X = a.b 1", c)[0].1, "X = (a.b 1).freeze");
        assert_eq!(run("X = a.b(1)", c)[0].1, "X = a.b(1).freeze");
        assert!(run("X = Struct.new(:a) do\nend", c).is_empty());
        assert!(run("X = ENV['A'] || 'b'", c).is_empty());
        assert!(run("X = (1 + 2)", c).is_empty());
        assert!(run("X = a.size { }", c).is_empty());
        assert_eq!(run("X = a || b", c)[0].1, "X = (a || b).freeze");
        assert_eq!(run("X = a ? b : c", c)[0].1, "X = (a ? b : c).freeze");
    }

    #[test]
    fn setter_sends_are_assignments() {
        let c = cfg(true, 3.3);
        for src in [
            "X = object.value = []",
            "Y = object[0] = []",
            "Z = object&.value = []",
            "V = a.b += []",
            "X = a::b = []",
            "X = a[] = []",
            "X = a&.b ||= []",
        ] {
            assert!(run(src, c).is_empty(), "{src}");
        }
        assert_eq!(
            run("W = (object.value = [])", c)[0].1,
            "W = (object.value = []).freeze"
        );
        assert_eq!(run("X = a.[]=(0, [])", c)[0].1, "X = a.[]=(0, []).freeze");
        assert_eq!(
            run("X = a.send(:b=, [])", c)[0].1,
            "X = a.send(:b=, []).freeze"
        );
    }

    #[test]
    fn not_recursive() {
        // Only the assignment's own value is checked and frozen; its parent
        // is never a `pair`, so `{k => ?:}` is an ordinary hash.
        let c = cfg(false, 3.4);
        assert_eq!(
            run("X = [{ a: [], b: 'foo' }]", c),
            vec![(
                "[{ a: [], b: 'foo' }]".into(),
                "X = [{ a: [], b: 'foo' }].freeze".into()
            )]
        );
        assert!(run("X = [{ a: [] }].freeze", c).is_empty());
        assert_eq!(run("X = { a => ?: }", c)[0].1, "X = { a => ?: }.freeze");
        assert_eq!(
            run("X = { `#{b}` => ?: }", cfg(true, 3.4))[0].1,
            "X = { `#{b}` => ?: }.freeze"
        );
    }

    #[test]
    fn recursive() {
        let c = Cfg {
            recursive: true,
            ..cfg(false, 3.4)
        };
        assert_eq!(
            run("X = [{ a: [], b: 'foo' }].freeze", c),
            vec![(
                "{ a: [], b: 'foo' }".into(),
                "X = [{ a: [].freeze, b: 'foo'.freeze }.freeze].freeze".into()
            )]
        );
        assert_eq!(
            run("X = [a: [1]]", c)[0].1,
            "X = [{ a: [1].freeze }.freeze].freeze"
        );
        assert_eq!(run("X = {\"x\" => ?:}", c)[0].1, "X = {x: x.freeze}.freeze");
        assert_eq!(
            run("X = {1.5e20 => ?:}.freeze", c)[0].1,
            "X = {1.5e+20: 1.5e+20.freeze}.freeze"
        );
        assert_eq!(
            run("X = {3ri => ?:}.freeze", c)[0].1,
            "X = {0+3/1i: 0+3/1i.freeze}.freeze"
        );
        // `pair.key.value` raises for a key without `value`.
        assert!(run("X = {foo => ?:}.freeze", c).is_empty());
    }

    #[test]
    fn magic_comments() {
        assert_eq!(
            frozen_string_literal_setting("# frozen-string-literal: TRUE "),
            Some("TRUE".into())
        );
        assert_eq!(
            frozen_string_literal_setting("# vim: frozen_string_literal: true"),
            None
        );
        assert_eq!(
            shareable_constant_value_setting("x = '-*- shareable_constant_value: Literal -*-'"),
            Some("literal".into())
        );
        assert_eq!(emacs_token("-*--*-"), None);
        assert_eq!(emacs_token("-*-a-*-b-*-"), Some("a-*-b"));
    }

    #[test]
    fn magic_comment_case_folding() {
        // The simple form is `/i` with Onigmo's folds: `ſ` and the `ﬅ`/`ﬆ`
        // ligatures match `s`/`st`; `İ` (which folds to `i̇`) does not.
        for kw in [
            "frozen_\u{17f}tring_literal",
            "FROZEN_\u{17f}TRING_LITERAL",
            "frozen_\u{fb05}ring_literal",
            "frozen_\u{fb06}ring_literal",
        ] {
            assert_eq!(
                frozen_string_literal_setting(&format!("# {kw}: true")),
                Some("true".into()),
                "{kw}"
            );
        }
        assert_eq!(
            frozen_string_literal_setting("# frozen_str\u{130}ng_literal: true"),
            None
        );
        // The Emacs form matches the keyword case-sensitively.
        assert_eq!(
            frozen_string_literal_setting("# -*- frozen_\u{17f}tring_literal: true -*-"),
            None
        );
        assert_eq!(
            shareable_constant_value_setting("# shareable_con\u{17f}tant_value: literal"),
            Some("literal".into())
        );
        let c = cfg(false, 3.4);
        assert!(run("# frozen_\u{17f}tring_literal: true\nX = \"a\"", c).is_empty());
        assert!(run("# shareable_con\u{17f}tant_value: literal\nX = [1]", c).is_empty());
        // In a binary source only ASCII folds.
        assert_eq!(
            run(
                "# encoding: binary\n# frozen_\u{17f}tring_literal: true\nX = \"a\"",
                c
            )
            .len(),
            1
        );
    }
}
