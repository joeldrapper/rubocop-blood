//! `Style/ReduceToHash`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `each_with_object`, `inject`
//! and `reduce` send/csend with a literal block, matches the block against
//! `each_with_object_to_hash?` / `inject_to_hash?`, skips it when the
//! accumulator is read in the key or value, when the key or value holds
//! another matching block (`nested_match?`), or for an `inject`/`reduce`
//! numblock whose key or value holds a heredoc, and otherwise reports the
//! selector and corrects to `to_h { ... }` with four `replace`/`remove`
//! calls (so the correction is plain `edits`).
//!
//! Parser-vs-Prism mapping:
//!
//! * `(call _ :each_with_object (hash))`: a `CallNode` (with or without
//!   `&.`) whose only argument is an empty `HashNode` and whose block is a
//!   `BlockNode` (`block_node`: the send is the block's send).
//! * `(block ... (args (arg _elem) (arg _hash)) ...)`: a block whose
//!   parameters are exactly two `RequiredParameterNode`s. Prism's
//!   `ImplicitRestNode` (`|a, b,|`) has no Parser arg; `;` block locals are
//!   `shadowarg`s and make the args differ. `_hash` unifies: the `[]=`
//!   receiver (and the trailing `inject` statement) must read that name.
//! * `(numblock ... 2 ...)`: a `NumberedParametersNode` with maximum 2, from
//!   target Ruby 2.7 (before, Parser reads `_1` as a call and the block has
//!   no arguments, so it never matches). `it` blocks never match.
//! * The body: a `StatementsNode` with one statement (`each_with_object`)
//!   or two (`inject`/`reduce`, Parser's `begin`). The assignment is a
//!   non-`&.` `CallNode` named `[]=` with an `lvar` receiver, exactly two
//!   Parser arguments and no literal block.
//! * `each_node(:lvar)`: `LocalVariableReadNode`s, plus
//!   `ItLocalVariableReadNode` as `it` from target Ruby 3.4.
//! * `heredoc?` on `any_str`: a (interpolated) string or xstring literal
//!   whose opening starts with `<<`.
//! * `command_call?`: a `CallNode` (Parser's send of a block literal is the
//!   same node), `SuperNode` or `YieldNode` with Parser arguments, no `)`
//!   closing, not an operator method and not a setter (`attribute_write`).
//!   `ForwardingSuperNode` (`zsuper`) and `LambdaNode` are not calls.
//! * `assignment?`: Prism's variable/constant writes, `MultiWriteNode` and
//!   every operator/`||=`/`&&=` write node; on a send it is rubocop-ast's
//!   alias of `setter_method?` (`loc.operator`), Prism's `attribute_write`
//!   (`a.b = c`, `a&.b = c`, `a.b=(c)`, `a[k] = v`, not `a.[]=(k, v)`).
//! * Ranges: the offense is the call's `message_loc`; `method_call_range`
//!   runs from the selector to the end of the Parser send
//!   (`util::send_range`); the block's `args` range is the
//!   `BlockParametersNode` (pipes included). Replacement texts are the
//!   nodes' `source` as upstream's buffer gives it (`SourceFile::text`).
//!   `accumulator_range` walks left in the raw source treating `\r\n` as
//!   the one newline Parser's buffer has.

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ReduceToHash";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ReduceToHash),
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos (default + src), TargetRubyVersion 2.5/2.6/2.7/3.3/3.4, adversarial set incl. CRLF, BOM, ISO-8859-1, tabs, heredocs, numblocks, `&.`; no cop options",
};

/// `RESTRICT_ON_SEND`.
const METHODS: &[&[u8]] = &[b"each_with_object", b"inject", b"reduce"];

pub struct ReduceToHash;

impl super::NativeCop for ReduceToHash {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg {
    /// Target Ruby 2.7+: `_1` blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby 3.4+: `it` is `(lvar :it)`.
    itblock: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A block that matched `each_with_object_to_hash?` / `inject_to_hash?`.
struct Match<'pr> {
    /// `each_with_object` (else `inject`/`reduce`).
    ewo: bool,
    numblock: bool,
    /// The accumulator's name (`accumulator_name`).
    acc: Vec<u8>,
    /// The element parameter (`element_arg_source`), for a `block`.
    elem: Option<Node<'pr>>,
    /// The `[]=` assignment and, for `inject`, the trailing accumulator.
    assignment: Node<'pr>,
    trailing: Option<Node<'pr>>,
    key: Node<'pr>,
    value: Node<'pr>,
}

/// `(send (lvar name) :[]= $_key $_value)`.
fn hash_assignment<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<(Node<'pr>, Node<'pr>)> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || call.name().as_slice() != b"[]=" || call.block().is_some() {
        return None;
    }
    let recv = call.receiver()?.as_local_variable_read_node()?;
    if recv.name().as_slice() != name {
        return None;
    }
    let args: Vec<Node<'pr>> = call.arguments()?.arguments().iter().collect();
    let [key, value] = <[Node<'pr>; 2]>::try_from(args).ok()?;
    Some((key, value))
}

impl Cfg {
    /// `each_with_object_to_hash?` / `inject_to_hash?` on the call's block
    /// (the method name picks the matcher, as `check_offense` and
    /// `nested_match?` do).
    fn match_block<'pr>(&self, call: &CallNode<'pr>) -> Option<Match<'pr>> {
        let block = super::util::literal_block(call)?;
        let ewo = call.name().as_slice() == b"each_with_object";
        // `(call _ :name (hash))`
        let args = call.arguments()?.arguments();
        if args.len() != 1 {
            return None;
        }
        let hash = args.iter().next()?.as_hash_node()?;
        if !hash.elements().is_empty() {
            return None;
        }
        let stmts: Vec<Node<'pr>> = block.body()?.as_statements_node()?.body().iter().collect();
        let (acc, elem, numblock) = self.block_args(&block, ewo)?;
        let (assignment, trailing) = if ewo {
            let [a] = <[Node<'pr>; 1]>::try_from(stmts).ok()?;
            (a, None)
        } else {
            let [a, t] = <[Node<'pr>; 2]>::try_from(stmts).ok()?;
            if t.as_local_variable_read_node()?.name().as_slice() != acc.as_slice() {
                return None;
            }
            (a, Some(t))
        };
        let (key, value) = hash_assignment(&assignment, &acc)?;
        Some(Match {
            ewo,
            numblock,
            acc,
            elem,
            assignment,
            trailing,
            key,
            value,
        })
    }

    /// The accumulator's name, the element parameter (`None` for a
    /// numblock) and whether the block is a numblock: `(args (arg _elem)
    /// (arg _hash))` (`_hash` first for `inject`) or numblock `2`.
    fn block_args<'pr>(
        &self,
        block: &BlockNode<'pr>,
        ewo: bool,
    ) -> Option<(Vec<u8>, Option<Node<'pr>>, bool)> {
        let params = block.parameters()?;
        if let Some(n) = params.as_numbered_parameters_node() {
            if !self.numblock || n.maximum() != 2 {
                return None;
            }
            let acc: &[u8] = if ewo { b"_2" } else { b"_1" };
            return Some((acc.to_vec(), None, true));
        }
        let bp = params.as_block_parameters_node()?;
        if !bp.locals().is_empty() {
            return None;
        }
        let p = bp.parameters()?;
        if !p.optionals().is_empty()
            || p.rest()
                .is_some_and(|r| r.as_implicit_rest_node().is_none())
            || !p.posts().is_empty()
            || !p.keywords().is_empty()
            || p.keyword_rest().is_some()
            || p.block().is_some()
        {
            return None;
        }
        let req: Vec<Node<'pr>> = p.requireds().iter().collect();
        let [first, second] = <[Node<'pr>; 2]>::try_from(req).ok()?;
        let first_name = first.as_required_parameter_node()?.name();
        let second_name = second.as_required_parameter_node()?.name();
        Some(if ewo {
            (second_name.as_slice().to_vec(), Some(first), false)
        } else {
            (first_name.as_slice().to_vec(), Some(second), false)
        })
    }
}

struct Walker<'c, 'f, 'a> {
    cfg: &'c Cfg,
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

impl Walker<'_, '_, '_> {
    /// `on_send` / `on_csend` and `check_offense`.
    fn on_send(&mut self, call: &CallNode<'_>) {
        if !METHODS.contains(&call.name().as_slice()) {
            return;
        }
        let Some(m) = self.cfg.match_block(call) else {
            return;
        };
        // `accumulator_used_in_expressions?`
        if self.references_variable(&m.key, &m.acc) || self.references_variable(&m.value, &m.acc) {
            return;
        }
        if self.nested_match(&m.key) || self.nested_match(&m.value) {
            return;
        }
        // `heredoc_in_inject_numblock?`
        if m.numblock && !m.ewo && (contains_heredoc(&m.key) || contains_heredoc(&m.value)) {
            return;
        }
        self.register_offense(call, &m);
    }

    /// `references_variable?`: an `lvar` named `name` in the subtree.
    fn references_variable(&self, node: &Node<'_>, name: &[u8]) -> bool {
        let mut f = LvarFinder {
            name,
            it: self.cfg.itblock,
            found: false,
        };
        f.visit(node);
        f.found
    }

    /// `nested_match?`: a `call` in the subtree whose block matches.
    fn nested_match(&self, node: &Node<'_>) -> bool {
        let mut f = NestedFinder {
            cfg: self.cfg,
            found: false,
        };
        f.visit(node);
        f.found
    }

    /// `register_offense`.
    fn register_offense(&mut self, call: &CallNode<'_>, m: &Match<'_>) {
        let src = self.file.source;
        let Some(sel) = call.message_loc() else {
            return;
        };
        let (sel_b, sel_e) = (sel.start() as usize, sel.end() as usize);
        let message = format!(
            "Use `to_h {{ ... }}` instead of `{}`.",
            String::from_utf8_lossy(call.name().as_slice())
        );
        let edit = |begin: usize, end: usize, text: String| Edit {
            begin,
            end,
            replacement: text.into_bytes(),
            replacement_json: None,
        };
        let mut edits = vec![];
        // `corrector.replace(method_call_range(send_node), 'to_h')`
        let send_end = super::util::send_range(call).1;
        edits.push(edit(sel_b, send_end, "to_h".into()));
        // `corrector.replace(block_node.arguments, "|#{element_arg_source}|")`
        if let Some(elem) = &m.elem
            && let Some(params) = super::util::literal_block(call).and_then(|b| b.parameters())
        {
            let loc = params.location();
            let el = elem.location();
            let text = src.text(el.start() as usize, el.end() as usize);
            edits.push(edit(
                loc.start() as usize,
                loc.end() as usize,
                format!("|{text}|"),
            ));
        }
        // `correct_body`
        let key = self.adjusted_source(&m.key, m);
        let value = self.adjusted_source(&m.value, m);
        let al = m.assignment.location();
        edits.push(edit(
            al.start() as usize,
            al.end() as usize,
            format!("[{key}, {value}]"),
        ));
        if let Some(t) = &m.trailing {
            let tl = t.location();
            let begin = accumulator_begin(&src.raw, tl.start() as usize);
            edits.push(edit(begin, tl.end() as usize, String::new()));
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            sel_b,
            sel_e,
            Some(edits),
        ));
    }

    /// `adjusted_source`: `element_source`, with `_2` read as `_1` in an
    /// `inject`/`reduce` numblock (a plain text substitution, as upstream's
    /// `gsub`).
    fn adjusted_source(&self, node: &Node<'_>, m: &Match<'_>) -> String {
        let source = self.element_source(node);
        if m.numblock && !m.ewo {
            source.replace("_2", "_1")
        } else {
            source
        }
    }

    /// `element_source`.
    fn element_source(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        let text = self
            .file
            .source
            .text(loc.start() as usize, loc.end() as usize);
        if command_call(node) || assignment(node) || node.as_rescue_modifier_node().is_some() {
            return format!("({text})");
        }
        if let Some(a) = node.as_array_node()
            && a.opening_loc().is_none()
        {
            return format!("[{text}]");
        }
        text.into_owned()
    }
}

/// `command_call?`: a call, `super` or `yield` with arguments, without
/// parentheses, that is neither an operator method nor a setter.
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return super::util::has_parser_args(&c)
            && c.closing_loc().is_none_or(|l| l.as_slice() != b")")
            && !super::util::operator_method(c.name().as_slice())
            && !c.is_attribute_write();
    }
    if let Some(s) = node.as_super_node() {
        let args = s.arguments().is_some()
            || s.block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        return args && s.rparen_loc().is_none();
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && y.rparen_loc().is_none();
    }
    false
}

/// `Node#assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn op_asgn
/// or_asgn and_asgn`; for a send, `MethodDispatchNode#assignment?`
/// (`setter_method?`).
fn assignment(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return c.is_attribute_write();
    }
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::MultiWriteNode { .. }
    )
}

/// `accumulator_range`'s start: `range_with_surrounding_space(side:
/// :left)` (spaces/tabs, then newlines), then through a preceding `;` and
/// the spaces/tabs before it.
fn accumulator_begin(raw: &[u8], begin: usize) -> usize {
    let mut p = skip_blanks_left(raw, begin);
    // Parser's buffer has `\r\n` as one `\n`.
    while p > 0 && raw[p - 1] == b'\n' {
        p -= 1;
        if p > 0 && raw[p - 1] == b'\r' {
            p -= 1;
        }
    }
    if p > 0 && raw[p - 1] == b';' {
        p = skip_blanks_left(raw, p - 1);
    }
    p
}

/// `move_pos` left over `[ \t]`.
fn skip_blanks_left(raw: &[u8], mut p: usize) -> usize {
    while p > 0 && matches!(raw[p - 1], b' ' | b'\t') {
        p -= 1;
    }
    p
}

/// `each_node(:any_str).any?(&:heredoc?)`.
fn contains_heredoc(node: &Node<'_>) -> bool {
    let mut f = HeredocFinder { found: false };
    f.visit(node);
    f.found
}

fn is_heredoc(opening: Option<ruby_prism::Location<'_>>) -> bool {
    opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

struct HeredocFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for HeredocFinder {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.found |= is_heredoc(node.opening_loc());
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.found |= is_heredoc(Some(node.opening_loc()));
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.found |= is_heredoc(node.opening_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.found |= is_heredoc(Some(node.opening_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

/// `each_node(:lvar).any? { |lvar| lvar.children.first == name }`.
struct LvarFinder<'n> {
    name: &'n [u8],
    it: bool,
    found: bool,
}

impl<'pr> Visit<'pr> for LvarFinder<'_> {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.found |= node.name().as_slice() == self.name;
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        _node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        self.found |= self.it && self.name == b"it";
    }
}

/// `nested_match?`: a `call` named like `RESTRICT_ON_SEND` whose literal
/// block matches the method's pattern.
struct NestedFinder<'c> {
    cfg: &'c Cfg,
    found: bool,
}

impl<'pr> Visit<'pr> for NestedFinder<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found {
            return;
        }
        if METHODS.contains(&node.name().as_slice()) && self.cfg.match_block(node).is_some() {
            self.found = true;
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }
}
