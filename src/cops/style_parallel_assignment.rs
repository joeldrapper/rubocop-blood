//! `Style/ParallelAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `masgn` whose flattened
//! assignments (`MlhsNode#assignments`) pair up one to one with the elements
//! of an `array` right-hand side, and which a topological sort
//! (`AssignmentSorter`) can split into ordered single assignments.
//!
//! Parser-vs-Prism mapping:
//!
//! * `masgn` is `MultiWriteNode`; its `mlhs` is `lefts`, `rest`, `rights`.
//!   `MlhsNode#assignments` flattens nested `mlhs` (`MultiTargetNode`) and
//!   replaces a named splat `*a` by its target (`a`); only an anonymous `*`
//!   stays a `splat`. Prism's `ImplicitRestNode` (`a, b, = ...`) has no
//!   Parser counterpart and is dropped. So `a, *b = 1, 2` and
//!   `(a, b), c = 1, 2, 3` are offenses whose corrections drop the splat or
//!   the nesting (an upstream quirk, reproduced).
//! * Targets: `lvasgn`/`ivasgn`/`cvasgn`/`gvasgn` are the
//!   `*VariableTargetNode`s, `casgn` is `ConstantTargetNode` /
//!   `ConstantPathTargetNode`, and `(send recv :attr=)` / `(send recv :[]=
//!   args)` (rubocop-ast does not `emit_index`) are `CallTargetNode` /
//!   `IndexTargetNode`.
//! * The right-hand side `a, b = 1, 2 rescue x` is `(masgn mlhs (rescue
//!   (array ...) (resbody ...)))` from Ruby 2.7 on, which is Prism's shape
//!   (`RescueModifierNode` value). Below 2.7 Parser builds `(rescue (masgn
//!   mlhs (array ...)) (resbody ...))`: the `masgn` ends at the array and its
//!   parent is the modifier `rescue`, so the `RescueCorrector` is always
//!   chosen there (`pre27`).
//! * `node.parent` matters for the corrector: a modifier
//!   `if`/`unless`/`while`/`until` whose sole statement is the `masgn`
//!   (`ModifierCorrector`), a `rescue` (the `masgn` is the sole statement of
//!   a `BeginNode` with a rescue clause, or of its `else`), or a `def`
//!   without receiver whose body is only the `masgn` (`RescueCorrector`'s
//!   implicit-begin form). A `masgn` among several statements has a `begin`
//!   parent.
//! * `uses_var?` matches `lvar`/`ivar`/`cvar`/`gvar`/`const` names anywhere
//!   in the element: the `*ReadNode`s, `ConstantReadNode`, `ConstantPathNode`
//!   (but not the target of a `ConstantPath*WriteNode`, which is a `casgn`),
//!   and `__ENCODING__` (`Encoding::UTF_8` in Parser).
//! * `matching_calls` finds `send` nodes: non-safe-navigation `CallNode`s
//!   (a call with a literal block still holds its `send`) and the `send`
//!   inside `Call*WriteNode` / `Index*WriteNode` (`(op-asgn (send recv
//!   :attr) ...)`). Receivers and arguments are compared with Parser node
//!   equality (`util::ParserEq`).
//! * `add_self_to_getters` turns a bare getter element (`(send nil :b)`, a
//!   receiverless `CallNode` without arguments or block) into `(send (self)
//!   :b)` for the "allowed" check only; the correction's order is computed
//!   without it, as upstream does.
//! * `AssignmentSorter#tsort` keys a Hash by `[lhs, rhs]` pairs, so
//!   structurally equal pairs collapse into one (`a, a = 1, 1` corrects to a
//!   single `a = 1`, reproduced).
//! * `%w`/`%i`/`%W`/`%I` elements (no per-element delimiter) are written as
//!   `quote(value)` / `value.inspect`. Parser's value comes from its UTF-8
//!   re-encoded buffer, which `value` reproduces for non-UTF-8 files (see
//!   there); `symbol_inspect` is Ruby 3.3's `Symbol#inspect` (printability
//!   from `crate::unicode::is_print`, swept against Ruby over every scalar
//!   value under US-ASCII and UTF-8 `default_external`).
//!
//! Upstream quirks reproduced: the corrections above; the `def` form of the
//! rescue correction puts `rescue` at column 0; a `masgn` with a rescue
//! modifier whose parent is a modifier conditional (or a `rescue`, from Ruby
//! 2.7 on) is corrected by the modifier (or generic) corrector, which drops
//! the `rescue` modifier; a `%W` element whose value is not valid UTF-8
//! (`%W[\xff x]`) makes `quote`'s `gsub` raise `ArgumentError` in the
//! corrector block, which upstream runs even without `-a` (on enabled
//! lines): no offense, no `ignore_node`, a cop error at the `masgn`.

use super::nodes::{Kind, NodeIndex};
use crate::cops::util::{ParserEq, column, parser_args};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    BeginNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
    ConstantPathAndWriteNode, ConstantPathNode, ConstantPathOperatorWriteNode,
    ConstantPathOrWriteNode, ConstantPathWriteNode, DefNode, IfNode, IndexAndWriteNode,
    IndexOperatorWriteNode, IndexOrWriteNode, MultiWriteNode, Node, StatementsNode, UnlessNode,
    UntilNode, Visit, WhileNode,
};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/ParallelAssignment";

const MSG: &str = "Do not use parallel assignment.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ParallelAssignment),
    notes: "zero diffs: spec corpus, 5 repos (default + src), IndentationWidth variants \
            (Layout/IndentationWidth Width, cop IndentationWidth), TargetRubyVersion 2.6, \
            adversarial set at Ruby 2.6/2.7/3.4; autocorrect -a/-A on rails, mastodon, \
            discourse and the spec corpus; ISO-8859-1/Shift_JIS fixtures (LF, CRLF) and \
            %i/%I control/C1/U+200B/U+FEFF elements, -a/-A byte-identical under US-ASCII \
            and UTF-8 locales; Symbol#inspect swept over every scalar value",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ParallelAssignment;

pub struct Config {
    /// `configured_indentation_width`.
    width: usize,
    /// Target Ruby below 2.7: a rescue modifier wraps the whole `masgn`.
    pre27: bool,
}

impl super::NativeCop for ParallelAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Alignment#configured_indentation_width`, where the correctors'
        // `cop_config` is `config.for_cop('Style/ParallelAssignment')`:
        // `cop_config['IndentationWidth'] ||
        //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let width = [
            config
                .for_cop(COP_NAME)
                .and_then(|c| c.get("IndentationWidth")),
            config
                .for_cop("Layout/IndentationWidth")
                .and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width {
            None => 2,
            Some(crate::config::Value::Int(i)) if *i >= 0 => *i as usize,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        Ok(Box::new(Config {
            width,
            pre27: config.target_ruby_version() < 2.7,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let enabled = |b: usize, e: usize| file.enabled_lines(COP_NAME, b, e);
        let mut c = Checker {
            cfg: self,
            src: file.source,
            enabled: &enabled,
            errors: vec![],
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            parents: HashMap::new(),
            ignored: vec![],
            offenses: vec![],
        };
        c.run(file.nodes());
        for e in c.errors {
            file.cop_error(e);
        }
        c.offenses
    }
}

/// What upstream's `node.parent` of a `masgn` is, as far as the cop cares.
#[derive(Clone, Copy)]
enum Parent {
    /// A modifier `if`/`unless`/`while`/`until`: its keyword start and its
    /// range.
    Modifier {
        keyword: usize,
        begin: usize,
        end: usize,
    },
    /// A `rescue` node (begin/def/block body with a rescue clause).
    Rescue,
    /// A `def` (without receiver).
    Def,
}

struct Checker<'a> {
    cfg: &'a Config,
    src: &'a SourceFile,
    /// `enabled_lines?` for an offense range.
    enabled: &'a dyn Fn(usize, usize) -> bool,
    /// Upstream cop errors reproduced (`quote` on an invalid string).
    errors: Vec<super::CopError>,
    eq: ParserEq<'a>,
    /// Parent kinds of `masgn` nodes, keyed by their Prism range.
    parents: HashMap<(usize, usize), Parent>,
    /// Ranges of the reported `masgn` nodes (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// The range of the sole statement of `stmts`, when it is a `masgn`.
fn sole_masgn(stmts: Option<StatementsNode<'_>>) -> Option<(usize, usize)> {
    let stmts = stmts?;
    let body = stmts.body();
    if body.len() != 1 {
        return None;
    }
    let n = body.iter().next()?;
    n.as_multi_write_node().map(|_| range(&n))
}

/// One flattened assignment target (`MlhsNode#assignments`).
fn flatten_targets<'pr>(
    lefts: ruby_prism::NodeList<'pr>,
    rest: Option<Node<'pr>>,
    rights: ruby_prism::NodeList<'pr>,
    out: &mut Vec<Node<'pr>>,
) {
    let push = |n: Node<'pr>, out: &mut Vec<Node<'pr>>| {
        if let Some(m) = n.as_multi_target_node() {
            flatten_targets(m.lefts(), m.rest(), m.rights(), out);
        } else if let Some(s) = n.as_splat_node() {
            match s.expression() {
                Some(e) => out.push(e),
                None => out.push(n),
            }
        } else if n.as_implicit_rest_node().is_some() {
            // `a, b, = ...`: no Parser node.
        } else {
            out.push(n);
        }
    };
    for n in lefts.iter() {
        push(n, out);
    }
    if let Some(r) = rest {
        push(r, out);
    }
    for n in rights.iter() {
        push(n, out);
    }
}

/// A `send` found by `matching_calls`: receiver (Parser sexp), method name
/// and arguments (Parser sexps).
struct CallSig {
    recv: Option<Vec<u8>>,
    name: Vec<u8>,
    args: Vec<Vec<u8>>,
}

/// What the sorter needs to know about one right-hand element.
struct RhsInfo {
    /// `lvar`/`ivar`/`cvar`/`gvar`/`const` names in the element.
    names: HashSet<Vec<u8>>,
    /// The `send` nodes in the element (for a self getter: none).
    calls: Vec<CallSig>,
    /// `add_self_to_getters`: the element is `(send (self) :name)`.
    self_getter: Option<Vec<u8>>,
}

/// The left-hand side facts the sorter needs.
struct LhsInfo {
    /// `var_name(lhs)`.
    var_name: Option<Vec<u8>>,
    /// For a `send` target: receiver sexp, whether it is `self`, method
    /// name (`attr=` or `[]=`) and arguments.
    send: Option<SendTarget>,
}

/// A `send` target's receiver sexp, whether the receiver is `self`, method
/// name (`attr=` or `[]=`) and argument sexps.
type SendTarget = (Vec<u8>, bool, Vec<u8>, Vec<Vec<u8>>);

/// Collects `uses_var?` names and `matching_calls` sends in a subtree.
struct Collector<'e, 'a> {
    eq: &'e ParserEq<'a>,
    names: HashSet<Vec<u8>>,
    calls: Vec<CallSig>,
}

impl Collector<'_, '_> {
    fn call(&mut self, recv: Option<Node<'_>>, name: &[u8], args: Vec<Node<'_>>) {
        self.calls.push(CallSig {
            recv: recv.map(|r| self.eq.sexp(&r)),
            name: name.to_vec(),
            args: args.iter().map(|a| self.eq.sexp(a)).collect(),
        });
    }

    fn const_path_target(&mut self, target: &ConstantPathNode<'_>) {
        // `(casgn scope :Name)`: only the scope holds `const` nodes.
        if let Some(p) = target.parent() {
            self.visit(&p);
        }
    }
}

impl<'pr> Visit<'pr> for Collector<'_, '_> {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.names.insert(node.name().as_slice().to_vec());
    }

    fn visit_instance_variable_read_node(
        &mut self,
        node: &ruby_prism::InstanceVariableReadNode<'pr>,
    ) {
        self.names.insert(node.name().as_slice().to_vec());
    }

    fn visit_class_variable_read_node(&mut self, node: &ruby_prism::ClassVariableReadNode<'pr>) {
        self.names.insert(node.name().as_slice().to_vec());
    }

    fn visit_global_variable_read_node(&mut self, node: &ruby_prism::GlobalVariableReadNode<'pr>) {
        self.names.insert(node.name().as_slice().to_vec());
    }

    fn visit_constant_read_node(&mut self, node: &ruby_prism::ConstantReadNode<'pr>) {
        self.names.insert(node.name().as_slice().to_vec());
    }

    fn visit_constant_path_node(&mut self, node: &ConstantPathNode<'pr>) {
        if let Some(n) = node.name() {
            self.names.insert(n.as_slice().to_vec());
        }
        ruby_prism::visit_constant_path_node(self, node);
    }

    fn visit_source_encoding_node(&mut self, _node: &ruby_prism::SourceEncodingNode<'pr>) {
        // `(const (const nil :Encoding) :UTF_8)`.
        self.names.insert(b"Encoding".to_vec());
        self.names.insert(b"UTF_8".to_vec());
    }

    fn visit_constant_path_write_node(&mut self, node: &ConstantPathWriteNode<'pr>) {
        self.const_path_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_operator_write_node(
        &mut self,
        node: &ConstantPathOperatorWriteNode<'pr>,
    ) {
        self.const_path_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_or_write_node(&mut self, node: &ConstantPathOrWriteNode<'pr>) {
        self.const_path_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_constant_path_and_write_node(&mut self, node: &ConstantPathAndWriteNode<'pr>) {
        self.const_path_target(&node.target());
        self.visit(&node.value());
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation() {
            self.call(
                node.receiver(),
                node.name().as_slice(),
                parser_args(node.arguments(), node.block()),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.call(node.receiver(), node.read_name().as_slice(), vec![]);
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.call(node.receiver(), node.read_name().as_slice(), vec![]);
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            self.call(node.receiver(), node.read_name().as_slice(), vec![]);
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
            self.call(node.receiver(), b"[]", args);
        }
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
            self.call(node.receiver(), b"[]", args);
        }
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        if !node.is_safe_navigation() {
            let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
            self.call(node.receiver(), b"[]", args);
        }
        ruby_prism::visit_index_and_write_node(self, node);
    }
}

/// `implicit_self_getter?`: `(send nil? $_)`.
fn bare_getter(node: &Node<'_>) -> Option<Vec<u8>> {
    let c = node.as_call_node()?;
    if c.receiver().is_some() || c.arguments().is_some() || c.block().is_some() {
        return None;
    }
    Some(c.name().as_slice().to_vec())
}

/// `(send (self) :name)` written out.
fn explicit_self_getter(node: &Node<'_>) -> Option<Vec<u8>> {
    let c = node.as_call_node()?;
    if c.is_safe_navigation()
        || c.receiver().is_none_or(|r| r.as_self_node().is_none())
        || c.arguments().is_some()
        || c.block().is_some()
    {
        return None;
    }
    Some(c.name().as_slice().to_vec())
}

/// `node.each_descendant(:any_str).any?(&:heredoc?)`.
struct HeredocFinder {
    found: bool,
}

fn heredoc_opening(loc: Option<ruby_prism::Location<'_>>) -> bool {
    loc.is_some_and(|l| l.as_slice().starts_with(b"<<"))
}

impl<'pr> Visit<'pr> for HeredocFinder {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.found |= heredoc_opening(node.opening_loc());
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.found |= heredoc_opening(node.opening_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.found |= heredoc_opening(Some(node.opening_loc()));
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.found |= heredoc_opening(Some(node.opening_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl<'a> Checker<'a> {
    /// A range's source as Parser's buffer holds it (UTF-8, LF line
    /// ends): the text corrections are built from.
    fn text(&self, s: usize, e: usize) -> Vec<u8> {
        let mut out = vec![];
        self.src.buffer_bytes(s, e, &mut out);
        out
    }

    fn lhs_info(&self, lhs: &Node<'_>) -> LhsInfo {
        let var_name = if let Some(n) = lhs.as_local_variable_target_node() {
            Some(n.name().as_slice().to_vec())
        } else if let Some(n) = lhs.as_instance_variable_target_node() {
            Some(n.name().as_slice().to_vec())
        } else if let Some(n) = lhs.as_class_variable_target_node() {
            Some(n.name().as_slice().to_vec())
        } else if let Some(n) = lhs.as_global_variable_target_node() {
            Some(n.name().as_slice().to_vec())
        } else if let Some(n) = lhs.as_constant_target_node() {
            Some(n.name().as_slice().to_vec())
        } else if let Some(n) = lhs.as_constant_path_target_node() {
            n.name().map(|n| n.as_slice().to_vec())
        } else {
            None
        };
        let send = if let Some(t) = lhs
            .as_call_target_node()
            .filter(|t| !t.is_safe_navigation())
        {
            let r = t.receiver();
            Some((
                self.eq.sexp(&r),
                r.as_self_node().is_some(),
                t.name().as_slice().to_vec(),
                vec![],
            ))
        } else if let Some(t) = lhs
            .as_index_target_node()
            .filter(|t| !t.is_safe_navigation())
        {
            let r = t.receiver();
            let args = parser_args(t.arguments(), t.block().map(|b| b.as_node()));
            Some((
                self.eq.sexp(&r),
                r.as_self_node().is_some(),
                b"[]=".to_vec(),
                args.iter().map(|a| self.eq.sexp(a)).collect(),
            ))
        } else {
            None
        };
        LhsInfo { var_name, send }
    }

    fn rhs_info(&self, rhs: &Node<'_>, transform: bool) -> RhsInfo {
        let mut c = Collector {
            eq: &self.eq,
            names: HashSet::new(),
            calls: vec![],
        };
        c.visit(rhs);
        let self_getter = if transform { bare_getter(rhs) } else { None };
        if self_getter.is_some() {
            // `(send (self) :name)` replaces `(send nil :name)`.
            c.calls.clear();
        }
        RhsInfo {
            names: c.names,
            calls: c.calls,
            self_getter,
        }
    }

    /// `AssignmentSorter#dependency?(lhs, rhs)`.
    fn dependency(lhs: &LhsInfo, rhs: &RhsInfo) -> bool {
        if lhs.var_name.as_ref().is_some_and(|n| rhs.names.contains(n)) {
            return true;
        }
        let Some((recv, recv_self, name, args)) = &lhs.send else {
            return false;
        };
        if name.as_slice() == b"[]=" {
            rhs.calls.iter().any(|c| {
                c.name.as_slice() == b"[]" && c.recv.as_ref() == Some(recv) && &c.args == args
            })
        } else {
            let access = &name[..name.len().saturating_sub(1)];
            rhs.calls
                .iter()
                .any(|c| c.name.as_slice() == access && c.recv.as_ref() == Some(recv))
                || (*recv_self && rhs.self_getter.as_deref() == Some(access))
        }
    }

    /// The Parser-equality key of an `[lhs, rhs]` pair.
    fn pair_key(&self, lhs: &Node<'_>, rhs: &Node<'_>, transform: bool) -> (Vec<u8>, Vec<u8>) {
        let getter = if transform {
            bare_getter(rhs).or_else(|| explicit_self_getter(rhs))
        } else {
            explicit_self_getter(rhs)
        };
        let rk = match getter {
            Some(name) => {
                let mut k = b"\0self-getter ".to_vec();
                k.extend_from_slice(&name);
                k
            }
            None => self.eq.sexp(rhs),
        };
        (self.eq.sexp(lhs), rk)
    }

    /// `find_valid_order` (`AssignmentSorter#tsort`): indices into the
    /// pairs, or `None` for a cyclic dependency.
    fn find_valid_order(
        &self,
        lhs: &[Node<'_>],
        rhs: &[Node<'_>],
        transform: bool,
    ) -> Option<Vec<usize>> {
        let n = lhs.len().min(rhs.len());
        let keys: Vec<_> = (0..n)
            .map(|i| self.pair_key(&lhs[i], &rhs[i], transform))
            .collect();
        // Hash keys: the first pair of each structurally equal group.
        let class: Vec<usize> = (0..n)
            .map(|i| (0..n).find(|&j| keys[j] == keys[i]).unwrap())
            .collect();
        let lhs_infos: Vec<LhsInfo> = lhs[..n].iter().map(|l| self.lhs_info(l)).collect();
        let rhs_infos: Vec<RhsInfo> = rhs[..n]
            .iter()
            .map(|r| self.rhs_info(r, transform))
            .collect();
        // Insertion-ordered `dependencies` hash: (key, edges).
        let mut deps: Vec<(usize, Vec<usize>)> = vec![];
        for i in 0..n {
            let edges: Vec<usize> = (0..n)
                .filter(|&j| class[j] != class[i])
                .filter(|&j| Self::dependency(&lhs_infos[i], &rhs_infos[j]))
                .map(|j| class[j])
                .collect();
            match deps.iter_mut().find(|(k, _)| *k == class[i]) {
                Some(slot) => slot.1 = edges,
                None => deps.push((class[i], edges)),
            }
        }
        let mut result = vec![];
        while let Some(pos) = deps.iter().position(|(_, e)| e.is_empty()) {
            let (matched, _) = deps.remove(pos);
            result.push(matched);
            for (_, edges) in deps.iter_mut() {
                edges.retain(|&e| e != matched);
            }
        }
        if deps.is_empty() { Some(result) } else { None }
    }

    /// A `%w`/`%i` element's value as Parser gives it. Parser unescapes
    /// the UTF-8 re-encoded buffer, so literal characters come out
    /// transcoded while `\xNN`/octal escapes keep their raw bytes (which
    /// can leave the value invalid UTF-8); Prism's unescaped bytes keep
    /// literal characters in the file's encoding.
    ///
    /// * No escapes: the content's buffer text.
    /// * UTF-8 or binary file, an ASCII value, or one forced to UTF-8 by a
    ///   `\u` escape (which Ruby allows only beside ASCII literals in a
    ///   non-UTF-8 file): Prism's bytes, as they are.
    /// * ASCII content: every non-ASCII byte is an escape's: as they are.
    /// * Otherwise (literal non-ASCII characters, maybe beside non-ASCII
    ///   byte escapes, as in `%W[é\xC3\xA9 x]` in ISO-8859-1, `"éé"`):
    ///   what Parser does, by unescaping the element's buffer text, inside
    ///   its array's delimiters, with Prism as UTF-8.
    fn value(
        &self,
        unescaped: &[u8],
        forced_utf8: bool,
        content: ruby_prism::Location<'_>,
        delims: (&[u8], &[u8]),
    ) -> Vec<u8> {
        let (s, e) = (content.start() as usize, content.end() as usize);
        let raw = &self.src.raw[s..e];
        if unescaped == raw {
            return self.text(s, e);
        }
        let enc = self.src.encoding();
        if unescaped.is_ascii()
            || forced_utf8
            || enc.is_binary()
            || enc.name == "UTF-8"
            || raw.is_ascii()
        {
            return unescaped.to_vec();
        }
        let mut text = delims.0.to_vec();
        text.extend(self.text(s, e));
        text.extend_from_slice(delims.1);
        let reparsed = ruby_prism::parse(&text);
        let program = reparsed.node();
        let elements = program
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next())
            .and_then(|n| n.as_array_node())
            .map(|a| a.elements());
        match elements.as_ref().map(|e| (e.len(), e.iter().next())) {
            Some((1, Some(n))) if let Some(s) = n.as_string_node() => s.unescaped().to_vec(),
            Some((1, Some(n))) if let Some(s) = n.as_symbol_node() => s.unescaped().to_vec(),
            // Not expected: the transcoded bytes.
            _ => self.src.decode_bytes(unescaped).into_owned().into_bytes(),
        }
    }

    /// `GenericCorrector#source`.
    /// `GenericCorrector#source`; `None` where `quote`'s `gsub` raises
    /// `ArgumentError` on a value that is not valid UTF-8. (A symbol's
    /// value cannot be: Parser fails to build such a symbol.)
    fn element_source(&self, node: &Node<'_>, delims: (&[u8], &[u8])) -> Option<Vec<u8>> {
        if let Some(s) = node.as_string_node().filter(|s| s.opening_loc().is_none()) {
            let forced = s.is_forced_utf8_encoding();
            let v = self.value(s.unescaped(), forced, s.content_loc(), delims);
            let binary = self.src.encoding().is_binary();
            return (binary || std::str::from_utf8(&v).is_ok()).then(|| quote(&v));
        }
        if let Some(s) = node.as_symbol_node().filter(|s| s.opening_loc().is_none()) {
            let forced = s.is_forced_utf8_encoding();
            let v = self.value(s.unescaped(), forced, s.content_loc(), delims);
            return Some(symbol_inspect(&v, utf8_external()));
        }
        let (s, e) = range(node);
        Some(self.text(s, e))
    }

    fn check(&mut self, node: &MultiWriteNode<'_>) {
        let (start, end) = range(&node.as_node());
        let value = node.value();
        let resc = value.as_rescue_modifier_node();
        let rhs = match &resc {
            Some(r) => r.expression(),
            None => value,
        };
        let (_, rhs_end) = range(&rhs);
        // The Parser `masgn` range (below 2.7 it ends at the array).
        let parser_end = if self.cfg.pre27 && resc.is_some() {
            rhs_end
        } else {
            end
        };
        // `part_of_ignored_node?`.
        if self
            .ignored
            .iter()
            .any(|&(b, e)| b <= start && e >= parser_end)
        {
            return;
        }
        let mut lhs = vec![];
        flatten_targets(node.lefts(), node.rest(), node.rights(), &mut lhs);
        // `allowed_lhs?`.
        if lhs.len() == 1 || lhs.iter().any(|n| n.as_splat_node().is_some()) {
            return;
        }
        // `allowed_rhs?`.
        let Some(array) = rhs.as_array_node() else {
            return;
        };
        let elements: Vec<Node<'_>> = array.elements().iter().collect();
        if elements.iter().any(|e| e.as_splat_node().is_some()) {
            return;
        }
        // `allowed_masign?`.
        if lhs.len() != elements.len() || self.find_valid_order(&lhs, &elements, true).is_none() {
            return;
        }
        // `contains_heredoc?`.
        let mut hf = HeredocFinder { found: false };
        for e in &elements {
            hf.visit(e);
        }
        if hf.found {
            return;
        }

        // `add_offense` runs the corrector block only on enabled lines.
        let edit = if (self.enabled)(start, rhs_end) {
            match self.correction(&lhs, &array, &elements, start, end, resc.as_ref()) {
                Some(edit) => Some(vec![edit]),
                None => {
                    // The block raised: no offense, no `ignore_node`.
                    self.errors.push(super::CopError {
                        cop: COP_NAME,
                        line: Some(crate::cops::util::line0(self.src, start) as u64 + 1),
                        column: Some(column(self.src, start) as u64),
                        class: "ArgumentError".into(),
                        message: "invalid byte sequence in UTF-8".into(),
                    });
                    return;
                }
            }
        } else {
            None
        };
        self.offenses.push(crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            start,
            rhs_end,
            edit,
        ));
        self.ignored.push((start, parser_end));
    }

    fn correction(
        &self,
        lhs: &[Node<'_>],
        array: &ruby_prism::ArrayNode<'_>,
        elements: &[Node<'_>],
        start: usize,
        end: usize,
        resc: Option<&ruby_prism::RescueModifierNode<'_>>,
    ) -> Option<Edit> {
        let order = self
            .find_valid_order(lhs, elements, false)
            .expect("an order without self getters exists");
        let loc_bytes = |l: Option<ruby_prism::Location<'_>>| {
            l.map_or(&[][..], |l| {
                &self.src.raw[l.start() as usize..l.end() as usize]
            })
        };
        let delims = (
            loc_bytes(array.opening_loc()),
            loc_bytes(array.closing_loc()),
        );
        let assignments: Vec<Vec<u8>> = order
            .iter()
            .map(|&i| {
                let (ls, le) = range(&lhs[i]);
                let mut a = self.text(ls, le);
                a.extend_from_slice(b" = ");
                a.extend_from_slice(&self.element_source(&elements[i], delims)?);
                Some(a)
            })
            .collect::<Option<_>>()?;
        let offset = " ".repeat(column(self.src, start));
        let indentation = format!("{offset}{}", " ".repeat(self.cfg.width));
        let join = |sep: &str| -> Vec<u8> {
            let mut out = vec![];
            for (i, a) in assignments.iter().enumerate() {
                if i > 0 {
                    out.push(b'\n');
                    out.extend_from_slice(sep.as_bytes());
                }
                out.extend_from_slice(a);
            }
            out
        };
        let parent = self.parents.get(&(start, end)).copied();
        enum Kind {
            Generic,
            Modifier(usize, usize, usize),
            Rescue,
        }
        let kind = match (parent, resc.is_some()) {
            (_, true) if self.cfg.pre27 => Kind::Rescue,
            (
                Some(Parent::Modifier {
                    keyword,
                    begin,
                    end,
                }),
                _,
            ) => Kind::Modifier(keyword, begin, end),
            (Some(Parent::Rescue), _) | (_, false) => Kind::Generic,
            _ => Kind::Rescue,
        };
        let (b, e, text) = match kind {
            Kind::Generic => (start, end, join(&offset)),
            Kind::Modifier(keyword, pb, pe) => {
                let mut t = self.text(keyword, pe);
                t.push(b'\n');
                t.extend_from_slice(indentation.as_bytes());
                t.extend(join(&indentation));
                t.push(b'\n');
                t.extend_from_slice(offset.as_bytes());
                t.extend_from_slice(b"end");
                (pb, pe, t)
            }
            Kind::Rescue => {
                let r = resc.expect("rescue modifier").rescue_expression();
                let (rs, re) = range(&r);
                let rescue_result = self.text(rs, re);
                let mut t;
                if matches!(parent, Some(Parent::Def)) {
                    t = join(&offset);
                    t.extend_from_slice(b"\nrescue\n");
                    t.extend_from_slice(offset.as_bytes());
                    t.extend_from_slice(&rescue_result);
                } else {
                    t = b"begin\n".to_vec();
                    t.extend_from_slice(indentation.as_bytes());
                    t.extend(join(&indentation));
                    t.push(b'\n');
                    t.extend_from_slice(offset.as_bytes());
                    t.extend_from_slice(b"rescue\n");
                    t.extend_from_slice(indentation.as_bytes());
                    t.extend_from_slice(&rescue_result);
                    t.push(b'\n');
                    t.extend_from_slice(offset.as_bytes());
                    t.extend_from_slice(b"end");
                }
                // `rhs.parent.parent`: the whole statement.
                (start, end, t)
            }
        };
        Some(Edit {
            begin: b,
            end: e,
            replacement: text,
            replacement_json: None,
        })
    }

    fn modifier(&mut self, stmts: Option<StatementsNode<'_>>, keyword: usize, node: &Node<'_>) {
        if let Some(r) = sole_masgn(stmts) {
            let (begin, end) = range(node);
            self.parents.insert(
                r,
                Parent::Modifier {
                    keyword,
                    begin,
                    end,
                },
            );
        }
    }
}

impl Checker<'_> {
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[
            Kind::MultiWriteNode,
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::BeginNode,
            Kind::DefNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_multi_write_node() {
                self.visit_multi_write(&n);
            } else if let Some(n) = node.as_if_node() {
                self.visit_if(&n);
            } else if let Some(n) = node.as_unless_node() {
                self.visit_unless(&n);
            } else if let Some(n) = node.as_while_node() {
                self.visit_while(&n);
            } else if let Some(n) = node.as_until_node() {
                self.visit_until(&n);
            } else if let Some(n) = node.as_begin_node() {
                self.visit_begin(&n);
            } else if let Some(n) = node.as_def_node() {
                self.visit_def(&n);
            }
        }
    }

    fn visit_multi_write(&mut self, node: &MultiWriteNode<'_>) {
        self.check(node);
    }

    fn visit_if(&mut self, node: &IfNode<'_>) {
        if let Some(kw) = node.if_keyword_loc()
            && kw.as_slice() == b"if"
            && node.end_keyword_loc().is_none()
        {
            self.modifier(node.statements(), kw.start() as usize, &node.as_node());
        }
    }

    fn visit_unless(&mut self, node: &UnlessNode<'_>) {
        if node.end_keyword_loc().is_none() {
            let kw = node.unless_keyword_loc().start() as usize;
            self.modifier(node.statements(), kw, &node.as_node());
        }
    }

    fn visit_while(&mut self, node: &WhileNode<'_>) {
        if node.end_keyword_loc().is_none() && !node.is_begin_modifier() {
            let kw = node.while_keyword_loc().start() as usize;
            self.modifier(node.statements(), kw, &node.as_node());
        }
    }

    fn visit_until(&mut self, node: &UntilNode<'_>) {
        if node.end_keyword_loc().is_none() && !node.is_begin_modifier() {
            let kw = node.until_keyword_loc().start() as usize;
            self.modifier(node.statements(), kw, &node.as_node());
        }
    }

    fn visit_begin(&mut self, node: &BeginNode<'_>) {
        if node.rescue_clause().is_some() {
            for r in [
                sole_masgn(node.statements()),
                sole_masgn(node.else_clause().and_then(|e| e.statements())),
            ]
            .into_iter()
            .flatten()
            {
                self.parents.insert(r, Parent::Rescue);
            }
        }
    }

    fn visit_def(&mut self, node: &DefNode<'_>) {
        if node.receiver().is_none()
            && let Some(r) = node
                .body()
                .and_then(|b| b.as_statements_node())
                .and_then(|s| sole_masgn(Some(s)))
        {
            self.parents.insert(r, Parent::Def);
        }
    }
}

/// Whether Ruby's `Encoding.default_external` (the locale's charmap) is
/// UTF-8; otherwise it is US-ASCII.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// `GenericCorrector#quote`: `'...'` with `\` and `'` escaped.
fn quote(value: &[u8]) -> Vec<u8> {
    let mut out = vec![b'\''];
    for &b in value {
        if b == b'\\' || b == b'\'' {
            out.push(b'\\');
        }
        out.push(b);
    }
    out.push(b'\'');
    out
}

/// `rb_enc_isprint` on a UTF-8 character (`[[:print:]]`).
fn is_print(c: char) -> bool {
    crate::unicode::is_print(c)
}

/// Ruby identifier characters: ASCII alphanumerics and `_`, and printable
/// non-ASCII characters (Ruby 3.3 also leaves a symbol holding U+0085
/// unquoted, though `String#inspect` escapes it).
fn ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || (!c.is_ascii() && (is_print(c) || c == '\u{85}'))
}

fn ident(s: &str) -> bool {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) if ident_char(c) && !c.is_ascii_digit() => cs.all(ident_char),
        _ => false,
    }
}

/// Whether `Symbol#inspect` prints `s` without quotes.
fn plain_symbol(s: &str) -> bool {
    const OPERATORS: &[&str] = &[
        "[]", "[]=", "!", "!=", "!~", "%", "&", "*", "**", "+", "+@", "-", "-@", "/", "<", "<<",
        "<=", "<=>", "==", "===", "=~", ">", ">=", ">>", "^", "`", "|", "~",
    ];
    if OPERATORS.contains(&s) {
        return true;
    }
    if let Some(rest) = s.strip_prefix('$') {
        if rest.len() == 1 && "~*$?!@/\\;,.=:<>\"&`'+0_".contains(rest) {
            return true;
        }
        if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
            return true;
        }
        if let Some(r) = rest.strip_prefix('-') {
            let mut cs = r.chars();
            return matches!((cs.next(), cs.next()), (Some(c), None) if ident_char(c));
        }
        return ident(rest);
    }
    if let Some(rest) = s.strip_prefix("@@") {
        return ident(rest);
    }
    if let Some(rest) = s.strip_prefix('@') {
        return ident(rest);
    }
    let body = s
        .strip_suffix('?')
        .or_else(|| s.strip_suffix('!'))
        .or_else(|| s.strip_suffix('='))
        .unwrap_or(s);
    ident(body)
}

/// `Symbol#inspect` for a `%i` element's value.
///
/// With a non-UTF-8 `Encoding.default_external` (the result encoding of
/// `inspect`), a symbol with non-ASCII characters is always quoted and
/// every non-ASCII character is escaped.
fn symbol_inspect(value: &[u8], utf8_external: bool) -> Vec<u8> {
    let s = String::from_utf8_lossy(value);
    if (utf8_external || s.is_ascii()) && plain_symbol(&s) {
        return format!(":{s}").into_bytes();
    }
    let ascii = s.is_ascii();
    let mut out = String::from(":\"");
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            '\x08' => out.push_str("\\b"),
            '\x07' => out.push_str("\\a"),
            '\x1b' => out.push_str("\\e"),
            // An all-ASCII symbol is US-ASCII (`\xNN`); any other is UTF-8,
            // whose `inspect` escapes ASCII controls as `\uNNNN` too.
            c if c.is_ascii() && !is_print(c) && ascii => {
                out.push_str(&format!("\\x{:02X}", c as u32));
            }
            c if (!is_print(c) || !utf8_external && !c.is_ascii()) && (c as u32) < 0x10000 => {
                out.push_str(&format!("\\u{:04X}", c as u32));
            }
            c if !is_print(c) || !utf8_external && !c.is_ascii() => {
                out.push_str(&format!("\\u{{{:X}}}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out.into_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbols() {
        for (s, want) in [
            ("foo-bar", ":\"foo-bar\""),
            ("baz", ":baz"),
            ("~@", ":\"~@\""),
            ("!", ":!"),
            ("[]=", ":[]="),
            ("foo?=", ":\"foo?=\""),
            ("A=", ":A="),
            ("$-w", ":$-w"),
            ("$-", ":\"$-\""),
            ("$12", ":$12"),
            ("@1", ":\"@1\""),
            ("9a", ":\"9a\""),
            ("é", ":é"),
            ("", ":\"\""),
            ("#@", ":\"\\#@\""),
            ("\u{1}", ":\"\\x01\""),
            ("a\u{7f}", ":\"a\\x7F\""),
            ("a\u{85}", ":a\u{85}"),
            ("a\u{85}-", ":\"a\\u0085-\""),
            ("a\u{9f}", ":\"a\\u009F\""),
            ("a\u{200b}", ":a\u{200b}"),
            ("a\u{feff}-", ":\"a\u{feff}-\""),
            ("a\u{2028}", ":\"a\\u2028\""),
            ("\u{378}", ":\"\\u0378\""),
            ("a\u{10ffff}", ":\"a\\u{10FFFF}\""),
            ("\u{1}\u{7f}\u{85}", ":\"\\u0001\\u007F\\u0085\""),
            ("a\u{200b}\u{1}", ":\"a\u{200b}\\u0001\""),
        ] {
            assert_eq!(
                String::from_utf8(symbol_inspect(s.as_bytes(), true)).unwrap(),
                want
            );
        }
    }

    #[test]
    fn symbols_ascii_external() {
        for (s, want) in [
            ("baz", ":baz"),
            ("\u{e9}", ":\"\\u00E9\""),
            ("a\u{1f600}", ":\"a\\u{1F600}\""),
            ("a\u{85}", ":\"a\\u0085\""),
        ] {
            assert_eq!(
                String::from_utf8(symbol_inspect(s.as_bytes(), false)).unwrap(),
                want
            );
        }
    }

    #[test]
    fn quoting() {
        assert_eq!(quote(b"it's"), b"'it\\'s'".to_vec());
    }
}
