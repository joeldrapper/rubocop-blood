//! `Style/HashEachMethods`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has three paths:
//!
//! * `on_block` (any block type) on `recv.keys.each { }` / `recv.values.each { }`:
//!   offense on `keys.each`, corrected to `recv.each_key`. When that offense is
//!   not added (no receiver before `keys`, an allowed receiver, or a duplicate
//!   range) the block falls through to the next path.
//! * `on_block` (plain blocks only) on `recv.each { |a, b| }` with exactly two
//!   block arguments, one of them unused: offense on the whole block.
//! * `on_block_pass` on `recv.keys.each(&:sym)`.
//!
//! The first two paths are guarded by `handleable?`: the `each` receiver is
//! not an array converter call (`sort`, `to_a`, ...), the chain has a root
//! receiver, that root is not mutated with `[]=` anywhere in the block node
//! (structural node equality), and it is not a literal other than a hash.
//!
//! "Unused" is upstream's textual check: the argument's source (minus one
//! leading `*`) is not the source of any `lvar` *descendant* of the block
//! body. So a body that is a lone local variable read counts as no use at
//! all, nested blocks and shadowing are ignored, and arguments like `b = 1`,
//! `k:`, `**kw` or `&blk` are always unused. A destructuring argument is
//! unused when none of its `arg`/`restarg` names are read.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/HashEachMethods";

const ARRAY_CONVERTER_METHODS: &[&[u8]] = &[
    b"assoc", b"chunk", b"flatten", b"rassoc", b"sort", b"sort_by", b"to_a",
];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashEachMethods),
    notes: "0 diffs (2026-12-05): spec corpus, 10 repo runs, rubocop spec suite, autocorrect -a/-A \
            (repos, mini corpus, edge files); AllowedReceivers as array/[]/non-strings; Ruby 2.7/3.3/3.4, \
            parser_whitequark and parser_prism; Safe/SafeAutoCorrect; a non-array AllowedReceivers \
            (string, hash, nil) goes to the bridge (0 diffs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashEachMethods;

impl super::NativeCop for HashEachMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('AllowedReceivers', []).include?(name)`: only an
        // array behaves like a list (a string would do substring matches,
        // nil would raise).
        let allowed = match cop_config.get("AllowedReceivers") {
            None => vec![],
            Some(v) => match v.as_array() {
                Some(items) => items
                    .iter()
                    .filter_map(|i| i.as_str().map(|s| s.as_bytes().to_vec()))
                    .collect(),
                None => return Err(format!("unsupported AllowedReceivers {}", v.inspect())),
            },
        };
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Config {
            allowed,
            correction_safe: truthy("Safe") && truthy("SafeAutoCorrect"),
            it_is_lvar: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

#[derive(Debug, Clone)]
pub struct Config {
    /// `AllowedReceivers` (string entries; others can never match).
    pub allowed: Vec<Vec<u8>>,
    /// `safe_autocorrect?`.
    pub correction_safe: bool,
    /// Target Ruby >= 3.4: an implicit `it` read is `(lvar :it)` in Parser
    /// (an `itblock`), otherwise `(send nil :it)`.
    pub it_is_lvar: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            allowed: vec![b"Thread.current".to_vec()],
            correction_safe: false,
            it_is_lvar: true,
        }
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: &Config,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        cfg,
        offenses: vec![],
        seen: HashSet::new(),
    };
    for (_, node) in nodes.calls() {
        v.on_call(&node);
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    src: &'a [u8],
    cfg: &'a Config,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    fn on_call(&mut self, node: &CallNode<'_>) {
        if let Some(block) = node.block() {
            if let Some(b) = block.as_block_node() {
                self.on_block(node, &b);
            } else if block.as_block_argument_node().is_some() {
                self.on_block_pass(node);
            }
        }
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// The end of the Parser `send` part of a call (without its block).
fn send_end(call: &CallNode<'_>) -> usize {
    if let Some(c) = call.closing_loc() {
        return c.end() as usize;
    }
    if let Some(a) = call.arguments() {
        return a.location().end() as usize;
    }
    call.message_loc()
        .map(|m| m.end() as usize)
        .unwrap_or_else(|| call.location().end() as usize)
}

/// `(call _ :keys)` / `(call _ :values)`: a call with no arguments and no
/// block; returns `keys`/`values`.
fn keys_or_values<'pr>(node: &Node<'pr>) -> Option<(CallNode<'pr>, &'static str)> {
    let call = node.as_call_node()?;
    if call.arguments().is_some() || call.block().is_some() {
        return None;
    }
    let method = match call.name().as_slice() {
        b"keys" => "keys",
        b"values" => "values",
        _ => return None,
    };
    Some((call, method))
}

/// Parser's `node.receiver` for the nodes that have one (send/csend, a
/// block on a call, `defs`).
fn parser_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(c) = node.as_call_node() {
        return c.receiver();
    }
    if let Some(d) = node.as_def_node() {
        return d.receiver();
    }
    None
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

/// A Parser `send` (not `csend`, not a block).
fn is_send(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        !c.is_safe_navigation() && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

/// `Node#literal?` on the Parser node.
fn is_literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
            | Node::RangeNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::RationalNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SourceLineNode { .. }
    )
}

impl<'a> Checker<'a> {
    fn slice(&self, (b, e): (usize, usize)) -> &'a [u8] {
        &self.src[b..e]
    }

    /// `add_offense`; false when the range was already reported.
    fn add(&mut self, begin: usize, end: usize, message: String, edits: Vec<Edit>) -> bool {
        if !self.seen.insert((begin, end)) {
            return false;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            correction_safe: self.cfg.correction_safe,
            ..Default::default()
        });
        true
    }

    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>) {
        // Both matchers want `(call _ :each)` with no arguments.
        if call.name().as_slice() != b"each" || call.arguments().is_some() {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return; // no root receiver: not handleable
        };
        if !self.handleable(call, &receiver) {
            return;
        }
        if let Some((keys, method)) = keys_or_values(&receiver)
            && self.register_kv_offense(call, &keys, method)
        {
            return;
        }
        // `(block (call _ :each) (args $_key $_value) ...)`: plain blocks only.
        let params = match block.parameters() {
            None => return,
            Some(p) => match p.as_block_parameters_node() {
                Some(bp) => bp,
                None => return, // numblock / itblock
            },
        };
        let mut args: Vec<Node<'_>> = vec![];
        if let Some(p) = params.parameters() {
            args.extend(p.requireds().iter());
            args.extend(p.optionals().iter());
            if let Some(r) = p.rest()
                && r.as_implicit_rest_node().is_none()
            {
                args.push(r);
            }
            args.extend(p.posts().iter());
            args.extend(p.keywords().iter());
            args.extend(p.keyword_rest());
            args.extend(p.block());
        }
        args.extend(params.locals().iter());
        if args.len() != 2 {
            return;
        }
        self.check_unused_block_args(call, block, &args[0], &args[1]);
    }

    fn handleable(&self, call: &CallNode<'_>, receiver: &Node<'_>) -> bool {
        // use_array_converter_method_as_preceding?
        if let Some(c) = receiver.as_call_node()
            && ARRAY_CONVERTER_METHODS.contains(&c.name().as_slice())
        {
            return false;
        }
        // root_receiver
        let Some(mut root) = call.receiver() else {
            return false;
        };
        while let Some(r) = parser_receiver(&root) {
            root = r;
        }
        if hash_mutated(self.src, &call.as_node(), &root) {
            return false;
        }
        !is_literal(&root) || root.as_hash_node().is_some()
    }

    fn register_kv_offense(
        &mut self,
        each: &CallNode<'_>,
        keys: &CallNode<'_>,
        method: &str,
    ) -> bool {
        let Some(parent_receiver) = keys.receiver() else {
            return false;
        };
        if self.allowed_receiver(&parent_receiver) {
            return false;
        }
        let (Some(keys_sel), Some(each_sel)) = (keys.message_loc(), each.message_loc()) else {
            return false;
        };
        let current = self.source.text(keys_sel.start() as usize, send_end(each));
        let message = format_message(method, current.as_bytes());
        // correct_key_value_each: the receiver's source as Parser's buffer
        // holds it (UTF-8, CRLF as LF).
        let mut replacement = vec![];
        let (b, e) = range(&parent_receiver);
        self.source.buffer_bytes(b, e, &mut replacement);
        if let Some(dot) = each.call_operator_loc() {
            replacement.extend_from_slice(self.slice(loc(&dot)));
        }
        replacement.extend_from_slice(prefer(method).as_bytes());
        let edit = Edit {
            begin: each.location().start() as usize,
            end: send_end(each),
            replacement,
            replacement_json: None,
        };
        self.add(
            keys_sel.start() as usize,
            each_sel.end() as usize,
            message,
            vec![edit],
        )
    }

    fn check_unused_block_args(
        &mut self,
        call: &CallNode<'_>,
        block: &BlockNode<'_>,
        key: &Node<'_>,
        value: &Node<'_>,
    ) {
        let Some(body) = block.body() else {
            return;
        };
        let lvars = self.lvar_sources(&body);
        let value_unused = self.unused_block_arg(value, &lvars);
        let key_unused = self.unused_block_arg(key, &lvars);
        if value_unused && key_unused {
            return;
        }
        let (k, v) = (range(key), range(value));
        let (prefer, unused_code, unused_range) = if value_unused {
            ("each_key", v, (k.1, v.1))
        } else if key_unused {
            ("each_value", k, (k.0, v.0))
        } else {
            return;
        };
        let message = format!(
            "Use `{prefer}` instead of `each` and remove the unused `{}` block argument.",
            self.source.text(unused_code.0, unused_code.1)
        );
        let Some(sel) = call.message_loc() else {
            return;
        };
        let edits = vec![
            Edit {
                begin: sel.start() as usize,
                end: sel.end() as usize,
                replacement: prefer.as_bytes().to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: unused_range.0,
                end: unused_range.1,
                replacement: vec![],
                replacement_json: None,
            },
        ];
        let (b, e) = range(&call.as_node());
        self.add(b, e, message, edits);
    }

    /// `node.body.each_descendant(:lvar).map(&:source)`.
    fn lvar_sources(&self, body: &Node<'_>) -> Vec<Vec<u8>> {
        // The body itself is not its own descendant: a body that is a lone
        // local variable read contributes nothing.
        if let Some(stmts) = body.as_statements_node() {
            let list: Vec<Node<'_>> = stmts.body().iter().collect();
            if list.len() == 1 && self.is_lvar(&list[0]) {
                return vec![];
            }
        }
        let mut c = LvarCollector {
            it_is_lvar: self.cfg.it_is_lvar,
            out: vec![],
        };
        c.visit(body);
        c.out
    }

    fn is_lvar(&self, node: &Node<'_>) -> bool {
        node.as_local_variable_read_node().is_some()
            || (self.cfg.it_is_lvar && node.as_it_local_variable_read_node().is_some())
    }

    fn unused_block_arg(&self, arg: &Node<'_>, lvars: &[Vec<u8>]) -> bool {
        if arg.as_multi_target_node().is_some() {
            let mut names = NameCollector { out: vec![] };
            names.visit(arg);
            return names
                .out
                .iter()
                .all(|n| !lvars.iter().any(|l| l.as_slice() == *n));
        }
        let source = self.slice(range(arg));
        let name = source.strip_prefix(b"*").unwrap_or(source);
        !lvars.iter().any(|l| l.as_slice() == name)
    }

    fn on_block_pass(&mut self, each: &CallNode<'_>) {
        // `(call $(call _ ${:keys :values}) :each (block_pass (sym _)))`
        if each.name().as_slice() != b"each" || each.arguments().is_some() {
            return;
        }
        let Some(bp) = each.block().and_then(|b| b.as_block_argument_node()) else {
            return;
        };
        if !bp
            .expression()
            .is_some_and(|e| e.as_symbol_node().is_some())
        {
            return;
        }
        let Some(receiver) = each.receiver() else {
            return;
        };
        let Some((keys, method)) = keys_or_values(&receiver) else {
            return;
        };
        let Some(parent_receiver) = keys.receiver() else {
            return;
        };
        if self.allowed_receiver(&parent_receiver) {
            return;
        }
        let (Some(keys_sel), Some(each_sel)) = (keys.message_loc(), each.message_loc()) else {
            return;
        };
        let (b, e) = (keys_sel.start() as usize, each_sel.end() as usize);
        let message = format_message(method, self.source.text(b, e).as_bytes());
        let edit = Edit {
            begin: b,
            end: e,
            replacement: prefer(method).into_bytes(),
            replacement_json: None,
        };
        self.add(b, e, message, vec![edit]);
    }

    fn allowed_receiver(&self, receiver: &Node<'_>) -> bool {
        if self.cfg.allowed.is_empty() {
            return false;
        }
        let name = self.receiver_name(receiver);
        self.cfg.allowed.contains(&name)
    }

    /// `AllowedReceivers#receiver_name`.
    fn receiver_name(&self, node: &Node<'_>) -> Vec<u8> {
        let recv = parser_receiver(node);
        if let Some(r) = &recv
            && !is_const(r)
        {
            return self.receiver_name(r);
        }
        if is_send(node) {
            let name = node.as_call_node().map(|c| c.name().as_slice().to_vec());
            let name = name.unwrap_or_default();
            return match recv {
                Some(r) => {
                    let mut s = self.receiver_name(&r);
                    s.push(b'.');
                    s.extend_from_slice(&name);
                    s
                }
                None => name,
            };
        }
        self.slice(range(node)).to_vec()
    }
}

fn prefer(method: &str) -> String {
    // "each_#{method_name[0..-2]}"
    format!("each_{}", &method[..method.len() - 1])
}

fn format_message(method: &str, current: &[u8]) -> String {
    format!(
        "Use `{}` instead of `{}`.",
        prefer(method),
        String::from_utf8_lossy(current)
    )
}

/// Sources of the Parser `lvar` nodes under a node.
struct LvarCollector {
    it_is_lvar: bool,
    out: Vec<Vec<u8>>,
}

impl<'pr> Visit<'pr> for LvarCollector {
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        // An `lvar`'s source is its name; Prism's location for the value of
        // a `{v:}` shorthand covers the whole `v:` label, so use the name.
        if let Some(l) = node.as_local_variable_read_node() {
            self.out.push(l.name().as_slice().to_vec());
        } else if self.it_is_lvar && node.as_it_local_variable_read_node().is_some() {
            self.out.push(b"it".to_vec());
        }
    }
}

/// Names of the `arg`/`restarg` nodes of a destructuring block argument.
struct NameCollector<'pr> {
    out: Vec<&'pr [u8]>,
}

impl<'pr> Visit<'pr> for NameCollector<'pr> {
    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if let Some(p) = node.as_required_parameter_node() {
            self.out.push(p.name().as_slice());
        }
    }
}

/// `` `(send %1 :[]= ...) ``: a non-safe-navigation `[]=` call on `root`
/// anywhere in `node`.
fn hash_mutated(src: &[u8], node: &Node<'_>, root: &Node<'_>) -> bool {
    struct Finder<'a, 'r> {
        src: &'a [u8],
        root: &'a Node<'r>,
        found: bool,
    }
    impl<'pr> Visit<'pr> for Finder<'_, '_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            if self.found {
                return;
            }
            if let Some(c) = node.as_call_node() {
                if c.name().as_slice() == b"[]="
                    && !c.is_safe_navigation()
                    && c.receiver().is_some_and(|r| same(self.src, &r, self.root))
                {
                    self.found = true;
                }
            } else if let Some(t) = node.as_index_target_node()
                && same(self.src, &t.receiver(), self.root)
            {
                self.found = true;
            }
        }
    }
    let mut f = Finder {
        src,
        root,
        found: false,
    };
    f.visit(node);
    f.found
}

/// Parser node equality (`==`: same type and children), approximated on
/// Prism: variables, constants and calls structurally, anything else by
/// node kind and source text.
fn same(src: &[u8], a: &Node<'_>, b: &Node<'_>) -> bool {
    let opt = |x: Option<Node<'_>>, y: Option<Node<'_>>| match (x, y) {
        (None, None) => true,
        (Some(x), Some(y)) => same(src, &x, &y),
        _ => false,
    };
    if let (Some(x), Some(y)) = (
        a.as_local_variable_read_node(),
        b.as_local_variable_read_node(),
    ) {
        return x.name().as_slice() == y.name().as_slice();
    }
    if let (Some(x), Some(y)) = (
        a.as_instance_variable_read_node(),
        b.as_instance_variable_read_node(),
    ) {
        return x.name().as_slice() == y.name().as_slice();
    }
    // `'a'` and `"a"` are both `(str "a")`, `:a` and `:"a"` both `(sym :a)`.
    if let (Some(x), Some(y)) = (a.as_string_node(), b.as_string_node()) {
        return x.unescaped() == y.unescaped();
    }
    if let (Some(x), Some(y)) = (a.as_symbol_node(), b.as_symbol_node()) {
        return x.unescaped() == y.unescaped();
    }
    if let (Some(x), Some(y)) = (a.as_constant_read_node(), b.as_constant_read_node()) {
        return x.name().as_slice() == y.name().as_slice();
    }
    if let (Some(x), Some(y)) = (a.as_constant_path_node(), b.as_constant_path_node()) {
        return x.name().map(|n| n.as_slice()) == y.name().map(|n| n.as_slice())
            && opt(x.parent(), y.parent());
    }
    if let (Some(x), Some(y)) = (a.as_call_node(), b.as_call_node()) {
        if x.name().as_slice() != y.name().as_slice()
            || x.is_safe_navigation() != y.is_safe_navigation()
            || !opt(x.receiver(), y.receiver())
        {
            return false;
        }
        let xa: Vec<Node<'_>> = x
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let ya: Vec<Node<'_>> = y
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if xa.len() != ya.len() || !xa.iter().zip(&ya).all(|(p, q)| same(src, p, q)) {
            return false;
        }
        return match (x.block(), y.block()) {
            (None, None) => true,
            (Some(p), Some(q)) => match (p.as_block_argument_node(), q.as_block_argument_node()) {
                (Some(p), Some(q)) => opt(p.expression(), q.expression()),
                (None, None) => {
                    let (pr, qr) = (range(&p), range(&q));
                    src[pr.0..pr.1] == src[qr.0..qr.1]
                }
                _ => false,
            },
            _ => false,
        };
    }
    let (ar, br) = (range(a), range(b));
    std::mem::discriminant(a) == std::mem::discriminant(b) && src[ar.0..ar.1] == src[br.0..br.1]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(src: &[u8]) -> SourceFile {
        SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.to_vec())
    }

    fn run(src: &str) -> Vec<(String, String, Vec<(usize, usize, String)>)> {
        let result = ruby_prism::parse(src.as_bytes());
        let mut offs = check(
            &file(src.as_bytes()),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            &Config::default(),
        );
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    o.edits
                        .iter()
                        .map(|e| (e.begin, e.end, e.replacement_str().into_owned()))
                        .collect(),
                )
            })
            .collect()
    }

    fn corrected(src: &str) -> String {
        let result = ruby_prism::parse(src.as_bytes());
        let offs = check(
            &file(src.as_bytes()),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            &Config::default(),
        );
        let mut edits: Vec<Edit> = offs.into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        let mut s = src.as_bytes().to_vec();
        for e in edits {
            s.splice(e.begin..e.end, e.replacement);
        }
        String::from_utf8(s).unwrap()
    }

    #[test]
    fn keys_each() {
        let o = run("foo.keys.each { |k| p k }");
        assert_eq!(o.len(), 1);
        assert_eq!(o[0].0, "keys.each");
        assert_eq!(o[0].1, "Use `each_key` instead of `keys.each`.");
        assert_eq!(
            corrected("foo&.values&.each { |v| p v }"),
            "foo&.each_value { |v| p v }"
        );
        assert_eq!(corrected("foo.keys.each(&:bar)"), "foo.each_key(&:bar)");
    }

    #[test]
    fn unused_args() {
        assert_eq!(
            corrected("foo.each { |k, unused| do_something(k) }"),
            "foo.each_key { |k| do_something(k) }"
        );
        assert_eq!(
            corrected("foo.each { |unused, v| do_something(v) }"),
            "foo.each_value { |v| do_something(v) }"
        );
        let o = run("foo.each { |k, (_, unused)| do_something(k) }");
        assert_eq!(
            o[0].1,
            "Use `each_key` instead of `each` and remove the unused `(_, unused)` block argument."
        );
        // A lone lvar body is not its own descendant.
        assert_eq!(run("foo.each { |k, v| v }").len(), 0);
        assert_eq!(run("foo.each { |k, v| v; k }").len(), 0);
        assert_eq!(run("foo.each { |k, v| [v] }").len(), 1);
        assert_eq!(run("v = 1; foo.each { |k, v| p(v:) }").len(), 1);
    }

    #[test]
    fn not_handleable() {
        assert!(run("foo.sort.each { |k, v| p v }").is_empty());
        assert!(run("[[1, 2]].each { |k, v| p v }").is_empty());
        assert!(run("foo.keys.each { |k| foo[k] = 1 }").is_empty());
        assert!(run("foo.keys.each { |k| a, foo[k] = 1, 2 }").is_empty());
        assert_eq!(run("foo.keys.each { |k| bar[k] = 1 }").len(), 1);
        assert!(run("foo('a').keys.each { |k| foo(\"a\")[k] = 1 }").is_empty());
        assert!(run("foo.keys.each { |k| foo()[k] = 1 }").is_empty());
        assert_eq!(run("foo.keys.each { |k| self.foo[k] = 1 }").len(), 1);
        assert_eq!(run("{}.keys.each { |k| p k }").len(), 1);
        assert!(run("Thread.current.keys.each { |k| p k }").is_empty());
        // Falls through to the arguments check.
        assert_eq!(run("Thread.current.keys.each { |k, v| p k }").len(), 1);
        assert_eq!(run("keys.each { |k, v| p k }").len(), 1);
    }

    #[test]
    fn legacy_encoding_receiver_is_transcoded() {
        let src = b"# encoding: iso-8859-1\ncaf\xe9.keys.each { |k| p k }\n";
        let result = ruby_prism::parse(src);
        let offs = check(
            &file(src),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            &Config::default(),
        );
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].message, "Use `each_key` instead of `keys.each`.");
        assert_eq!(
            offs[0].edits[0].replacement,
            "caf\u{e9}.each_key".as_bytes()
        );
    }
}
