//! `Style/MapIntoArray`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and collects every scope
//! in `after_leaving_scope`; the force runs before the cop's own walk, so
//! `on_block` sees all of them. An `each` block is reported when:
//!
//! * `each_block_with_push?`: it is an `any_block` whose Parser parent is a
//!   `begin`, `kwbegin` or plain `block`, on a `send` (not `csend`) of
//!   `each` without arguments to a receiver other than `self`, and its body
//!   is a lone `send` of `<<`/`push`/`append` to an `lvar` with exactly one
//!   argument that is not a splat, `*`, `...`, a lone `**` or a block-pass;
//! * `find_dest_var`: the variable whose references hold that `lvar` is the
//!   current one of its name in some scope's table (a variable replaced by
//!   a later declaration of the same name, `|_a, _a|`, is not found);
//! * either `offending_empty_array_tap?` (its declaration node's Parser
//!   grandparent is a `[].tap { |x| }` block whose body is this block), or
//!   its last assignment ending before the block is an empty-array `lvasgn`
//!   (`[]`, `Array[]`, `Array.new`, `Array.new([])`, `Array([])`) with the
//!   same Parser parent as the block, and exactly one reference and one
//!   assignment of the variable lie between the two.
//!
//! Parser-vs-Prism mapping: all of it lives in the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST, which gives this cop Parser's
//! parents, siblings, node types and ranges directly (multi-statement
//! bodies are `begin`, parentheses and `#{}` are `begin`, `begin ... end` is
//! `kwbegin`, `-> {}` is `(block (send nil :lambda) ...)`, `numblock` for
//! `_1` blocks and `itblock` for `it` blocks from target Ruby 3.4).
//!
//! The correction makes upstream's calls, and is skipped (offense not
//! correctable) when `return_value_used?`: walking up `begin`/`kwbegin`
//! parents while the block (or `begin`) is their last child, the value is
//! unused at the top level, in a `def` of `initialize` or a setter, a
//! block on `each`/`tap`, a `for` or an `ensure` (`void_context?`), and
//! used anywhere else. `remove_tap` (not `remove_assignment`) is taken
//! whenever the declaration node's grandparent is a `[].tap { |x| }` block,
//! even when the offense came from an assignment in that block's body (an
//! upstream quirk, reproduced).
//!
//! Upstream's joined cops share one VariableForce, so a hook error in
//! another joined cop (`Lint/UselessAssignment`'s NoMethodError on
//! `for (a, b), c in x`) stops the force and leaves this cop's scope list
//! partial for that file (`VariableForce::run_joined`); when it stopped
//! before any scope was left, `@scopes` is nil and every each-with-push
//! block raises `NoMethodError` in `find_dest_var`, reproduced as a cop
//! error at the block.

use super::mixins::variable_force::{
    Child, Hooks, NodeId, ScopeId, Tree, Type, VarId, VariableForce,
};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/MapIntoArray";

pub const COP: super::Cop = super::Cop {
    native: Some(&MapIntoArray),
    status: super::Status::Verified,
    notes: "on the shared VariableForce port, stopping with it on Lint/UselessAssignment's HookError (and raising upstream's NoMethodError when no scope was left); 0 diffs: spec corpus, real-world corpus own/default config (--only), PreferredMethods variants, -a/-A difftests, adversarial edge files at 2.6/2.7/3.4 (scopes, branches, loops, op-assign, masgn, rescue, patterns, tap/asgn paths, return value use, numbered/it blocks, CRLF, multibyte), binding(...) with childless Parser arguments",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MapIntoArray;

struct Configured {
    /// `new_method_name`.
    method: String,
}

impl super::NativeCop for MapIntoArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // config.for_cop('Style/CollectionMethods').dig('PreferredMethods', 'map') || 'map'
        let mut method = "map".to_string();
        if let Some(pm) = config
            .for_cop("Style/CollectionMethods")
            .and_then(|c| c.get("PreferredMethods"))
        {
            match pm {
                Value::Nil => {}
                Value::Hash(h) => match crate::config::value::hget(h, "map") {
                    None | Some(Value::Nil) | Some(Value::Bool(false)) => {}
                    Some(Value::Str(s)) => method = s.clone(),
                    Some(v) => {
                        return Err(format!("unsupported PreferredMethods map {}", v.to_s()));
                    }
                },
                v => return Err(format!("unsupported PreferredMethods {}", v.to_s())),
            }
        }
        Ok(Box::new(Configured { method }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let tree = file.variable_force_tree();
        check(file.source, &tree, self, Some(file))
    }
}

/// Upstream's only hook, `after_leaving_scope`: `(@scopes ||= []) << scope`.
struct Collect {
    scopes: Vec<ScopeId>,
}

impl<'pr> Hooks<'pr> for Collect {
    fn after_leaving_scope(&mut self, _vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        self.scopes.push(scope);
    }
}

fn check(
    source: &SourceFile,
    tree: &Tree<'_>,
    cfg: &Configured,
    file: Option<&super::FileContext<'_>>,
) -> Vec<Offense> {
    let mut collect = Collect { scopes: Vec::new() };
    let vf = match file {
        Some(file) => VariableForce::run_joined(tree, &mut collect, COP_NAME, file),
        None => VariableForce::run(tree, &mut collect),
    };
    // find_dest_var: `@scopes.lazy.filter_map { |s| s.variables[name] }`
    // (the current variable of each name), then the one referenced by the
    // `lvar`.
    let mut by_ref: HashMap<NodeId, VarId> = HashMap::new();
    for &scope in &collect.scopes {
        for &v in &vf.scopes[scope].variables {
            for r in &vf.variables[v].references {
                by_ref.entry(r.node).or_insert(v);
            }
        }
    }
    let c = Checker {
        source,
        t: tree,
        vf: &vf,
        by_ref,
        cfg,
    };
    let mut out = Vec::new();
    for n in 0..tree.nodes.len() {
        if !tree.ty(n).is_any_block() {
            continue;
        }
        if collect.scopes.is_empty()
            && let Some(file) = file
        {
            // The shared force stopped (`Lint/UselessAssignment`'s
            // HookError) before this cop left any scope: `@scopes` is still
            // nil, and `find_dest_var` raises for every each-with-push block.
            if c.each_block_with_push(n).is_some() {
                let begin = tree.range(n).0;
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(super::util::line0(source, begin) as u64 + 1),
                    column: Some(super::util::column(source, begin) as u64),
                    class: "NoMethodError".into(),
                    message: "undefined method `lazy' for nil".into(),
                });
            }
            continue;
        }
        if let Some(o) = c.on_block(n) {
            out.push(o);
        }
    }
    out
}

struct Checker<'a, 't, 'pr> {
    source: &'a SourceFile,
    t: &'t Tree<'pr>,
    vf: &'a VariableForce<'t, 'pr>,
    by_ref: HashMap<NodeId, VarId>,
    cfg: &'a Configured,
}

/// The parts of a matched `each` block.
struct Each {
    block: NodeId,
    send: NodeId,
    push: NodeId,
    recv: NodeId,
    arg: NodeId,
}

impl Checker<'_, '_, '_> {
    fn prism(&self, n: NodeId) -> Option<&Node<'_>> {
        self.t.nodes[n].prism.as_ref()
    }

    fn on_block(&self, node: NodeId) -> Option<Offense> {
        let t = self.t;
        let m = self.each_block_with_push(node)?;
        let v = *self.by_ref.get(&m.recv)?;
        let var = &self.vf.variables[v];
        let tap = self.empty_array_tap(var.declaration_node);
        // offending_empty_array_tap?
        let asgn = if tap.is_some_and(|tb| t.child(tb, 2) == Some(Child::Node(node))) {
            None
        } else {
            // find_closest_assignment
            let asgn = var
                .assignments
                .iter()
                .rev()
                .map(|&a| self.vf.assignments[a].node)
                .find(|&a| t.range(a).1 < t.range(node).0)?;
            if !self.empty_array_asgn(asgn) || !self.dest_used_only_for_mapping(node, v, asgn) {
                return None;
            }
            Some(asgn)
        };
        let corrector = if self.return_value_used(node) {
            None
        } else {
            self.correct(&m, v, tap, asgn).ok()
        };
        let (begin, end) = t.range(node);
        Some(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Use `{}` instead of `each` to map elements into an array.",
                self.cfg.method
            ),
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        })
    }

    /// `each_block_with_push?`.
    fn each_block_with_push(&self, node: NodeId) -> Option<Each> {
        let t = self.t;
        let parent = t.parent(node)?;
        if !matches!(t.ty(parent), Type::Begin | Type::Kwbegin | Type::Block) {
            return None;
        }
        // (send !{nil? self} :each)
        let send = t.child_node(node, 0)?;
        if t.ty(send) != Type::Send
            || t.nodes[send].name != b"each"
            || t.nodes[send].children.len() != 2
        {
            return None;
        }
        let r = t.child_node(send, 0)?;
        if matches!(self.prism(r), Some(Node::SelfNode { .. })) {
            return None;
        }
        // (send (lvar _) {:<< :push :append} #suitable_argument_node?)
        let push = t.child_node(node, 2)?;
        if t.ty(push) != Type::Send
            || !matches!(t.nodes[push].name, b"<<" | b"push" | b"append")
            || t.nodes[push].children.len() != 3
        {
            return None;
        }
        let recv = t.child_node(push, 0)?;
        if t.ty(recv) != Type::Lvar {
            return None;
        }
        let arg = t.child_node(push, 2)?;
        if !self.suitable_argument_node(arg) {
            return None;
        }
        Some(Each {
            block: node,
            send,
            push,
            recv,
            arg,
        })
    }

    /// `!{splat forwarded-restarg forwarded-args (hash (forwarded-kwrestarg)) block-pass}`.
    fn suitable_argument_node(&self, arg: NodeId) -> bool {
        let t = self.t;
        match t.ty(arg) {
            // `*a` and `*` (forwarded-restarg) are both `SplatNode`s.
            Type::Splat | Type::BlockPass => false,
            Type::Hash => {
                let kids: Vec<NodeId> = t.child_nodes(arg).collect();
                !(kids.len() == 1
                    && self
                        .prism(kids[0])
                        .and_then(|p| p.as_assoc_splat_node())
                        .is_some_and(|s| s.value().is_none()))
            }
            _ => !matches!(self.prism(arg), Some(Node::ForwardingArgumentsNode { .. })),
        }
    }

    /// `empty_array_tap`: `^^$(block (send (array) :tap) (args (arg _)) ...)`.
    fn empty_array_tap(&self, decl: NodeId) -> Option<NodeId> {
        let t = self.t;
        let gp = t.parent(t.parent(decl)?)?;
        if t.ty(gp) != Type::Block {
            return None;
        }
        let send = t.child_node(gp, 0)?;
        if t.ty(send) != Type::Send
            || t.nodes[send].name != b"tap"
            || t.nodes[send].children.len() != 2
        {
            return None;
        }
        let recv = t.child_node(send, 0)?;
        if t.ty(recv) != Type::Array || !t.nodes[recv].children.is_empty() {
            return None;
        }
        let args = t.child_node(gp, 1)?;
        if t.ty(args) != Type::Args || t.nodes[args].children.len() != 1 {
            return None;
        }
        let arg = t.child_node(args, 0)?;
        (t.ty(arg) == Type::Arg).then_some(gp)
    }

    /// `empty_array_asgn?`.
    fn empty_array_asgn(&self, asgn: NodeId) -> bool {
        let t = self.t;
        if t.ty(asgn) != Type::Lvasgn {
            return false;
        }
        let Some(value) = t.child_node(asgn, 1) else {
            return false;
        };
        match t.ty(value) {
            Type::Array => t.nodes[value].children.is_empty(),
            // A Parser `send`: a Prism call without `&.` or a literal block.
            Type::Send => self
                .prism(value)
                .and_then(|p| p.as_call_node())
                .is_some_and(|c| empty_array_call(&c)),
            _ => false,
        }
    }

    /// `dest_used_only_for_mapping?`.
    fn dest_used_only_for_mapping(&self, block: NodeId, v: VarId, asgn: NodeId) -> bool {
        let t = self.t;
        let (ab, ae) = t.range(asgn);
        let (bb, be) = t.range(block);
        let (rb, re) = (ab.min(bb), ae.max(be));
        let inside = |n: NodeId| {
            let (b, e) = t.range(n);
            b >= rb && e <= re
        };
        let var = &self.vf.variables[v];
        t.parent(asgn).is_some()
            && t.parent(asgn) == t.parent(block)
            && var.references.iter().filter(|r| inside(r.node)).count() == 1
            && var
                .assignments
                .iter()
                .filter(|&&a| inside(self.vf.assignments[a].node))
                .count()
                == 1
    }

    /// `return_value_used?`.
    fn return_value_used(&self, node: NodeId) -> bool {
        let t = self.t;
        let Some(parent) = t.parent(node) else {
            return false;
        };
        match t.ty(parent) {
            Type::Begin | Type::Kwbegin => {
                self.right_sibling(node).is_none() && self.return_value_used(parent)
            }
            // `DefNode#void_context?`
            Type::Def | Type::Defs => {
                let name = t.nodes[parent].name;
                let initialize = t.ty(parent) == Type::Def && name == b"initialize";
                let assignment =
                    name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=");
                !(initialize || assignment)
            }
            // `BlockNode#void_context?`
            Type::Block | Type::Numblock | Type::Itblock => !t
                .child_node(parent, 0)
                .is_some_and(|s| matches!(t.nodes[s].name, b"each" | b"tap")),
            Type::For | Type::Ensure => false,
            _ => true,
        }
    }

    /// `right_sibling` (a node, or `nil`).
    fn right_sibling(&self, node: NodeId) -> Option<Child<'_>> {
        let t = self.t;
        let p = t.parent(node)?;
        let i = t.sibling_index(node)?;
        t.child(p, i as isize + 1).filter(|c| *c != Child::Nil)
    }

    fn correct(
        &self,
        m: &Each,
        v: VarId,
        tap: Option<NodeId>,
        asgn: Option<NodeId>,
    ) -> Result<Corrector, crate::corrector::CorrectorError> {
        let t = self.t;
        let src = &self.source.raw;
        let mut k = Corrector::new(src.len());
        let (bb, be) = t.range(m.block);
        let (sb, se) = t.nodes[m.send].name_loc.unwrap_or(t.range(m.send));
        k.replace(sb, se, self.cfg.method.as_bytes())?;
        if let Some(tb) = tap {
            // remove_tap
            k.remove(t.range(tb).0, bb)?;
            if let Some((eb, ee)) = self.block_end(tb) {
                k.remove(space_left(src, eb), ee)?;
            }
        } else if let Some(a) = asgn {
            // remove_assignment
            let (ab, ae) = t.range(a);
            let ae = space_right(src, ae, true);
            let ae = space_right(src, ae, false);
            k.remove(ab, ae)?;
        }
        // correct_push_node
        let (pb, pe) = t.range(m.push);
        let (gb, ge) = t.range(m.arg);
        if matches!(t.nodes[m.arg].prism, Some(Node::KeywordHashNode { .. })) {
            k.wrap(gb, ge, "{ ", " }")?;
        }
        k.remove(pb, gb)?;
        k.remove(ge, pe)?;
        // correct_return_value_handling
        let name = self.vf.variables[v].name;
        if let Some(Child::Node(next)) = self.right_sibling(m.block)
            && t.ty(next) == Type::Lvar
            && t.nodes[next].name == name
        {
            let (nb, ne) = t.range(next);
            k.remove(space_left(src, nb), ne)?;
        }
        let (rb, re) = t.range(m.recv);
        let mut text = Vec::new();
        self.source.buffer_bytes(rb, re, &mut text);
        text.extend_from_slice(b" = ");
        k.insert_before(bb, be, text)?;
        Ok(k)
    }

    /// `block_node.loc.end` of a literal block.
    fn block_end(&self, block: NodeId) -> Option<(usize, usize)> {
        let send = self.t.child_node(block, 0)?;
        let call = self.prism(send)?.as_call_node()?;
        let lit = call.block()?.as_block_node()?;
        let l = lit.closing_loc();
        Some((l.start() as usize, l.end() as usize))
    }
}

/// `empty_array_asgn?`'s `send` values: `Array[]`, `Array.new`,
/// `Array.new([])`, `Array([])` (`Array` or `::Array`).
fn empty_array_call(call: &ruby_prism::CallNode<'_>) -> bool {
    if call.is_safe_navigation() || call.block().is_some() {
        return false;
    }
    let args: Vec<Node<'_>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    let empty_arr = |n: &Node<'_>| {
        n.as_array_node()
            .is_some_and(|a| a.elements().iter().next().is_none())
    };
    match call.receiver() {
        Some(r) if super::util::is_global_const(&r, &[b"Array"]) => match call.name().as_slice() {
            b"[]" => args.is_empty(),
            b"new" => args.is_empty() || (args.len() == 1 && empty_arr(&args[0])),
            _ => false,
        },
        None => call.name().as_slice() == b"Array" && args.len() == 1 && empty_arr(&args[0]),
        _ => false,
    }
}

/// `range_with_surrounding_space(side: :right)` end: spaces and tabs, then
/// newlines when `newlines` (a CRLF is one newline of the buffer).
fn space_right(s: &[u8], mut e: usize, newlines: bool) -> usize {
    while e < s.len() && matches!(s[e], b' ' | b'\t') {
        e += 1;
    }
    if !newlines {
        return e;
    }
    loop {
        if s.get(e) == Some(&b'\n') {
            e += 1;
        } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
            e += 2;
        } else {
            return e;
        }
    }
}

/// `range_with_surrounding_space(side: :left)` begin: spaces and tabs,
/// then newlines.
fn space_left(s: &[u8], mut b: usize) -> usize {
    while b > 0 && matches!(s[b - 1], b' ' | b'\t') {
        b -= 1;
    }
    while b > 0 && s[b - 1] == b'\n' {
        b -= 1;
        if b > 0 && s[b - 1] == b'\r' {
            b -= 1;
        }
    }
    b
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let tree = Tree::new(&result, src.as_bytes(), true);
        check(
            &file,
            &tree,
            &Configured {
                method: "map".into(),
            },
            None,
        )
    }

    fn corrected(src: &str) -> String {
        let offs = run(src);
        assert_eq!(offs.len(), 1, "{src:?}");
        let c = offs[0].corrector.as_ref().expect("correction");
        String::from_utf8(c.rewrite(src.as_bytes())).unwrap()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("dest = []\nsrc.each { |e| dest << e * 2 }\ndest\n").len(),
            1
        );
        assert_eq!(
            run("dest = []\nsrc.each { |e| dest << e; puts e }\n").len(),
            0
        );
        assert_eq!(run("dest = [1]\nsrc.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc.each { |e| dest << dest }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc&.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nself.each { |e| dest << e }\n").len(), 0);
        assert_eq!(run("dest = []\nsrc.each { |e| dest.push(*e) }\n").len(), 0);
        assert_eq!(
            run("[].tap { |dest| src.each { |e| dest << e } }\n").len(),
            1
        );
        assert_eq!(
            run("[].tap { |dest| src.each { |e| dest << e }; x }\n").len(),
            0
        );
        assert_eq!(
            run("def f\n  dest = []\n  src.each { |e| dest << e }\nend\n").len(),
            1
        );
        assert_eq!(run("dest = Array.new\nsrc.each { dest << _1 }\n").len(), 1);
        // `binding` with a childless first argument references every
        // accessible variable.
        assert_eq!(
            run("dest = []\nbinding(nil)\nsrc.each { |e| dest << e }\n1\n").len(),
            0
        );
    }

    #[test]
    fn corrections() {
        assert_eq!(
            corrected("dest = []\nsrc.each { |e| dest << e * 2 }\ndest\n"),
            "dest = src.map { |e| e * 2 }\n"
        );
        assert_eq!(
            corrected("[].tap do |dest|\n  src.each { |e| dest.push(a: e) }\nend\n"),
            "dest = src.map { |e| { a: e } }\n"
        );
        // The value of the last statement of a method is used.
        let offs = run("def f\n  dest = []\n  src.each { |e| dest << e }\nend\n");
        assert!(!offs[0].correctable);
    }
}
