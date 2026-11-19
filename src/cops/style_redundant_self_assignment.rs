//! `Style/RedundantSelfAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks on the Parser gem's AST:
//!
//! * `on_lvasgn` (and `ivasgn`/`cvasgn`/`gvasgn`): a plain variable write
//!   whose value is a `send`/`csend` or a block on one, calling a method of
//!   `METHODS_RETURNING_SELF` on the variable itself. In Prism: a
//!   `{Local,Instance,Class,Global}VariableWriteNode` whose value is a
//!   `CallNode` (with or without a block) whose receiver is the matching
//!   read node with the same name. Op-assignments, multiple assignments and
//!   `rescue => e` have no `rhs` in Parser and are different Prism nodes.
//!   The offense is the `=`; the correction replaces the write with the
//!   value's source.
//! * `on_send`: an assignment method (`bar=`, `[]=`; not `==`/`!=`/`<=`/...)
//!   with exactly one argument (a `&blk` counts: Parser's `block_pass` is an
//!   argument), which is a call (not a block: a `CallNode` whose block, if
//!   any, is a `BlockArgumentNode`) of a returning-self method whose receiver
//!   is an argument-less, block-less call of the setter's name without `=`
//!   on a receiver equal to the setter's receiver. Parser's index nodes are
//!   off, so `foo[] = foo[].concat(x)` matches as `[]=`/`[]` sends. Equality
//!   is Parser's structural `==`, reproduced by [`same`].
//!   The offense is `loc.operator`, Prism's `equal_loc`. A setter written as
//!   a method call (`foo.[]=(foo.[].concat(x))`) has none: upstream's
//!   `add_offense(nil)` raises, the commissioner reports the error and the
//!   file gets no offense for that node. We add no offense there (the error
//!   message itself is not reproduced). The correction removes everything
//!   from the setter's start to its argument.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantSelfAssignment";
pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantSelfAssignment),
    status: super::Status::Ported,
    notes: "0 diffs: spec corpus, 9 real-world runs, scratch configs (Safe/SafeAutoCorrect/AutoCorrect, Ruby 2.7/3.4, CRLF, Latin-1); setters called as methods (`a.[]=(a.[].concat(x))`) crash upstream: no offense here, error not reproduced",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantSelfAssignment;

impl super::NativeCop for RedundantSelfAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner. `Offense#correction_safe` is
        // `safe_autocorrect?`: `cop_config.fetch('Safe', true) &&
        // cop_config.fetch('SafeAutoCorrect', true)` (`Safe: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, &file.parse.node());
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// `METHODS_RETURNING_SELF`.
const METHODS_RETURNING_SELF: &[&[u8]] = &[
    b"append",
    b"clear",
    b"collect!",
    b"compare_by_identity",
    b"concat",
    b"delete_if",
    b"fill",
    b"initialize_copy",
    b"insert",
    b"keep_if",
    b"map!",
    b"merge!",
    b"prepend",
    b"push",
    b"rehash",
    b"replace",
    b"reverse!",
    b"rotate!",
    b"shuffle!",
    b"sort!",
    b"sort_by!",
    b"transform_keys!",
    b"transform_values!",
    b"unshift",
    b"update",
];

/// `Node::COMPARISON_OPERATORS` that end with `=`.
const COMPARISONS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">="];

fn method_returning_self(name: &[u8]) -> bool {
    METHODS_RETURNING_SELF.contains(&name)
}

/// Runs the cop over one parsed file.
pub fn check(source: &crate::source::SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        buffer: std::cell::OnceCell::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
}

fn message(method: &[u8]) -> String {
    format!(
        "Redundant self assignment detected. Method `{}` modifies its receiver in place.",
        String::from_utf8_lossy(method)
    )
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    fn add(&mut self, op: &Location<'_>, method: &[u8], edit: Edit) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message(method),
            begin: op.start() as usize,
            end: op.end() as usize,
            correctable: true,
            edits: vec![edit],
            ..Default::default()
        });
    }

    /// `on_lvasgn` and its aliases. `receiver_name` is the name of the read
    /// node of the assignment's kind, if `value`'s receiver is one.
    fn on_asgn(
        &mut self,
        name: &[u8],
        node: &Location<'_>,
        op: &Location<'_>,
        value: &Node<'_>,
        read_name: fn(&Node<'_>) -> Option<Vec<u8>>,
    ) {
        // `rhs.type?(:any_block, :call)`: every Prism `CallNode` is a Parser
        // `send`/`csend`, or a block on one.
        let Some(rhs) = value.as_call_node() else {
            return;
        };
        let method = rhs.name().as_slice();
        if !method_returning_self(method) {
            return;
        }
        let Some(receiver) = rhs.receiver() else {
            return;
        };
        if read_name(&receiver).as_deref() != Some(name) {
            return;
        }
        let rl = rhs.location();
        let edit = Edit {
            begin: node.start() as usize,
            end: node.end() as usize,
            replacement: self.buffer_slice(rl.start() as usize, rl.end() as usize),
            replacement_json: None,
        };
        self.add(op, method, edit);
    }

    /// `on_send`/`on_csend`.
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        // `assignment_method?`
        if !name.ends_with(b"=") || COMPARISONS.contains(&name) {
            return;
        }
        // `(call %1 _ (call (call %1 %2) #method_returning_self? ...))`:
        // exactly one Parser argument, a call (not a block).
        if node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(arg) = args.iter().next().and_then(|a| a.as_call_node()) else {
            return;
        };
        if arg.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        if !method_returning_self(arg.name().as_slice()) {
            return;
        }
        let Some(inner) = arg.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if inner.arguments().is_some() || inner.block().is_some() {
            return;
        }
        let receiver_name = &name[..name.len() - 1];
        if inner.name().as_slice() != receiver_name {
            return;
        }
        if !same_opt(self.src, &node.receiver(), &inner.receiver()) {
            return;
        }
        // `node.loc.operator`: nil for a setter called as a method, where
        // upstream's `add_offense` raises.
        let Some(op) = node.equal_loc() else {
            return;
        };
        let edit = Edit {
            begin: node.location().start() as usize,
            end: arg.location().start() as usize,
            replacement: vec![],
            replacement_json: None,
        };
        self.add(&op, arg.name().as_slice(), edit);
    }
}

fn same_opt(src: &[u8], a: &Option<Node<'_>>, b: &Option<Node<'_>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => same(src, a, b),
        _ => false,
    }
}

fn source<'s>(src: &'s [u8], l: &Location<'_>) -> &'s [u8] {
    &src[l.start() as usize..l.end() as usize]
}

/// The Parser arguments of a call: Prism's arguments plus a `&blk`
/// (`block_pass`). `None` when the call has a literal block (Parser wraps
/// the call in a `block` node).
fn parser_args<'pr>(call: &CallNode<'pr>) -> Option<Vec<Node<'pr>>> {
    let mut v: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    match call.block() {
        None => {}
        Some(b) if b.as_block_argument_node().is_some() => v.push(b),
        Some(_) => return None,
    }
    Some(v)
}

/// Parser's structural node equality (`Node#==`: same type and children),
/// for the Prism nodes a receiver usually is; other nodes are equal when
/// they are the same kind of Prism node with the same source.
fn same(src: &[u8], a: &Node<'_>, b: &Node<'_>) -> bool {
    if std::mem::discriminant(a) != std::mem::discriminant(b) {
        return false;
    }
    match (a, b) {
        (Node::SelfNode { .. }, _)
        | (Node::NilNode { .. }, _)
        | (Node::TrueNode { .. }, _)
        | (Node::FalseNode { .. }, _) => true,
        (Node::LocalVariableReadNode { .. }, _) => {
            let (a, b) = (
                a.as_local_variable_read_node().unwrap(),
                b.as_local_variable_read_node().unwrap(),
            );
            a.name().as_slice() == b.name().as_slice()
        }
        (Node::InstanceVariableReadNode { .. }, _) => {
            let (a, b) = (
                a.as_instance_variable_read_node().unwrap(),
                b.as_instance_variable_read_node().unwrap(),
            );
            a.name().as_slice() == b.name().as_slice()
        }
        (Node::ClassVariableReadNode { .. }, _) => {
            let (a, b) = (
                a.as_class_variable_read_node().unwrap(),
                b.as_class_variable_read_node().unwrap(),
            );
            a.name().as_slice() == b.name().as_slice()
        }
        (Node::GlobalVariableReadNode { .. }, _) => {
            let (a, b) = (
                a.as_global_variable_read_node().unwrap(),
                b.as_global_variable_read_node().unwrap(),
            );
            a.name().as_slice() == b.name().as_slice()
        }
        (Node::ConstantReadNode { .. }, _) => {
            let (a, b) = (
                a.as_constant_read_node().unwrap(),
                b.as_constant_read_node().unwrap(),
            );
            a.name().as_slice() == b.name().as_slice()
        }
        (Node::ConstantPathNode { .. }, _) => {
            // `(const PARENT :Name)`, `(const (cbase) :Name)` for `::Name`.
            let (a, b) = (
                a.as_constant_path_node().unwrap(),
                b.as_constant_path_node().unwrap(),
            );
            a.name().map(|n| n.as_slice()) == b.name().map(|n| n.as_slice())
                && same_opt(src, &a.parent(), &b.parent())
        }
        (Node::IntegerNode { .. }, _) => {
            let (a, b) = (a.as_integer_node().unwrap(), b.as_integer_node().unwrap());
            a.value().to_u32_digits() == b.value().to_u32_digits()
        }
        (Node::FloatNode { .. }, _) => {
            a.as_float_node().unwrap().value() == b.as_float_node().unwrap().value()
        }
        (Node::StringNode { .. }, _) => {
            // A one-line, non-heredoc literal is `(str VALUE)`; others
            // (`dstr` per line, heredocs) are compared by source.
            let (sa, sb) = (a.as_string_node().unwrap(), b.as_string_node().unwrap());
            let plain = |s: &ruby_prism::StringNode<'_>| {
                !s.opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"<<"))
                    && !source(src, &s.location()).contains(&b'\n')
            };
            if plain(&sa) && plain(&sb) {
                sa.unescaped() == sb.unescaped()
            } else {
                source(src, &a.location()) == source(src, &b.location())
            }
        }
        (Node::SymbolNode { .. }, _) => {
            let (sa, sb) = (a.as_symbol_node().unwrap(), b.as_symbol_node().unwrap());
            let plain =
                |s: &ruby_prism::SymbolNode<'_>| !source(src, &s.location()).contains(&b'\n');
            if plain(&sa) && plain(&sb) {
                sa.unescaped() == sb.unescaped()
            } else {
                source(src, &a.location()) == source(src, &b.location())
            }
        }
        (Node::ParenthesesNode { .. }, _) => {
            let (a, b) = (
                a.as_parentheses_node().unwrap(),
                b.as_parentheses_node().unwrap(),
            );
            same_opt(src, &a.body(), &b.body())
        }
        (Node::StatementsNode { .. }, _) => {
            let (a, b) = (
                a.as_statements_node().unwrap().body(),
                b.as_statements_node().unwrap().body(),
            );
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| same(src, &x, &y))
        }
        (Node::BlockArgumentNode { .. }, _) => {
            let (a, b) = (
                a.as_block_argument_node().unwrap(),
                b.as_block_argument_node().unwrap(),
            );
            same_opt(src, &a.expression(), &b.expression())
        }
        (Node::CallNode { .. }, _) => {
            let (ca, cb) = (a.as_call_node().unwrap(), b.as_call_node().unwrap());
            if ca.name().as_slice() != cb.name().as_slice()
                || ca.is_safe_navigation() != cb.is_safe_navigation()
                || !same_opt(src, &ca.receiver(), &cb.receiver())
            {
                return false;
            }
            match (parser_args(&ca), parser_args(&cb)) {
                (Some(x), Some(y)) => {
                    x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| same(src, p, q))
                }
                (None, None) => source(src, &a.location()) == source(src, &b.location()),
                _ => false,
            }
        }
        _ => source(src, &a.location()) == source(src, &b.location()),
    }
}

fn lvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_local_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn ivar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_instance_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn cvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_class_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn gvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_global_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            lvar_name,
        );
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            ivar_name,
        );
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            cvar_name,
        );
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            gvar_name,
        );
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(&file, &result.node());
        crate::offense::sort(&mut offs);
        offs
    }

    /// (offense source, start, message method) of each offense.
    fn offenses(src: &str) -> Vec<(usize, String)> {
        run(src)
            .into_iter()
            .map(|o| (o.begin, src[o.begin..o.end].to_string()))
            .collect()
    }

    fn corrected(src: &str) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    #[test]
    fn variables() {
        for (src, fixed) in [
            ("foo = foo.concat(ary)\n", "foo.concat(ary)\n"),
            ("@foo = @foo.concat(ary)\n", "@foo.concat(ary)\n"),
            ("@@foo = @@foo.concat(ary)\n", "@@foo.concat(ary)\n"),
            ("$foo = $foo.concat(ary)\n", "$foo.concat(ary)\n"),
            ("foo = foo&.concat(ary)\n", "foo&.concat(ary)\n"),
            ("foo = foo.delete_if { true }\n", "foo.delete_if { true }\n"),
            ("a = a.map!(&:x)\n", "a.map!(&:x)\n"),
            ("a = a.map! do\r\n1\r\nend\r\n", "a.map! do\n1\nend\r\n"),
        ] {
            assert_eq!(offenses(src).len(), 1, "{src}");
            assert_eq!(corrected(src), fixed);
        }
        let o = run("foo = foo.concat(ary)\n");
        assert_eq!(
            o[0].message,
            "Redundant self assignment detected. Method `concat` modifies its receiver in place."
        );
        assert_eq!((o[0].begin, o[0].end), (4, 5));
    }

    #[test]
    fn variables_accepted() {
        for src in [
            "foo = bar.concat(ary)\n",
            "foo = concat(ary)\n",
            "@foo = foo.concat(ary)\n",
            "foo = foo.map(&:x)\n",
            "foo ||= foo.concat(x)\n",
            "foo = (foo.concat x)\n",
            "foo = foo.concat(x) rescue nil\n",
        ] {
            assert_eq!(offenses(src), vec![], "{src}");
        }
    }

    #[test]
    fn setters() {
        for (src, fixed) in [
            (
                "other.foo = other.foo.concat(ary)\n",
                "other.foo.concat(ary)\n",
            ),
            (
                "other&.foo = other&.foo&.concat(ary)\n",
                "other&.foo&.concat(ary)\n",
            ),
            ("foo[] = foo[].concat(x)\n", "foo[].concat(x)\n"),
            ("a().b = a.b().concat(1)\n", "a.b().concat(1)\n"),
            ("1.c = 0x1.c.push(1)\n", "0x1.c.push(1)\n"),
            ("\"a\".c = 'a'.c.push(1)\n", "'a'.c.push(1)\n"),
            ("A::B.c = A::B.c.push(1)\n", "A::B.c.push(1)\n"),
            ("x.y = x.y.map!(&:z)\n", "x.y.map!(&:z)\n"),
        ] {
            assert_eq!(offenses(src).len(), 1, "{src}");
            assert_eq!(corrected(src), fixed);
        }
    }

    #[test]
    fn setters_accepted() {
        for src in [
            "self.foo = foo.concat(ary)\n",
            "self.foo = foo&.concat(ary)\n",
            "self.foo = bar.concat(ary)\n",
            "foo[1] = foo[1].concat(x)\n",
            "foo.bar = foo.bar.map! { |x| x }\n",
            "foo.bar = foo.bar(&b).concat(x)\n",
            "foo.bar = foo.bar.concat(x), 2\n",
            "foo.bar = (foo.bar.concat x)\n",
            "::A.c = A.c.push(1)\n",
            "a&.b.c = a.b.c.push(1)\n",
            "foo.[]=(foo.[].concat(x))\n",
            "foo == foo.concat(x)\n",
        ] {
            assert_eq!(offenses(src), vec![], "{src}");
        }
    }
}
