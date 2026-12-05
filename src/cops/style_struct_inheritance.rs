//! `Style/StructInheritance`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_class`: a class whose Parser `parent_class`
//! is `(send (const {nil? cbase} :Struct) :new ...)` or a `block` (not a
//! `numblock`/`itblock`) of that send, and whose body defines no constant
//! (`each_node(:casgn, :class, :module)`, the body itself included). In
//! Prism the parent class is the `ClassNode`'s superclass: a `CallNode`
//! (not `&.`) named `new` on `Struct`/`::Struct`, with no literal block or
//! with a `{ }` block whose parameters make it a Parser `block` (`_1` is a
//! `numblock` from target Ruby 2.7, `it` an `itblock` from 3.4). A Parser
//! `casgn` is any Prism constant write, operator write or target
//! (`A, B = ...`, `rescue => A`, `for A in ...`), plain or with a path.
//!
//! The offense is the parent class (with its block). The correction removes
//! `class` and the spaces and tabs after it, replaces `<` with `=` and then
//! (`correct_parent`):
//! - a block: replaces `{` with `do` (`{` and the spaces after it with `do `
//!   when more of the block follows on that line) and removes `}` with the
//!   spaces and tabs around it;
//! - an empty class body: removes from the end of the send to the end of the
//!   class on one line, else the whole line of `end`;
//! - an unparenthesized send with arguments: replaces from the end of `new`
//!   to the end of the send with `(<arguments' sources joined by ", ">) do`
//!   (a `&blk` is an argument);
//! - otherwise inserts ` do` after the send.
//!
//! `range_with_surrounding_space(newlines: false)` only steps over spaces and
//! tabs, so a `\r` of a CRLF stops it as the `\n` of Parser's normalized
//! buffer does.

use super::util::{BlockKind, block_kind, is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, ClassNode, Node, Visit};

pub const COP_NAME: &str = "Style/StructInheritance";
const MSG: &str =
    "Don't extend an instance initialized by `Struct.new`. Use a block to customize the struct.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StructInheritance),
    notes: "0 diffs: spec corpus, 10 corpus variants, -a/-A (corpus + spec mini corpus), \
            fixtures for SafeAutoCorrect true/false, TargetRubyVersion 2.6/3.3/3.4 (_1/it \
            blocks), csend, ::Struct, Struct::new, brace/do/empty/one-line bodies, constant \
            definitions (casgn, op-asgn, masgn, rescue/for targets, nested class/module), \
            unparenthesized args (splat, kwargs, &blk, heredoc, xstr, dstr, %-literals), \
            directives, CRLF, no final newline, ISO-8859-1 and Shift_JIS sources",
};

pub struct StructInheritance;

struct Cfg {
    /// Parser emits `numblock` for `_1` blocks (target Ruby 2.7+).
    numblock: bool,
    /// Parser emits `itblock` for `it` blocks (target Ruby 3.4+).
    itblock: bool,
    /// `safe_autocorrect?`.
    safe: bool,
}

impl super::NativeCop for StructInheritance {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        let truthy = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, &file.parse.node(), self);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

fn check(source: &SourceFile, root: &Node<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut v = Visitor {
        src: &source.raw,
        source,
        cfg,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Visitor<'a> {
    src: &'a [u8],
    source: &'a SourceFile,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.on_class(node);
        ruby_prism::visit_class_node(self, node);
    }
}

impl Visitor<'_> {
    fn on_class(&mut self, node: &ClassNode<'_>) {
        let Some(parent) = node.superclass() else {
            return;
        };
        let Some(call) = parent.as_call_node() else {
            return;
        };
        if !self.struct_constructor(&call) {
            return;
        }
        if let Some(body) = node.body()
            && defines_constants(&body)
        {
            return;
        }
        let loc = parent.location();
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            loc.start() as usize,
            loc.end() as usize,
            Some(vec![]),
        );
        if let Some(c) = self.correction(node, &call) {
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    /// `struct_constructor?`.
    fn struct_constructor(&self, call: &CallNode<'_>) -> bool {
        if let Some(b) = call.block().and_then(|b| b.as_block_node()) {
            let plain = match block_kind(&b) {
                BlockKind::Block => true,
                BlockKind::Numblock => !self.cfg.numblock,
                BlockKind::Itblock => !self.cfg.itblock,
            };
            if !plain {
                return false;
            }
        }
        !call.is_safe_navigation()
            && call.name().as_slice() == b"new"
            && call
                .receiver()
                .is_some_and(|r| is_global_const(&r, &[b"Struct"]))
    }

    fn correction(&self, node: &ClassNode<'_>, call: &CallNode<'_>) -> Option<Corrector> {
        let src = self.src;
        let mut c = Corrector::new(src.len());
        let kw = node.class_keyword_loc();
        let kw_end = skip_spaces_right(src, kw.end() as usize);
        c.remove(kw.start() as usize, kw_end).ok()?;
        let op = node.inheritance_operator_loc()?;
        c.replace(op.start() as usize, op.end() as usize, "=")
            .ok()?;

        if let Some(block) = call.block().and_then(|b| b.as_block_node()) {
            let open = block.opening_loc();
            let close = block.closing_loc();
            let (ob, oe) = (open.start() as usize, open.end() as usize);
            if open.as_slice() == b"{" {
                let range_end = skip_spaces_right(src, oe);
                if block_content_follows(src, range_end, close.start() as usize) {
                    c.replace(ob, range_end, "do ").ok()?;
                } else {
                    c.replace(ob, oe, "do").ok()?;
                }
            }
            let b = skip_spaces_left(src, close.start() as usize);
            let e = skip_spaces_right(src, close.end() as usize);
            c.remove(b, e).ok()?;
        } else if node.body().is_none() {
            let (_, send_end) = send_range(call);
            let class_loc = node.location();
            let (cb, ce) = (class_loc.start() as usize, class_loc.end() as usize);
            if !src[cb..ce].contains(&b'\n') {
                c.remove(send_end, ce).ok()?;
            } else {
                let end_kw = node.end_keyword_loc();
                let (b, e) = whole_lines(src, end_kw.start() as usize, end_kw.end() as usize);
                c.remove(b, e).ok()?;
            }
        } else if let Some(args) = unparenthesized_args(call) {
            // `source` of each argument: re-encoded to UTF-8, CRLF as LF.
            let mut text = b"(".to_vec();
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    text.extend_from_slice(b", ");
                }
                let l = a.location();
                self.source
                    .buffer_bytes(l.start() as usize, l.end() as usize, &mut text);
            }
            text.extend_from_slice(b") do");
            let selector_end = call.message_loc()?.end() as usize;
            let (_, send_end) = send_range(call);
            c.replace(selector_end, send_end, text).ok()?;
        } else {
            let (b, e) = send_range(call);
            c.insert_after(b, e, " do").ok()?;
        }
        Some(c)
    }
}

/// `unparenthesized_struct_new?`: the Parser arguments (a `&blk` included)
/// of a send without parentheses, when it has any.
fn unparenthesized_args<'pr>(call: &CallNode<'pr>) -> Option<Vec<Node<'pr>>> {
    if call.opening_loc().is_some() {
        return None;
    }
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    (!args.is_empty()).then_some(args)
}

/// `range_with_surrounding_space(newlines: false)` to the right: past spaces
/// and tabs.
fn skip_spaces_right(src: &[u8], mut pos: usize) -> usize {
    while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
        pos += 1;
    }
    pos
}

/// The same to the left.
fn skip_spaces_left(src: &[u8], mut pos: usize) -> usize {
    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    pos
}

/// `block_content_follows?`: the range `{` + spaces does not reach the
/// closing brace and does not end its line (Parser's buffer has `\n` for
/// `\r\n`).
fn block_content_follows(src: &[u8], range_end: usize, close_begin: usize) -> bool {
    if range_end == close_begin {
        return false;
    }
    match src.get(range_end) {
        None | Some(b'\n') => false,
        Some(b'\r') => src.get(range_end + 1) != Some(&b'\n'),
        Some(_) => true,
    }
}

/// `range_by_whole_lines(range, include_final_newline: true)`, clipped to
/// the source.
fn whole_lines(src: &[u8], begin: usize, end: usize) -> (usize, usize) {
    let start = src[..begin]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    let stop = match src[end..].iter().position(|&b| b == b'\n') {
        Some(i) => end + i + 1,
        None => src.len(),
    };
    (start, stop)
}

/// `defines_constants?`: whether the body holds a Parser `casgn`, `class`
/// or `module` node.
fn defines_constants(body: &Node<'_>) -> bool {
    let mut f = ConstantFinder { found: false };
    f.visit(body);
    f.found
}

struct ConstantFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for ConstantFinder {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if is_definition(&node) {
            self.found = true;
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if is_definition(&node) {
            self.found = true;
        }
    }
}

fn is_definition(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::ConstantWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantTargetNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathTargetNode { .. }
            | Node::ClassNode { .. }
            | Node::ModuleNode { .. }
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_at(src: &str, ruby: f64) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let cfg = Cfg {
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
            safe: false,
        };
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&source, &result.node(), &cfg)
            .into_iter()
            .map(|o| {
                let fixed = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect()
    }

    fn run(src: &str) -> Vec<(String, String)> {
        run_at(src, 3.4)
    }

    fn fixed(src: &str) -> String {
        let r = run(src);
        assert_eq!(r.len(), 1, "{src:?}");
        r[0].1.clone()
    }

    #[test]
    fn corrects_parenthesized_send() {
        assert_eq!(
            fixed("class Person < Struct.new(:a, :b)\n  def x; end\nend\n"),
            "Person = Struct.new(:a, :b) do\n  def x; end\nend\n"
        );
        assert_eq!(
            fixed("class Person < ::Struct.new\n  def x; end\nend\n"),
            "Person = ::Struct.new do\n  def x; end\nend\n"
        );
    }

    #[test]
    fn corrects_unparenthesized_send() {
        assert_eq!(
            fixed("class Person < Struct.new :a, :b # c\n  def x; end\nend\n"),
            "Person = Struct.new(:a, :b) do # c\n  def x; end\nend\n"
        );
        assert_eq!(
            fixed("class P < Struct.new :a, &b\n  x\nend\n"),
            "P = Struct.new(:a, &b) do\n  x\nend\n"
        );
    }

    #[test]
    fn corrects_empty_bodies() {
        assert_eq!(
            fixed("class P < Struct.new(:a); end\n"),
            "P = Struct.new(:a)\n"
        );
        assert_eq!(
            fixed("class P < Struct.new(:a)\nend\n"),
            "P = Struct.new(:a)\n"
        );
        assert_eq!(
            fixed("class P < Struct.new(:a)\nend"),
            "P = Struct.new(:a)\n"
        );
    }

    #[test]
    fn corrects_blocks() {
        assert_eq!(
            fixed("class P < Struct.new(:a) { |x| x }\n  y\nend\n"),
            "P = Struct.new(:a) do |x| x\n  y\nend\n"
        );
        assert_eq!(
            fixed("class P < Struct.new(:a) {}\nend\n"),
            "P = Struct.new(:a) do\nend\n"
        );
        assert_eq!(
            fixed("class P < Struct.new(:a) {  \n def x; end\n}\nend\n"),
            "P = Struct.new(:a) do  \n def x; end\n\nend\n"
        );
    }

    #[test]
    fn block_kinds_follow_target_ruby() {
        let src = "class P < Struct.new(:a) { _1 }\nend\n";
        assert!(run_at(src, 3.4).is_empty());
        assert_eq!(run_at(src, 2.6).len(), 1);
        let src = "class P < Struct.new(:a) { it }\nend\n";
        assert!(run_at(src, 3.4).is_empty());
        assert_eq!(run_at(src, 3.3).len(), 1);
    }

    #[test]
    fn ignores_constant_definitions_and_other_parents() {
        for src in [
            "class P < Struct.new(:a)\n  X = 1\nend\n",
            "class P < Struct.new(:a)\n  A::X ||= 1\nend\n",
            "class P < Struct.new(:a)\n  def m; [1].each { class << self; end }; end\n  module M; end\nend\n",
            "class P < Struct.new(:a)\n  def m; rescue => e; end\n  class Q; end\nend\n",
            "class P < Struct.new(:a)\n  X, y = 1, 2\nend\n",
            "class P < Struct&.new(:a)\nend\n",
            "class P < Foo::Struct.new(:a)\nend\n",
            "class P < (Struct.new(:a))\nend\n",
            "class P < Struct.build(:a)\nend\n",
            "class P < Struct\nend\n",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
        assert_eq!(
            run("class P < Struct.new(:a)\n  class << self; def x; end; end\nend\n").len(),
            1
        );
    }
}
