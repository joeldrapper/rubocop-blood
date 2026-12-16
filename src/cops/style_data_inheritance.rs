//! `Style/DataInheritance`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_class`: a class whose Parser `parent_class`
//! is `(send (const {nil? cbase} :Data) :define ...)` or a `block` (not a
//! `numblock`/`itblock`) of that send, and whose body defines no constant
//! (`each_node(:casgn, :class, :module)`, the body itself included). In
//! Prism the parent class is the `ClassNode`'s superclass: a `CallNode`
//! (not `&.`) named `define` on `Data`/`::Data`, with no literal block or
//! with a block whose parameters make it a Parser `block` (`_1` is always a
//! `numblock` at the cop's minimum target Ruby 3.2, `it` is an `itblock`
//! from 3.4). A `&blk` is a `block_pass` argument of the send. A
//! parenthesized superclass is a `begin`, which never matches. A Parser
//! `casgn` is any Prism constant write, operator write or target
//! (`A, B = ...`, `rescue => A`, `for A in ...`), plain or with a path.
//! `minimum_target_ruby_version 3.2` is applied by the runner.
//!
//! The offense is the parent class (with its block). The correction removes
//! `class` with the spaces and tabs on both sides of it
//! (`range_with_surrounding_space(newlines: false)`, side `:both`, so the
//! class's indentation goes too), replaces `<` with `=` and then
//! (`correct_parent`):
//! - a block: replaces a `{` with `do` and removes the closing `}`/`end`
//!   with the spaces and tabs around it;
//! - an empty class body: removes from the end of the send to the end of the
//!   class on one line, else the whole line of `end`;
//! - otherwise inserts ` do` after the send (also after an unparenthesized
//!   send with arguments, which upstream leaves as is).
//!
//! `range_with_surrounding_space(newlines: false)` only steps over spaces and
//! tabs, so a `\r` of a CRLF stops it as the `\n` of Parser's normalized
//! buffer does.

use super::util::{BlockKind, block_kind, is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, ClassNode, Node, Visit};

pub const COP_NAME: &str = "Style/DataInheritance";
const MSG: &str =
    "Don't extend an instance initialized by `Data.define`. Use a block to customize the class.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DataInheritance),
    notes: "0 diffs: spec corpus (9 offenses), real repos src+default (6, in discourse), \
            TargetRubyVersion 3.4/3.3+SafeAutoCorrect/3.1 variants, 43 adversarial cases \
            (3.4 and 3.3, incl. -a/-A output); difftest -a, -A and specs -A (9 corrected)",
};

pub struct DataInheritance;

struct Cfg {
    /// Parser emits `numblock` for `_1` blocks (target Ruby 2.7+).
    numblock: bool,
    /// Parser emits `itblock` for `it` blocks (target Ruby 3.4+).
    itblock: bool,
    /// `safe_autocorrect?`.
    safe: bool,
}

impl super::NativeCop for DataInheritance {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(&file.source.raw, &file.parse.node(), self);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

fn check(src: &[u8], root: &Node<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut v = Visitor {
        src,
        cfg,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Visitor<'a> {
    src: &'a [u8],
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
        if !self.data_define(&call) {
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

    /// `data_define?`.
    fn data_define(&self, call: &CallNode<'_>) -> bool {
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
            && call.name().as_slice() == b"define"
            && call
                .receiver()
                .is_some_and(|r| is_global_const(&r, &[b"Data"]))
    }

    fn correction(&self, node: &ClassNode<'_>, call: &CallNode<'_>) -> Option<Corrector> {
        let src = self.src;
        let mut c = Corrector::new(src.len());
        let kw = node.class_keyword_loc();
        let kw_begin = skip_spaces_left(src, kw.start() as usize);
        let kw_end = skip_spaces_right(src, kw.end() as usize);
        c.remove(kw_begin, kw_end).ok()?;
        let op = node.inheritance_operator_loc()?;
        c.replace(op.start() as usize, op.end() as usize, "=")
            .ok()?;

        if let Some(block) = call.block().and_then(|b| b.as_block_node()) {
            let open = block.opening_loc();
            if open.as_slice() == b"{" {
                c.replace(open.start() as usize, open.end() as usize, "do")
                    .ok()?;
            }
            let close = block.closing_loc();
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
        } else {
            let (b, e) = send_range(call);
            c.insert_after(b, e, " do").ok()?;
        }
        Some(c)
    }
}

/// `range_with_surrounding_space(newlines: false)` to the right: past spaces
/// and tabs.
fn skip_spaces_right(src: &[u8], mut pos: usize) -> usize {
    while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
        pos += 1;
    }
    pos
}

/// The same to the left (clamped at the start of the source, as upstream's
/// `move_pos` is).
fn skip_spaces_left(src: &[u8], mut pos: usize) -> usize {
    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    pos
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
        check(src.as_bytes(), &result.node(), &cfg)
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
    fn corrects_sends() {
        assert_eq!(
            fixed("class Person < Data.define(:a, :b)\n  def x; end\nend\n"),
            "Person = Data.define(:a, :b) do\n  def x; end\nend\n"
        );
        assert_eq!(
            fixed("class Person < ::Data.define\n  def x; end\nend\n"),
            "Person = ::Data.define do\n  def x; end\nend\n"
        );
        // Unparenthesized arguments are left as they are.
        assert_eq!(
            fixed("class P < Data.define :a, &b\n  x\nend\n"),
            "P = Data.define :a, &b do\n  x\nend\n"
        );
        // The class's indentation goes with `class`.
        assert_eq!(
            fixed("module M\n  class P < Data.define(:a)\n    x\n  end\nend\n"),
            "module M\nP = Data.define(:a) do\n    x\n  end\nend\n"
        );
    }

    #[test]
    fn corrects_empty_bodies() {
        assert_eq!(
            fixed("class P < Data.define(:a); end\n"),
            "P = Data.define(:a)\n"
        );
        assert_eq!(
            fixed("class P < Data.define(:a)\nend\n"),
            "P = Data.define(:a)\n"
        );
        assert_eq!(
            fixed("class P < Data.define(:a)\nend"),
            "P = Data.define(:a)\n"
        );
    }

    #[test]
    fn corrects_blocks() {
        assert_eq!(
            fixed("class P < Data.define(:a) { def age = 42 }\nend\n"),
            "P = Data.define(:a) do def age = 42\nend\n"
        );
        assert_eq!(
            fixed("class P < Data.define(:a) { }\nend\n"),
            "P = Data.define(:a) do\nend\n"
        );
        assert_eq!(
            fixed("class P < Data.define(:a) do end\nend\n"),
            "P = Data.define(:a) do\nend\n"
        );
    }

    #[test]
    fn block_kinds_follow_target_ruby() {
        let src = "class P < Data.define(:a) { _1 }\nend\n";
        assert!(run_at(src, 3.4).is_empty());
        let src = "class P < Data.define(:a) { it }\nend\n";
        assert!(run_at(src, 3.4).is_empty());
        assert_eq!(run_at(src, 3.3).len(), 1);
    }

    #[test]
    fn ignores_constant_definitions_and_other_parents() {
        for src in [
            "class P < Data.define(:a)\n  X = 1\nend\n",
            "class P < Data.define(:a)\n  if x\n    A::X ||= 1\n  end\nend\n",
            "class P < Data.define(:a)\n  module M; end\nend\n",
            "class P < Data.define(:a)\n  class Q; end\nend\n",
            "class P < Data&.define(:a)\nend\n",
            "class P < Foo::Data.define(:a)\nend\n",
            "class P < (Data.define(:a))\nend\n",
            "class P < Data.new(:a)\nend\n",
            "class P < Data\nend\n",
            "P = Data.define(:a)\n",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
