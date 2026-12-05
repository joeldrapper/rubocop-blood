//! `Style/MapToHash`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports, on `to_h` sends (and `&.to_h`):
//!
//! * `$(call (any_block $(call _ {:map :collect}) ...) :to_h)`: a `to_h`
//!   without arguments whose receiver is a `map`/`collect` call without
//!   arguments carrying a literal block (any flavour);
//! * `$(call $(call _ {:map :collect} (block_pass sym)) :to_h)`: a `to_h`
//!   on `map(&:sym)`;
//!
//! unless the `to_h` itself has a literal block. The `to_h` send can also be
//! the receiver part of an op-assignment (`x.map { }.to_h ||= 1` is
//! `(or_asgn (send ... :to_h) ...)` in Parser, which `on_send` sees), so
//! Prism's `Call{Operator,Or,And}WriteNode` are checked too.
//!
//! The offense is on `map`'s selector. The correction removes `.to_h` with
//! the spaces and newlines before it (`range_with_surrounding_space(side:
//! :left)`), replaces `map`'s dot with `to_h`'s, `map` with `to_h`, and, for
//! a plain block (`block_type?`, not numblock/itblock) whose only argument
//! is `(mlhs (arg _)+)`, unwraps the parentheses of that argument.

use crate::config::{Config, CopConfig};
use crate::cops::util::offense;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    BlockNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, Location, Node,
    Visit,
};

pub const COP_NAME: &str = "Style/MapToHash";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MapToHash),
    notes: "0 diffs: copdiff, repo and spec-suite difftests, -a/-A on repos and mini corpus; edge cases (mlhs unwrap, op-assign, ::, CRLF, line breaks) checked.",
};

pub struct MapToHash;

#[derive(Debug, Clone)]
pub struct Cfg;

impl super::NativeCop for MapToHash {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), &file.source.raw)
    }
}

/// Runs the cop over one parsed file (`src` is the raw source Prism parsed).
pub fn check(root: &Node<'_>, src: &[u8]) -> Vec<Offense> {
    let mut v = Checker {
        src,
        offenses: Vec::new(),
    };
    v.visit(root);
    v.offenses
}

struct Checker<'s> {
    src: &'s [u8],
    offenses: Vec<Offense>,
}

/// The parts of a Parser `(send recv :to_h)` node the cop reads.
struct ToH<'pr> {
    receiver: Option<Node<'pr>>,
    dot: Option<Location<'pr>>,
    selector: Option<Location<'pr>>,
}

impl Checker<'_> {
    fn on_to_h(&mut self, to_h: ToH<'_>) {
        let Some(recv) = to_h.receiver else { return };
        let Some(map) = recv.as_call_node() else {
            return;
        };
        if !matches!(map.name().as_slice(), b"map" | b"collect") || map.arguments().is_some() {
            return;
        }
        let block = match map.block() {
            Some(b) => {
                if let Some(blk) = b.as_block_node() {
                    Some(blk)
                } else if let Some(arg) = b.as_block_argument_node() {
                    if !arg
                        .expression()
                        .is_some_and(|e| e.as_symbol_node().is_some())
                    {
                        return;
                    }
                    None
                } else {
                    return;
                }
            }
            None => return,
        };
        let (Some(dot), Some(selector), Some(map_sel)) =
            (to_h.dot, to_h.selector, map.message_loc())
        else {
            return;
        };
        let dot_src = dot.as_slice();
        let message = format!(
            "Pass a block to `to_h` instead of calling `{}{}to_h`.",
            String::from_utf8_lossy(map_sel.as_slice()),
            String::from_utf8_lossy(dot_src)
        );
        let edits = self.edits(
            dot_src,
            dot.start() as usize,
            selector.end() as usize,
            &map,
            block,
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            map_sel.start() as usize,
            map_sel.end() as usize,
            Some(edits),
        ));
    }

    fn edits(
        &self,
        to_h_dot: &[u8],
        removal_begin: usize,
        removal_end: usize,
        map: &CallNode<'_>,
        block: Option<BlockNode<'_>>,
    ) -> Vec<Edit> {
        let edit = |begin: usize, end: usize, replacement: &[u8]| Edit {
            begin,
            end,
            replacement: replacement.to_vec(),
            replacement_json: None,
        };
        let mut edits = vec![edit(self.left_space(removal_begin), removal_end, b"")];
        if let Some(map_dot) = map.call_operator_loc() {
            edits.push(edit(
                map_dot.start() as usize,
                map_dot.end() as usize,
                to_h_dot,
            ));
        }
        let sel = map.message_loc().expect("map has a selector");
        edits.push(edit(sel.start() as usize, sel.end() as usize, b"to_h"));
        if let Some(mlhs) = block.as_ref().and_then(destructuring_argument) {
            let (b, e) = (mlhs.start() as usize, mlhs.end() as usize);
            edits.push(edit(b, e, &self.src[b + 1..e - 1]));
        }
        // Upstream's corrector reports its edits in source order.
        edits.sort_by_key(|e| (e.begin, e.end));
        edits
    }

    /// `range_with_surrounding_space(side: :left)`'s begin: back over spaces
    /// and tabs, then over newlines (a raw `\r\n` is one newline in Parser's
    /// buffer).
    fn left_space(&self, mut pos: usize) -> usize {
        let src = self.src;
        while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && src[pos - 1] == b'\n' {
            pos -= 1;
            if pos > 0 && src[pos - 1] == b'\r' {
                pos -= 1;
            }
        }
        pos
    }
}

/// `(args $(mlhs (arg _)+))` on a plain block's arguments: the location of
/// the parenthesized parameter.
fn destructuring_argument<'pr>(block: &BlockNode<'pr>) -> Option<Location<'pr>> {
    let params = block.parameters()?.as_block_parameters_node()?;
    if params.locals().iter().next().is_some() {
        return None;
    }
    let p = params.parameters()?;
    let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
    if !(rest_ok
        && p.optionals().iter().next().is_none()
        && p.posts().iter().next().is_none()
        && p.keywords().iter().next().is_none()
        && p.keyword_rest().is_none()
        && p.block().is_none())
    {
        return None;
    }
    let mut req = p.requireds().iter();
    let mlhs = req.next()?.as_multi_target_node()?;
    if req.next().is_some() || mlhs.rest().is_some() || mlhs.rights().iter().next().is_some() {
        return None;
    }
    let mut n = 0;
    for l in mlhs.lefts().iter() {
        l.as_required_parameter_node()?;
        n += 1;
    }
    (n > 0).then(|| mlhs.location())
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"to_h" && node.arguments().is_none() && node.block().is_none()
        {
            self.on_to_h(ToH {
                receiver: node.receiver(),
                dot: node.call_operator_loc(),
                selector: node.message_loc(),
            });
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if node.read_name().as_slice() == b"to_h" {
            self.on_to_h(ToH {
                receiver: node.receiver(),
                dot: node.call_operator_loc(),
                selector: node.message_loc(),
            });
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        if node.read_name().as_slice() == b"to_h" {
            self.on_to_h(ToH {
                receiver: node.receiver(),
                dot: node.call_operator_loc(),
                selector: node.message_loc(),
            });
        }
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        if node.read_name().as_slice() == b"to_h" {
            self.on_to_h(ToH {
                receiver: node.receiver(),
                dot: node.call_operator_loc(),
                selector: node.message_loc(),
            });
        }
        ruby_prism::visit_call_and_write_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node(), src.as_bytes())
            .into_iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                let mut edits = o.edits.clone();
                edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
                for e in edits {
                    out.splice(e.begin..e.end, e.replacement);
                }
                (o.begin, o.end, o.message, String::from_utf8(out).unwrap())
            })
            .collect()
    }

    #[test]
    fn offenses_and_corrections() {
        let r = run("foo.map { |(k, v)| [k, v] }.to_h");
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].0, r[0].1), (4, 7));
        assert_eq!(
            r[0].2,
            "Pass a block to `to_h` instead of calling `map.to_h`."
        );
        assert_eq!(r[0].3, "foo.to_h { |k, v| [k, v] }");
        let r = run("foo&.collect(&:x)&.to_h");
        assert_eq!(r[0].3, "foo&.to_h(&:x)");
        let r = run("{a: 1}\n  .map { |k, v| [k, v] }\r\n  .to_h\n  .freeze");
        assert_eq!(r[0].3, "{a: 1}\n  .to_h { |k, v| [k, v] }\n  .freeze");
        assert_eq!(run("map { [_1, 1] }.to_h")[0].3, "to_h { [_1, 1] }");
        assert_eq!(run("x.map { |x| x }.to_h ||= 1").len(), 1);
    }

    #[test]
    fn no_offenses() {
        assert!(run("foo.map { |x| x }.to_h { |x| x }").is_empty());
        assert!(run("foo.map(1) { |x| x }.to_h").is_empty());
        assert!(run("foo.map(&x).to_h").is_empty());
        assert!(run("foo.map(&:\"a#{1}\").to_h").is_empty());
        assert!(run("(foo.map { |x| x }).to_h").is_empty());
        assert!(run("foo.map { |x| x }.to_h(1)").is_empty());
        assert!(run("foo.map { |x| x }.to_h(&b)").is_empty());
    }
}
