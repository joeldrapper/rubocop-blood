//! `Style/CombinableLoops`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_block` (also for `numblock` and
//! `itblock`) and `on_for`, comparing each loop with its `left_sibling`
//! inside a Parser `begin`. The Parser shapes are rebuilt from Prism:
//!
//! * A Parser `begin` with siblings is a `StatementsNode` with two or more
//!   statements (bodies, the program, parentheses, `#{}`), except the direct
//!   statements of a `begin ... end` without `rescue`/`ensure`, which are the
//!   children of a `kwbegin`. With `rescue`/`ensure` they are a `begin` inside
//!   the `rescue`/`ensure` node. A one-statement `StatementsNode` has no left
//!   sibling, so it never matters whether Parser calls its parent `begin`.
//! * `any_block` loops are `CallNode`s with a literal `BlockNode` (lambdas and
//!   `super` blocks never have an `each` name). `numblock` exists from Ruby
//!   2.7 and `itblock` from 3.4 under parser_prism; below that a numbered/`it` block is a plain
//!   block with empty `(args)`. A block's `body` is `nil` when Prism's is;
//!   it is `rescue`/`ensure` exactly when Prism's body is a `BeginNode`.
//! * `receiver` (`(any_block (call $_ ...) ...)`, so `&.` and `.` match) and
//!   the send's arguments compare with Parser `==` through `util::ParserEq`
//!   (with the target's `numblock` and `it_blocks`), so `a.map { |x| x }.each`
//!   equals `a.map {|x| x}.each`.
//!   `node.arguments == sibling.arguments` compares Parser `args` nodes
//!   (`ParserEq::block_params`: no `procarg0`, `|a|` equals `|a,|`, a
//!   trailing comma or `||` adds nothing); a numbered or `it` block's
//!   `arguments` is `[]`, never equal to an `args` node, and its
//!   `argument_list` is `_1.._max` or `[it]`.
//! * The `for` loop's `variable` and `collection` compare the same way; the
//!   variable is `lvasgn`/`ivasgn`/... or an `mlhs` (parentheses dropped,
//!   `ParserEq::target_sexp`).
//! * `loop_opening` of a block is Parser's `args` range (`|...|`, also `||`)
//!   for a plain block with parameters, else the `{`/`do`; of a `for`, its
//!   `do` or else its collection. `body.first_line` is the line of the first
//!   body statement. `comment_at_line` is the comment starting on that line.
//! * `range_with_surrounding_space` runs on the raw source: every step it
//!   takes here ends in `\s`, so `\r\n` needs no special casing.
//! * `enabled_lines?` is `FileContext::offense_enabled`.

use super::nodes::Kind;
use super::util::{BlockParams, ParserEq, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, BlockNode, CallNode, ForNode, Node, StatementsNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/CombinableLoops";
const MSG: &str = "Combine this loop with the previous loop.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CombinableLoops),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), -a/-A autocorrect (rails, mastodon, discourse, spec corpus), adversarial set at Ruby 2.6/2.7/3.3/3.4 (offenses and -A); no options",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct CombinableLoops;

/// Whether `_1` blocks are Parser `numblock`s (`itblock`s follow
/// `util::parser_it_blocks`).
struct Cfg {
    numblock: bool,
}

impl super::NativeCop for CombinableLoops {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters.
        let target = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: target >= 2.7,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        // `comment_index`: the last comment starting on each line wins.
        let mut comments = HashMap::new();
        for c in file.parse.comments() {
            let loc = c.location();
            comments.insert(
                file.source.line_index().line_of(loc.start() as usize),
                loc.as_slice(),
            );
        }
        let mut v = Checker {
            file,
            src: &file.source.raw,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: None,
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: self.numblock,
            },
            comments,
            kwbegin: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::BeginNode, Kind::StatementsNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_begin_node() {
                v.on_begin(&n);
            } else if let Some(n) = node.as_statements_node() {
                v.on_statements(&n);
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    eq: ParserEq<'a>,
    /// 0-based line to the text of the comment starting there.
    comments: HashMap<usize, &'a [u8]>,
    /// `StatementsNode`s (by range) that are a `kwbegin`'s children.
    kwbegin: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The call and its literal block, for a Parser `any_block` statement.
fn as_block<'pr>(n: &Node<'pr>) -> Option<(CallNode<'pr>, BlockNode<'pr>)> {
    let call = n.as_call_node()?;
    let block = literal_block(&call)?;
    Some((call, block))
}

/// Ruby's `\s`: `[ \t\r\n\f\v]`.
fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0c | 0x0b)
}

impl<'pr> Checker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    /// Parser `==` of a node.
    fn sexp(&self, n: Option<Node<'_>>) -> Option<Vec<u8>> {
        n.map(|n| self.eq.sexp(&n))
    }

    /// `node.parent&.begin_type?` for the statements, then both callbacks.
    fn check_statements(&mut self, list: &[Node<'pr>]) {
        for i in 1..list.len() {
            if as_block(&list[i]).is_some() {
                self.on_block(list, i);
            } else if let Some(f) = list[i].as_for_node() {
                self.on_for(list, i, &f);
            }
        }
    }

    fn on_block(&mut self, list: &[Node<'pr>], i: usize) {
        let (call, _) = as_block(&list[i]).expect("block");
        let name = call.name();
        let name = name.as_slice();
        if !(name.starts_with(b"each") || name.ends_with(b"_each")) {
            return;
        }
        if !self.combinable_looping_blocks(&list[i], &list[i - 1]) {
            return;
        }
        let (begin, end) = range(&list[i]);
        let mut o = offense(COP_NAME, Severity::Convention, MSG.into(), begin, end, None);
        if self.combinable_blocks(&list[i], &list[i - 1]) {
            let mut c = Corrector::new(self.src.len());
            self.combine_with_left_sibling(&mut c, list, i);
            self.correct_end_of_block(&mut c, list, i);
            // Never empty: the previous loop's closing is removed.
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    fn on_for(&mut self, list: &[Node<'pr>], i: usize, node: &ForNode<'pr>) {
        let Some(sibling) = list[i - 1].as_for_node() else {
            return;
        };
        if self.eq.sexp(&node.collection()) != self.eq.sexp(&sibling.collection()) {
            return;
        }
        if node.statements().is_none() || sibling.statements().is_none() {
            return;
        }
        let (begin, end) = range(&list[i]);
        let mut o = offense(COP_NAME, Severity::Convention, MSG.into(), begin, end, None);
        if self.combinable_fors(node, &sibling) {
            let mut c = Corrector::new(self.src.len());
            self.combine_with_left_sibling(&mut c, list, i);
            // Never empty: the previous loop's closing is removed.
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    /// `same_collection_looping_block?(node, sibling)`.
    fn same_collection_looping_block(&self, node: &Node<'pr>, sibling: &Node<'pr>) -> bool {
        let (Some((n, _)), Some((s, _))) = (as_block(node), as_block(sibling)) else {
            return false;
        };
        let args = |c: &CallNode<'_>| -> Vec<Vec<u8>> {
            c.arguments()
                .map(|a| a.arguments().iter().map(|x| self.eq.sexp(&x)).collect())
                .unwrap_or_default()
        };
        s.name().as_slice() == n.name().as_slice()
            && self.sexp(s.receiver()) == self.sexp(n.receiver())
            && args(&s) == args(&n)
    }

    /// `combinable_looping_blocks?(node, sibling)`.
    fn combinable_looping_blocks(&self, node: &Node<'pr>, sibling: &Node<'pr>) -> bool {
        self.same_collection_looping_block(node, sibling)
            && as_block(node).is_some_and(|(_, b)| b.body().is_some())
            && as_block(sibling).is_some_and(|(_, b)| b.body().is_some())
    }

    /// `combinable_blocks?(node, sibling)` (both have bodies).
    fn combinable_blocks(&self, node: &Node<'pr>, sibling: &Node<'pr>) -> bool {
        let (Some((_, nb)), Some((_, sb))) = (as_block(node), as_block(sibling)) else {
            return false;
        };
        if self.params(&nb) != self.params(&sb) {
            return false;
        }
        let (Some(nbody), Some(sbody)) = (nb.body(), sb.body()) else {
            return false;
        };
        // A `rescue`/`ensure` body (a `BeginNode`) makes the result false
        // whether or not a directive follows the opening.
        let Some(stmts) = nbody.as_statements_node() else {
            return false;
        };
        if self.directive_after_opening(self.block_opening(&nb).0, &stmts) {
            return false;
        }
        sbody.as_begin_node().is_none()
    }

    /// `combinable_fors?(node, sibling)`.
    fn combinable_fors(&self, node: &ForNode<'pr>, sibling: &ForNode<'pr>) -> bool {
        self.eq.target_sexp(&node.index()) == self.eq.target_sexp(&sibling.index())
            && !self.directive_after_opening(
                self.for_opening(node).0,
                &node.statements().expect("for body"),
            )
    }

    /// `directive_after_opening?` for an opening starting at `opening`.
    fn directive_after_opening(&self, opening: usize, body: &StatementsNode<'_>) -> bool {
        let opening_line = self.line(opening);
        let first = body
            .body()
            .iter()
            .next()
            .map_or(body.location().start(), |n| n.location().start());
        if opening_line == self.line(first as usize) {
            return false;
        }
        self.comments
            .get(&opening_line)
            .is_some_and(|text| start_with_marker(text))
    }

    /// `loop_opening` of a block.
    fn block_opening(&self, block: &BlockNode<'_>) -> (usize, usize) {
        if let (BlockParams::Args(_), Some(p)) = (self.params(block), block.parameters())
            && p.as_block_parameters_node().is_some()
        {
            return range(&p);
        }
        let l = block.opening_loc();
        (l.start() as usize, l.end() as usize)
    }

    /// `loop_opening` of a `for`.
    fn for_opening(&self, node: &ForNode<'_>) -> (usize, usize) {
        match node.do_keyword_loc() {
            Some(l) => (l.start() as usize, l.end() as usize),
            None => range(&node.collection()),
        }
    }

    /// The closing delimiter (`loc.end`) of a loop statement.
    fn loop_end(&self, n: &Node<'_>) -> (usize, usize) {
        let l = match (as_block(n), n.as_for_node()) {
            (Some((_, b)), _) => b.closing_loc(),
            (_, Some(f)) => f.end_keyword_loc(),
            _ => unreachable!("loop"),
        };
        (l.start() as usize, l.end() as usize)
    }

    fn combine_with_left_sibling(&self, c: &mut Corrector, list: &[Node<'pr>], i: usize) {
        let node = &list[i];
        let (node_begin, _) = range(node);
        // `closing_with_preceding_space(node.left_sibling, node)`.
        let (mut cb, ce) = self.loop_end(&list[i - 1]);
        let separate_lines = self.line(cb) != self.line(node_begin);
        while cb > 0
            && if separate_lines {
                is_ws(self.src[cb - 1])
            } else {
                matches!(self.src[cb - 1], b' ' | b'\t')
            }
        {
            cb -= 1;
        }
        let _ = c.remove(cb, ce);
        // `opening_with_following_space(node)`.
        let mut oe = match (as_block(node), node.as_for_node()) {
            (Some((_, b)), _) => self.block_opening(&b).1,
            (_, Some(f)) => self.for_opening(&f).1,
            _ => unreachable!("loop"),
        };
        while oe < self.src.len() && is_ws(self.src[oe]) {
            oe += 1;
        }
        let _ = c.remove(node_begin, oe);
    }

    fn correct_end_of_block(&self, c: &mut Corrector, list: &[Node<'pr>], i: usize) {
        if self.combined_with_right_sibling(list, i) {
            return;
        }
        let first = self.first_combined_block(list, i);
        let end_of_block: &[u8] = if self.loop_end(first).1 - self.loop_end(first).0 == 1
            && self.src[self.loop_end(first).0] == b'}'
        {
            b"}"
        } else {
            b" end"
        };
        let (eb, ee) = self.loop_end(&list[i]);
        let _ = c.remove(eb, ee);
        let (_, node_end) = range(&list[i]);
        let _ = c.insert_before(node_end, node_end, end_of_block);
    }

    fn enabled_lines(&self, n: &Node<'_>) -> bool {
        let (b, e) = range(n);
        self.file.enabled_lines(COP_NAME, b, e)
    }

    /// `combined_with_right_sibling?(node)`.
    fn combined_with_right_sibling(&self, list: &[Node<'pr>], i: usize) -> bool {
        let Some(sibling) = list.get(i + 1) else {
            return false;
        };
        let Some((_, sb)) = as_block(sibling) else {
            return false;
        };
        if !self.enabled_lines(sibling) {
            return false;
        }
        self.same_collection_looping_block(sibling, &list[i])
            && sb.body().is_some()
            && self.combinable_blocks(sibling, &list[i])
    }

    /// `first_combined_block(node)`.
    fn first_combined_block<'l>(&self, list: &'l [Node<'pr>], i: usize) -> &'l Node<'pr> {
        let mut j = i - 1;
        while j > 0
            && self.enabled_lines(&list[j])
            && self.combinable_looping_blocks(&list[j], &list[j - 1])
            && self.combinable_blocks(&list[j], &list[j - 1])
        {
            j -= 1;
        }
        &list[j]
    }

    /// Parser's `arguments`/`argument_list` of a block.
    fn params(&self, block: &BlockNode<'_>) -> BlockParams {
        self.eq.block_params(block.parameters())
    }
}

/// `DirectiveComment#start_with_marker?`: `/\A#\s*rubocop\s*:/`.
fn start_with_marker(text: &[u8]) -> bool {
    let skip = |s: &[u8]| {
        let k = s.iter().take_while(|&&b| is_ws(b)).count();
        s[k..].to_vec()
    };
    let Some(rest) = text.strip_prefix(b"#") else {
        return false;
    };
    let rest = skip(rest);
    let Some(rest) = rest.strip_prefix(b"rubocop") else {
        return false;
    };
    skip(rest).starts_with(b":")
}

impl Checker<'_, '_> {
    fn on_begin(&mut self, node: &BeginNode<'_>) {
        if node.rescue_clause().is_none()
            && node.ensure_clause().is_none()
            && let Some(s) = node.statements()
        {
            let l = s.location();
            self.kwbegin.insert((l.start() as usize, l.end() as usize));
        }
    }

    fn on_statements<'pr>(&mut self, node: &StatementsNode<'pr>) {
        let l = node.location();
        if !self
            .kwbegin
            .contains(&(l.start() as usize, l.end() as usize))
        {
            let list: Vec<Node<'pr>> = node.body().iter().collect();
            if list.len() >= 2 {
                self.check_statements(&list);
            }
        }
    }
}
