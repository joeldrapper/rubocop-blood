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
//!   2.7 and `itblock` from 3.4; below that a numbered/`it` block is a plain
//!   block with empty `(args)`. A block's `body` is `nil` when Prism's is;
//!   it is `rescue`/`ensure` exactly when Prism's body is a `BeginNode`.
//! * `receiver` (`(any_block (call $_ ...) ...)`, so `&.` and `.` match) and
//!   the send's arguments compare with Parser `==` through `util::ParserEq`;
//!   calls, with their literal blocks, are taken apart here (`ParserEq`
//!   compares a block by its source text), so `a.map { |x| x }.each` equals
//!   `a.map {|x| x}.each`. Other nodes `ParserEq` has no case for still
//!   compare by source text.
//!   `node.arguments == sibling.arguments` compares Parser `args` nodes, built
//!   here from Prism's parameters (no `procarg0`: `|a|` equals `|a,|`, a
//!   trailing comma or `||` adds nothing); a numbered or `it` block's
//!   `arguments` is `[]`, never equal to an `args` node, and its
//!   `argument_list` is `_1.._max` or `[it]`.
//! * The `for` loop's `variable` and `collection` compare the same way; the
//!   variable is `lvasgn`/`ivasgn`/... or an `mlhs` (parentheses dropped).
//! * `loop_opening` of a block is Parser's `args` range (`|...|`, also `||`)
//!   for a plain block with parameters, else the `{`/`do`; of a `for`, its
//!   `do` or else its collection. `body.first_line` is the line of the first
//!   body statement. `comment_at_line` is the comment starting on that line.
//! * `range_with_surrounding_space` runs on the raw source: every step it
//!   takes here ends in `\s`, so `\r\n` needs no special casing.
//! * `enabled_lines?` is `FileContext::offense_enabled`.

use super::util::{ParserEq, literal_block, offense, parser_args, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, BlockNode, CallNode, ForNode, Node, StatementsNode, Visit};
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

/// Which Prism blocks are Parser `numblock`s and `itblock`s.
struct Cfg {
    numblock: bool,
    itblock: bool,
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
            itblock: config.it_block(),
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
            cfg: self,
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
            },
            comments,
            kwbegin: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Parser's view of a block's parameters (`arguments`/`argument_list`).
#[derive(PartialEq)]
enum Params {
    /// A `block`'s `args` node.
    Args(Vec<u8>),
    /// A `numblock` with its highest numbered parameter.
    Num(u8),
    /// An `itblock`.
    It,
}

struct Checker<'a, 'f> {
    cfg: &'a Cfg,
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

    fn sexp(&self, n: Option<Node<'_>>) -> Option<Vec<u8>> {
        n.map(|n| self.sx(&n))
    }

    /// Parser `==` of a node: `ParserEq`, except that calls (and the
    /// literal blocks `ParserEq` compares by source text) are taken apart
    /// here, so `foo.map { |x| x }.each` equals `foo.map {|x| x}.each`.
    fn sx(&self, n: &Node<'_>) -> Vec<u8> {
        let Some(c) = n.as_call_node() else {
            return self.eq.sexp(n);
        };
        if self.eq.fold_signed_numeric && signed_numeric(&c).is_some() {
            return self.eq.sexp(n);
        }
        let mut out = vec![];
        let block = literal_block(&c);
        if let Some(b) = &block {
            out.extend_from_slice(b"(block ");
            match self.params(b) {
                Params::Args(a) => out.extend(a),
                Params::Num(m) => out.extend_from_slice(format!("(num {m})").as_bytes()),
                Params::It => out.extend_from_slice(b"(it)"),
            }
            out.push(b' ');
            match b.body() {
                None => out.extend_from_slice(b"nil"),
                Some(body) => match body.as_statements_node() {
                    Some(st) if st.body().len() == 1 => {
                        out.extend(self.sx(&st.body().iter().next().expect("statement")));
                    }
                    Some(st) => {
                        out.extend_from_slice(b"(begin");
                        for x in &st.body() {
                            out.push(b' ');
                            out.extend(self.sx(&x));
                        }
                        out.push(b')');
                    }
                    None => out.extend(self.eq.sexp(&body)),
                },
            }
            out.push(b' ');
        }
        out.extend_from_slice(if c.is_safe_navigation() {
            b"(csend "
        } else {
            b"(send "
        });
        match c.receiver() {
            Some(r) => out.extend(self.sx(&r)),
            None => out.extend_from_slice(b"nil"),
        }
        let name = c.name();
        out.extend_from_slice(format!(" {}:", name.as_slice().len()).as_bytes());
        out.extend_from_slice(name.as_slice());
        for a in parser_args(c.arguments(), c.block()) {
            out.push(b' ');
            out.extend(self.sx(&a));
        }
        out.push(b')');
        if block.is_some() {
            out.push(b')');
        }
        out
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
        if self.sx(&node.collection()) != self.sx(&sibling.collection()) {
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
                .map(|a| a.arguments().iter().map(|x| self.sx(&x)).collect())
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
        self.target(&node.index()) == self.target(&sibling.index())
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
        if let (Params::Args(_), Some(p)) = (self.params(block), block.parameters())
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
        self.file.offense_enabled(COP_NAME, b, e)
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
    fn params(&self, block: &BlockNode<'_>) -> Params {
        let mut out = b"(args".to_vec();
        match block.parameters() {
            Some(p) if p.as_numbered_parameters_node().is_some() => {
                if self.cfg.numblock {
                    return Params::Num(p.as_numbered_parameters_node().unwrap().maximum());
                }
            }
            Some(p) if p.as_it_parameters_node().is_some() => {
                if self.cfg.itblock {
                    return Params::It;
                }
            }
            Some(p) => {
                if let Some(bp) = p.as_block_parameters_node() {
                    if let Some(ps) = bp.parameters() {
                        self.parameters(&ps, &mut out);
                    }
                    for l in &bp.locals() {
                        self.param(&l, &mut out);
                    }
                }
            }
            None => {}
        }
        out.push(b')');
        Params::Args(out)
    }

    fn parameters(&self, ps: &ruby_prism::ParametersNode<'_>, out: &mut Vec<u8>) {
        for n in &ps.requireds() {
            self.param(&n, out);
        }
        for n in &ps.optionals() {
            self.param(&n, out);
        }
        if let Some(n) = ps.rest() {
            self.param(&n, out);
        }
        for n in &ps.posts() {
            self.param(&n, out);
        }
        for n in &ps.keywords() {
            self.param(&n, out);
        }
        if let Some(n) = ps.keyword_rest() {
            self.param(&n, out);
        }
        if let Some(n) = ps.block() {
            self.param(&n, out);
        }
    }

    /// One Parser argument node (none for an implicit rest, `|a,|`).
    fn param(&self, n: &Node<'_>, out: &mut Vec<u8>) {
        let name = |out: &mut Vec<u8>, tag: &str, id: Option<ruby_prism::ConstantId<'_>>| {
            out.extend_from_slice(format!(" ({tag}").as_bytes());
            if let Some(id) = id {
                let id = id.as_slice();
                out.extend_from_slice(format!(" {}:", id.len()).as_bytes());
                out.extend_from_slice(id);
            }
        };
        if let Some(p) = n.as_required_parameter_node() {
            name(out, "arg", Some(p.name()));
        } else if let Some(p) = n.as_optional_parameter_node() {
            name(out, "optarg", Some(p.name()));
            out.push(b' ');
            out.extend(self.eq.sexp(&p.value()));
        } else if let Some(p) = n.as_rest_parameter_node() {
            name(out, "restarg", p.name());
        } else if let Some(p) = n.as_required_keyword_parameter_node() {
            name(out, "kwarg", Some(p.name()));
        } else if let Some(p) = n.as_optional_keyword_parameter_node() {
            name(out, "kwoptarg", Some(p.name()));
            out.push(b' ');
            out.extend(self.eq.sexp(&p.value()));
        } else if let Some(p) = n.as_keyword_rest_parameter_node() {
            name(out, "kwrestarg", p.name());
        } else if n.as_no_keywords_parameter_node().is_some() {
            name(out, "kwnilarg", None);
        } else if let Some(p) = n.as_block_parameter_node() {
            name(out, "blockarg", p.name());
        } else if let Some(p) = n.as_block_local_variable_node() {
            name(out, "shadowarg", Some(p.name()));
        } else if let Some(m) = n.as_multi_target_node() {
            name(out, "mlhs", None);
            for x in &m.lefts() {
                self.param(&x, out);
            }
            if let Some(r) = m.rest() {
                self.param(&r, out);
            }
            for x in &m.rights() {
                self.param(&x, out);
            }
        } else if let Some(s) = n.as_splat_node() {
            // `*a` inside a destructuring parameter.
            let id = s
                .expression()
                .and_then(|e| e.as_required_parameter_node())
                .map(|r| r.name());
            name(out, "restarg", id);
        } else if n.as_implicit_rest_node().is_some() {
            return;
        } else {
            name(out, "?", None);
            out.extend_from_slice(n.location().as_slice());
        }
        out.push(b')');
    }

    /// Parser's node for a `for` loop's variable.
    fn target(&self, n: &Node<'_>) -> Vec<u8> {
        let mut out = vec![];
        self.target_into(n, &mut out);
        out
    }

    fn target_into(&self, n: &Node<'_>, out: &mut Vec<u8>) {
        let named = |out: &mut Vec<u8>, tag: &str, id: &[u8]| {
            out.extend_from_slice(format!("({tag} {}:", id.len()).as_bytes());
            out.extend_from_slice(id);
        };
        if let Some(t) = n.as_local_variable_target_node() {
            named(out, "lvasgn", t.name().as_slice());
        } else if let Some(t) = n.as_instance_variable_target_node() {
            named(out, "ivasgn", t.name().as_slice());
        } else if let Some(t) = n.as_class_variable_target_node() {
            named(out, "cvasgn", t.name().as_slice());
        } else if let Some(t) = n.as_global_variable_target_node() {
            named(out, "gvasgn", t.name().as_slice());
        } else if let Some(m) = n.as_multi_target_node() {
            out.extend_from_slice(b"(mlhs");
            for x in m.lefts().iter().chain(m.rest()).chain(m.rights().iter()) {
                out.push(b' ');
                self.target_into(&x, out);
            }
        } else if let Some(s) = n.as_splat_node() {
            out.extend_from_slice(b"(splat");
            if let Some(e) = s.expression() {
                out.push(b' ');
                self.target_into(&e, out);
            }
        } else if n.as_implicit_rest_node().is_some() {
            out.extend_from_slice(b"(implicit");
        } else {
            named(out, "?", n.location().as_slice());
        }
        out.push(b')');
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

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        if node.rescue_clause().is_none()
            && node.ensure_clause().is_none()
            && let Some(s) = node.statements()
        {
            let l = s.location();
            self.kwbegin.insert((l.start() as usize, l.end() as usize));
        }
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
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
        ruby_prism::visit_statements_node(self, node);
    }
}
