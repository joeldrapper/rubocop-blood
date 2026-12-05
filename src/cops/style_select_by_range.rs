//! `Style/SelectByRange`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_send`/`on_csend` for `select`,
//! `filter`, `find_all`, `reject`, `find` and `detect`:
//!
//! * the call must be the send of a literal block (`node.block_node`), whose
//!   body is not a `begin` (several statements, or one parenthesized one);
//! * the receiver must not look like a hash: a hash literal, `Hash.new` /
//!   `Hash[]` (any `Hash` constant, `send` or `csend`), a `Hash.new { }`
//!   block (a plain `block` only, not a numblock or itblock), any
//!   `to_h`/`to_hash` call (with or without a receiver), or `ENV`/`::ENV`;
//! * the block is `(block call (args (arg x)) body)` (one plain argument;
//!   `|x,|` is the same Parser shape), a numblock using only `_1`
//!   (Ruby >= 2.7) or an itblock (Ruby >= 3.4), and the body is
//!   `x.between?(a, b)` (`send`, exactly two Parser arguments of any kind)
//!   or `(range).cover?(x)` / `include?(x)` (the receiver a range or a
//!   parenthesized range), optionally negated with `!`/`not` (the negated
//!   expression may be wrapped in one pair of parentheses), with `x` the
//!   block's own argument;
//! * the offense covers the whole block; the correction replaces the
//!   selector through the block's end with `grep(range)`/`grep_v(range)`,
//!   plus `.first` for `find`/`detect` (`between?` builds the range from its
//!   two arguments' sources, joined with `..`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

use super::util::{BlockKind, block_kind, literal_block, parser_args};

pub const COP_NAME: &str = "Style/SelectByRange";

pub const COP: super::Cop = super::Cop {
    native: Some(&SelectByRange),
    status: super::Status::Ported,
    notes: "0 diffs: spec corpus (88 offenses; -a/-A), real-world corpus src+default (offenses, -a/-A; no offenses there), \
            edge cases (block/numblock/itblock, csend, hash receivers, negations, CRLF, UTF-8, heredocs, nested clobbering) \
            under Ruby 2.6/2.7/3.3/3.4 targets; `between?` accepts any two Parser arguments (splats, block passes, \
            keyword hashes), whose sources build the corrected range, as upstream",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SelectByRange;

struct Configured {
    ruby: f64,
}

impl super::NativeCop for SelectByRange {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            ruby: config.target_ruby_version(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

const SELECT_METHODS: &[&[u8]] = &[b"select", b"filter", b"find_all"];
const FIND_METHODS: &[&[u8]] = &[b"find", b"detect"];

/// The range check found in a block body.
struct RangeCheck<'pr> {
    negated: bool,
    /// The `between?` or `cover?`/`include?` send (negation unwrapped).
    inner: CallNode<'pr>,
}

/// A Parser `send` (not `csend`, not wrapped in a literal block).
fn plain_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    (!c.is_safe_navigation() && literal_block(&c).is_none()).then_some(c)
}

/// The single child of a Parser `begin` for parentheses: `(expr)`.
fn paren_single<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let p = node.as_parentheses_node()?;
    let body = p.body()?;
    match body.as_statements_node() {
        Some(s) => {
            let list = s.body();
            if list.len() != 1 {
                return None;
            }
            list.iter().next()
        }
        None => Some(body),
    }
}

/// `(lvar name)`: the name of a local variable read (`it` in an itblock is
/// `(lvar :it)` in the Parser AST upstream builds for Ruby >= 3.4).
fn lvar_name<'pr>(node: &Node<'pr>) -> Option<Vec<u8>> {
    if let Some(l) = node.as_local_variable_read_node() {
        return Some(l.name().as_slice().to_vec());
    }
    node.as_it_local_variable_read_node()
        .map(|_| b"it".to_vec())
}

fn is_range(node: &Node<'_>) -> bool {
    node.as_range_node().is_some()
}

/// `(send (lvar name) :between? _ _)` or
/// `(send {range (begin range)} {:cover? :include?} (lvar name))`.
fn range_check_call<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<CallNode<'pr>> {
    let c = plain_send(node)?;
    let recv = c.receiver()?;
    let args = parser_args(c.arguments(), c.block());
    match c.name().as_slice() {
        b"between?" => {
            (args.len() == 2 && lvar_name(&recv).is_some_and(|n| n == name)).then_some(c)
        }
        b"cover?" | b"include?" => {
            let range_recv = is_range(&recv) || paren_single(&recv).is_some_and(|n| is_range(&n));
            (range_recv && args.len() == 1 && lvar_name(&args[0]).is_some_and(|n| n == name))
                .then_some(c)
        }
        _ => None,
    }
}

/// The range check in `body`, possibly negated: `(send X :!)` with `X` the
/// check or `(begin check)`.
fn range_check<'pr>(body: &Node<'pr>, name: &[u8]) -> Option<RangeCheck<'pr>> {
    if let Some(inner) = range_check_call(body, name) {
        return Some(RangeCheck {
            negated: false,
            inner,
        });
    }
    let not = plain_send(body)?;
    if not.name().as_slice() != b"!" || !parser_args(not.arguments(), not.block()).is_empty() {
        return None;
    }
    let recv = not.receiver()?;
    let operand = if recv.as_parentheses_node().is_some() {
        paren_single(&recv)?
    } else {
        recv
    };
    Some(RangeCheck {
        negated: true,
        inner: range_check_call(&operand, name)?,
    })
}

impl Checker<'_, '_> {
    fn kind(&self, block: &BlockNode<'_>) -> BlockKind {
        match block_kind(block) {
            BlockKind::Numblock if self.cfg.ruby >= 2.7 => BlockKind::Numblock,
            BlockKind::Itblock if self.cfg.ruby >= 3.4 => BlockKind::Itblock,
            _ => BlockKind::Block,
        }
    }

    fn text(&self, node: &Node<'_>) -> String {
        let l = node.location();
        self.file
            .source
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let method = node.name().as_slice();
        let is_select = SELECT_METHODS.contains(&method);
        let is_find = FIND_METHODS.contains(&method);
        if !is_select && !is_find && method != b"reject" {
            return;
        }
        let Some(sel) = node.message_loc() else {
            return;
        };
        let Some(block) = literal_block(node) else {
            return;
        };
        if let Some(recv) = node.receiver()
            && self.receiver_allowed(&recv)
        {
            return;
        }
        let Some(check) = self.extract_check(&block) else {
            return;
        };
        let negated = check.negated;
        let (grep, suffix) = match (is_select, is_find) {
            (true, _) => (if negated { "grep_v" } else { "grep" }, ""),
            (_, true) => (if negated { "grep_v" } else { "grep" }, ".first"),
            _ => (if negated { "grep" } else { "grep_v" }, ""),
        };
        let replacement = if suffix.is_empty() {
            grep.to_string()
        } else {
            format!("{grep}(...){suffix}")
        };
        let message = format!(
            "Prefer `{replacement}` to `{}` with a range check.",
            String::from_utf8_lossy(method)
        );
        let range_literal = self.find_range(&check.inner);
        let begin = node.location().start() as usize;
        let end = node.location().end() as usize;
        let edit = Edit {
            begin: sel.start() as usize,
            end: block.location().end() as usize,
            replacement: format!("{grep}({range_literal}){suffix}").into_bytes(),
            replacement_json: None,
        };
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// `receiver_allowed?`: `hash_type? || creates_hash? || env_const?`.
    fn receiver_allowed(&self, node: &Node<'_>) -> bool {
        if node.as_hash_node().is_some() {
            return true;
        }
        if super::util::is_global_const(node, &[b"ENV"]) {
            return true;
        }
        let Some(c) = node.as_call_node() else {
            return false;
        };
        let hash_const = || c.receiver().is_some_and(|r| is_hash_const(&r));
        match literal_block(&c) {
            // `(call (const _ :Hash) {:new :[]} ...)`, `(call _ {:to_h :to_hash} ...)`.
            None => match c.name().as_slice() {
                b"new" | b"[]" => hash_const(),
                b"to_h" | b"to_hash" => true,
                _ => false,
            },
            // `(block (call (const _ :Hash) :new ...) ...)`: a plain block only.
            Some(b) => {
                self.kind(&b) == BlockKind::Block && c.name().as_slice() == b"new" && hash_const()
            }
        }
    }

    /// `extract_send_node`: the block's argument and its range check on it.
    fn extract_check<'pr>(&self, block: &BlockNode<'pr>) -> Option<RangeCheck<'pr>> {
        // A body that is a Parser `begin` (several statements or `(expr)`)
        // never matches; `rescue`/`ensure` bodies are a `BeginNode`.
        let stmts = block.body()?.as_statements_node()?;
        let list = stmts.body();
        if list.len() != 1 {
            return None;
        }
        let body = list.iter().next()?;
        let name: Vec<u8> = match self.kind(block) {
            BlockKind::Numblock => {
                let n = block.parameters()?.as_numbered_parameters_node()?;
                if n.maximum() != 1 {
                    return None;
                }
                b"_1".to_vec()
            }
            BlockKind::Itblock => b"it".to_vec(),
            BlockKind::Block => self.single_arg(block)?,
        };
        range_check(&body, &name)
    }

    /// `(args (arg $_))`: exactly one plain argument (`|x|` or `|x,|`).
    fn single_arg(&self, block: &BlockNode<'_>) -> Option<Vec<u8>> {
        let bp = block.parameters()?.as_block_parameters_node()?;
        if bp.locals().len() != 0 {
            return None;
        }
        let p = bp.parameters()?;
        if p.optionals().len() != 0
            || p.posts().len() != 0
            || p.keywords().len() != 0
            || p.keyword_rest().is_some()
            || p.block().is_some()
            || p.rest()
                .is_some_and(|r| r.as_implicit_rest_node().is_none())
            || p.requireds().len() != 1
        {
            return None;
        }
        let req = p.requireds().iter().next()?;
        Some(req.as_required_parameter_node()?.name().as_slice().to_vec())
    }

    /// `find_range`: `min..max` from `between?`'s arguments, or the range
    /// receiver's source (parentheses unwrapped).
    fn find_range(&self, inner: &CallNode<'_>) -> String {
        if inner.name().as_slice() == b"between?" {
            let args = parser_args(inner.arguments(), inner.block());
            return format!("{}..{}", self.text(&args[0]), self.text(&args[1]));
        }
        let recv = inner.receiver().expect("matched a range receiver");
        let range = paren_single(&recv).unwrap_or(recv);
        self.text(&range)
    }
}

/// `(const _ :Hash)`: a `Hash` constant under any scope.
fn is_hash_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Hash";
    }
    node.as_constant_path_node()
        .is_some_and(|p| p.name().is_some_and(|n| n.as_slice() == b"Hash"))
}
