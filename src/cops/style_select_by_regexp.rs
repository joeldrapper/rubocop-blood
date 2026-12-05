//! `Style/SelectByRegexp`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks, in `on_send`/`on_csend`, a
//! `select`/`filter`/`find_all`/`reject` call with a literal block whose
//! single-expression body (not a Parser `begin`, so no parenthesized body)
//! is a regexp match on the block's argument:
//!
//! * `block` with exactly one plain argument (`|x|`, also `|x,|`),
//!   `numblock` using only `_1`, or `itblock` (`it`, Ruby >= 3.4);
//! * the body is `(send _ {:match? :=~ :!~} _)`, a `match-with-lvasgn`
//!   (Parser turns `/re/ =~ x`, a static regexp literal on the left of the
//!   operator, into one even without named captures), or a `!`/`not` of a
//!   `match?`/`=~` send or `match-with-lvasgn`, optionally parenthesized;
//! * the match uses the block's variable as receiver or (last) argument.
//!
//! Hash-like receivers (hash literal, `Hash.new`/`Hash[]`, `Hash.new` with a
//! plain block, `to_h`/`to_hash`, `ENV`) are skipped, as are `match?` calls
//! without a receiver, `filter` below Ruby 2.6 and `grep_v` replacements at
//! Ruby <= 2.2. The offense covers the whole block; the correction replaces
//! selector..block end with `grep(re)`/`grep_v(re)`. Upstream's
//! `find_regexp` quirk is kept: in a numblock/itblock, any local variable
//! receiver makes the argument the "regexp" (`y =~ _1` corrects to
//! `grep(_1)`).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

use super::util::{BlockKind, block_kind, literal_block};

pub const COP_NAME: &str = "Style/SelectByRegexp";

pub const COP: super::Cop = super::Cop {
    native: Some(&SelectByRegexp),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec+default+src (295), difftest repos/specs, autocorrect -a/-A repos+minicorpus (474); default/* at Ruby 2.2 and 3.4 parser_prism; edge file (negations, block-arg shapes, numblock/itblock, hash/ENV receivers, heredoc, CRLF, multibyte) at Ruby 2.0-3.4, prism, SafeAutoCorrect true",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SelectByRegexp;

struct Configured {
    ruby: f64,
    /// `Config#it_block`: `it` blocks are `itblock`s.
    itblock: bool,
    safe: bool,
}

impl super::NativeCop for SelectByRegexp {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            ruby: config.target_ruby_version(),
            itblock: config.it_block(),
            safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(self, file.source, &file.parse.node())
    }
}

fn check(cfg: &Configured, source: &crate::source::SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        source,
        src: &source.raw,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    cfg: &'a Configured,
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

const SELECT_METHODS: &[&[u8]] = &[b"select", b"filter", b"find_all"];

/// The regexp match inside an optional negation: a Parser `send` or a
/// `match-with-lvasgn` (`regexp`, `arg`).
enum Inner<'pr> {
    Send(CallNode<'pr>),
    MatchLvasgn(Node<'pr>, Node<'pr>),
}

/// What `regexp_match?` captured: the inner match and whether it sits under
/// a `!` send.
struct Matched<'pr> {
    inner: Inner<'pr>,
    bang: bool,
}

/// The block's body when it is a single expression that is not a Parser
/// `begin` (several statements, or one parenthesized statement).
fn single_body<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
    let body = block.body()?;
    let Some(stmts) = body.as_statements_node() else {
        // A body with `rescue`/`ensure`: a Parser `rescue`/`ensure`.
        return Some(body);
    };
    let list = stmts.body();
    if list.iter().count() != 1 {
        return None;
    }
    list.iter().next()
}

/// Whether the block body is a Parser `begin`.
fn body_is_begin(block: &BlockNode<'_>) -> bool {
    let Some(body) = block.body() else {
        return false;
    };
    let Some(stmts) = body.as_statements_node() else {
        return false;
    };
    let list = stmts.body();
    list.iter().count() >= 2
        || list
            .iter()
            .next()
            .is_some_and(|n| n.as_parentheses_node().is_some())
}

/// The Parser arguments of a call (a `&blk` counts), when there is exactly
/// one: that argument.
fn sole_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => args.push(b),
        Some(_) => return None, // a literal block: a Parser `block` node
        None => {}
    }
    if args.len() == 1 { args.pop() } else { None }
}

/// `match-with-lvasgn`: `MatchWriteNode`, or `/re/ =~ x` with a regexp
/// literal receiver and the operator form.
fn match_lvasgn<'pr>(node: &Node<'pr>) -> Option<Inner<'pr>> {
    let call = match node.as_match_write_node() {
        Some(m) => m.call(),
        None => node.as_call_node()?,
    };
    if call.name().as_slice() != b"=~" || call.call_operator_loc().is_some() {
        return None;
    }
    let recv = call.receiver()?;
    recv.as_regular_expression_node()?;
    let arg = sole_arg(&call)?;
    Some(Inner::MatchLvasgn(recv, arg))
}

/// `(send _ METHODS _)`, not a `match-with-lvasgn`.
fn regexp_send<'pr>(node: &Node<'pr>, methods: &[&[u8]]) -> Option<Inner<'pr>> {
    if node.as_match_write_node().is_some() || match_lvasgn(node).is_some() {
        return None;
    }
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || !methods.contains(&call.name().as_slice()) {
        return None;
    }
    sole_arg(&call)?;
    Some(Inner::Send(call))
}

/// `(send X :!)` with no arguments and no block: `X`.
fn bang_receiver<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let call = node.as_call_node()?;
    if call.name().as_slice() != b"!"
        || call.is_safe_navigation()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    call.receiver()
}

fn match_body<'pr>(body: &Node<'pr>) -> Option<Matched<'pr>> {
    const POSITIVE: &[&[u8]] = &[b"match?", b"=~"];
    if let Some(inner) =
        regexp_send(body, &[b"match?", b"=~", b"!~"]).or_else(|| match_lvasgn(body))
    {
        return Some(Matched { inner, bang: false });
    }
    let mut recv = bang_receiver(body)?;
    if let Some(p) = recv.as_parentheses_node() {
        let stmts = p.body()?.as_statements_node()?;
        let list = stmts.body();
        if list.iter().count() != 1 {
            return None;
        }
        recv = list.iter().next()?;
    }
    let inner = regexp_send(&recv, POSITIVE).or_else(|| match_lvasgn(&recv))?;
    Some(Matched { inner, bang: true })
}

/// `(lvar name)`.
fn is_lvar(node: &Node<'_>, name: &[u8]) -> bool {
    if let Some(l) = node.as_local_variable_read_node() {
        return l.name().as_slice() == name;
    }
    node.as_it_local_variable_read_node().is_some() && name == b"it"
}

fn is_any_lvar(node: &Node<'_>) -> bool {
    node.as_local_variable_read_node().is_some() || node.as_it_local_variable_read_node().is_some()
}

/// `(const _ :Hash)`.
fn is_hash_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"Hash";
    }
    node.as_constant_path_node()
        .is_some_and(|p| p.name().is_some_and(|n| n.as_slice() == b"Hash"))
}

/// Parser's block flavour for the target Ruby: `_1` is a numblock from Ruby
/// 2.7 and `it` an itblock from 3.4; below, the block has no arguments (and
/// `_1`/`it` are method calls; `it` also under parser_whitequark, see
/// `Config#it_block`).
fn parser_block_kind(block: &BlockNode<'_>, ruby: f64, itblock: bool) -> BlockKind {
    match block_kind(block) {
        BlockKind::Numblock if ruby < 2.7 => BlockKind::Block,
        BlockKind::Itblock if !itblock => BlockKind::Block,
        k => k,
    }
}

/// `receiver_allowed?`: a hash literal, `creates_hash?` or `ENV`.
fn receiver_allowed(node: &Node<'_>, ruby: f64, itblock: bool) -> bool {
    if node.as_hash_node().is_some() || super::util::is_global_const(node, &[b"ENV"]) {
        return true;
    }
    let Some(call) = node.as_call_node() else {
        return false;
    };
    let name = call.name().as_slice();
    match literal_block(&call) {
        // `(block (call (const _ :Hash) :new ...) ...)`
        Some(b) => {
            parser_block_kind(&b, ruby, itblock) == BlockKind::Block
                && name == b"new"
                && call.receiver().is_some_and(|r| is_hash_const(&r))
        }
        None => {
            ((name == b"new" || name == b"[]")
                && call.receiver().is_some_and(|r| is_hash_const(&r)))
                || name == b"to_h"
                || name == b"to_hash"
        }
    }
}

impl Checker<'_> {
    fn slice(&self, n: &Node<'_>) -> &[u8] {
        let l = n.location();
        &self.src[l.start() as usize..l.end() as usize]
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let method = node.name().as_slice();
        let is_select = SELECT_METHODS.contains(&method);
        if !is_select && method != b"reject" {
            return;
        }
        let Some(sel) = node.message_loc() else {
            return;
        };
        if self.cfg.ruby < 2.6 && method == b"filter" {
            return;
        }
        let Some(block) = literal_block(node) else {
            return;
        };
        if body_is_begin(&block) {
            return;
        }
        if node
            .receiver()
            .is_some_and(|r| receiver_allowed(&r, self.cfg.ruby, self.cfg.itblock))
        {
            return;
        }
        let kind = parser_block_kind(&block, self.cfg.ruby, self.cfg.itblock);
        let Some((m, first_arg)) = self.extract_send_node(&block, kind) else {
            return;
        };
        if let Inner::Send(c) = &m.inner
            && c.name().as_slice() == b"match?"
            && c.receiver().is_none()
        {
            return;
        }
        let negated = m.bang || matches!(&m.inner, Inner::Send(c) if c.name().as_slice() == b"!~");
        let replacement = match (is_select, negated) {
            (true, false) | (false, true) => "grep",
            _ => "grep_v",
        };
        if self.cfg.ruby <= 2.2 && replacement == "grep_v" {
            return;
        }
        let regexp = self.find_regexp(&m.inner, kind, first_arg);
        let begin = node.location().start() as usize;
        let end = node.location().end() as usize;
        let message = format!(
            "Prefer `{replacement}` to `{}` with a regexp match.",
            String::from_utf8_lossy(method)
        );
        let edits = match regexp {
            Some((rb, re)) => {
                let mut text = format!("{replacement}(").into_bytes();
                self.source.buffer_bytes(rb, re, &mut text);
                text.push(b')');
                vec![Edit {
                    begin: sel.start() as usize,
                    end,
                    replacement: text,
                    replacement_json: None,
                }]
            }
            None => vec![],
        };
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        );
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }

    /// `regexp_match?` and `calls_lvar?`; also the block's first argument
    /// (for a plain block).
    fn extract_send_node<'pr>(
        &self,
        block: &BlockNode<'pr>,
        kind: BlockKind,
    ) -> Option<(Matched<'pr>, Option<Node<'pr>>)> {
        let params = block.parameters();
        let (name, first_arg): (Vec<u8>, Option<Node<'pr>>) = match kind {
            BlockKind::Block => {
                let bp = params?.as_block_parameters_node()?;
                if bp.locals().iter().next().is_some() {
                    return None;
                }
                let p = bp.parameters()?;
                if p.optionals().iter().next().is_some()
                    || p.posts().iter().next().is_some()
                    || p.keywords().iter().next().is_some()
                    || p.keyword_rest().is_some()
                    || p.block().is_some()
                    || p.rest()
                        .is_some_and(|r| r.as_implicit_rest_node().is_none())
                {
                    return None;
                }
                let mut reqs = p.requireds().iter();
                let arg = reqs.next()?;
                if reqs.next().is_some() {
                    return None;
                }
                let req = arg.as_required_parameter_node()?;
                (req.name().as_slice().to_vec(), Some(arg))
            }
            BlockKind::Numblock => {
                let n = params?.as_numbered_parameters_node()?;
                if n.maximum() != 1 {
                    return None;
                }
                (b"_1".to_vec(), None)
            }
            BlockKind::Itblock => (b"it".to_vec(), None),
        };
        let body = single_body(block)?;
        let m = match_body(&body)?;
        let calls = match &m.inner {
            Inner::Send(c) => {
                c.receiver().is_some_and(|r| is_lvar(&r, &name))
                    || sole_arg(c).is_some_and(|a| is_lvar(&a, &name))
            }
            Inner::MatchLvasgn(_, arg) => is_lvar(arg, &name),
        };
        calls.then_some((m, first_arg))
    }

    fn find_regexp<'pr>(
        &self,
        inner: &Inner<'pr>,
        kind: BlockKind,
        first_arg: Option<Node<'pr>>,
    ) -> Option<(usize, usize)> {
        let range = |n: Node<'_>| (n.location().start() as usize, n.location().end() as usize);
        let call = match inner {
            Inner::MatchLvasgn(re, _) => {
                return Some((re.location().start() as usize, re.location().end() as usize));
            }
            Inner::Send(c) => c,
        };
        let arg = sole_arg(call);
        let recv_lvar = call.receiver().filter(is_any_lvar);
        if let Some(r) = recv_lvar
            && (kind != BlockKind::Block
                || first_arg.is_some_and(|f| self.slice(&r) == self.slice(&f)))
        {
            return arg.map(range);
        }
        if arg.as_ref().is_some_and(is_any_lvar) {
            return call.receiver().map(range);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, ruby: f64) -> Vec<(usize, usize, String, String)> {
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        let cfg = Configured {
            ruby,
            itblock: ruby >= 3.4,
            safe: false,
        };
        check(&cfg, &file, &result.node())
            .into_iter()
            .map(|o| {
                let fix = o
                    .edits
                    .first()
                    .map(|e| String::from_utf8_lossy(&e.replacement).into_owned())
                    .unwrap_or_default();
                (o.begin, o.end, o.message, fix)
            })
            .collect()
    }

    #[test]
    fn basic_forms() {
        let r = run("a.select { |x| x =~ /re/ }\n", 3.3);
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].3, "grep(/re/)");
        let r = run("a&.reject { |x| !x.match?(/re/) }\n", 3.3);
        assert_eq!(r[0].2, "Prefer `grep` to `reject` with a regexp match.");
        let r = run("a.select { /re/ =~ _1 }\n", 3.3);
        assert_eq!(r[0].3, "grep(/re/)");
        let r = run("a.find_all { it !~ /re/ }\n", 3.4);
        assert_eq!(r[0].3, "grep_v(/re/)");
        assert!(run("a.select { |x| (x =~ /re/) }\n", 3.3).is_empty());
        assert!(run("{}.select { |x| x =~ /re/ }\n", 3.3).is_empty());
        assert!(run("a.reject { |x| x =~ /re/ }\n", 2.2).is_empty());
        assert!(run("a.filter { |x| x =~ /re/ }\n", 2.5).is_empty());
    }

    #[test]
    fn numblock_quirk() {
        let r = run("y = /re/\na.select { y =~ _1 }\n", 3.3);
        assert_eq!(r[0].3, "grep(_1)");
    }

    #[test]
    fn version_dependent_blocks() {
        assert!(run("a.select { _1 =~ /re/ }\n", 2.6).is_empty());
        assert!(run("a.select { it =~ /re/ }\n", 3.3).is_empty());
        assert!(run("Hash.new { it }.select { |x| x =~ /re/ }\n", 3.3).is_empty());
        assert_eq!(
            run("Hash.new { it }.select { |x| x =~ /re/ }\n", 3.4).len(),
            1
        );
    }
}
