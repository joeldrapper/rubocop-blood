//! `Style/CollectionCompact`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks, in `on_send`/`on_csend`:
//!
//! * `recv.reject(&:nil?)` / `reject!` (the block pass is the only argument)
//!   and `x.grep_v(nil)` / `grep_v(NilClass)` / `grep_v(::NilClass)` (any
//!   receiver, even none): offense from the selector to the end of the send;
//! * `recv.reject { |..., e| e.nil? }` / `select`/`filter` (and bang forms)
//!   with `!e.nil?`: offense from the selector to the end of the block. The
//!   block's last Parser argument must have the source of the `lvar`; with no
//!   arguments at all upstream raises (`nil.source`), reproduced as a cop
//!   error;
//! * numblocks (`_1.nil?`, Ruby >= 2.7) and itblocks (`it.nil?`, Ruby >= 3.4).
//!
//! Then `filter`/`filter!` are skipped below Ruby 2.6, `AllowedReceivers` is
//! checked (`receiver_name` raises on a missing receiver, i.e. a bare
//! `grep_v(nil)`: a cop error), and `to_enum`/`lazy` receivers are skipped
//! for Ruby <= 3.0. The correction replaces the range with `compact`/
//! `compact!`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/CollectionCompact";

pub const COP: super::Cop = super::Cop {
    native: Some(&CollectionCompact),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default, rubocop spec suite (43 offenses; -a/-A on a 9-dir mini corpus), AllowedReceivers variants (plain, dotted, const-qualified, ivar, self., non-array/nil to the bridge), TargetRubyVersion 2.3/2.5/2.6/2.7/3.0/3.1/3.3/3.4, Safe/SafeAutoCorrect, edge cases (&., numblock/itblock, block-arg shapes, to_enum/lazy, grep_v(::NilClass), heredocs, CRLF, ISO-8859-1, Shift_JIS); upstream's NoMethodError on a bare `grep_v(nil)` and an argument-less block reproduced as cop errors",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct CollectionCompact;

struct Configured {
    allowed: Vec<Vec<u8>>,
    ruby: f64,
    /// `Config#it_block`: `it` blocks are `itblock`s.
    itblock: bool,
    safe: bool,
}

impl super::NativeCop for CollectionCompact {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('AllowedReceivers', []).include?(name)`: only an
        // array behaves like a list.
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
        Ok(Box::new(Configured {
            allowed,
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
        let mut v = Checker {
            cfg: self,
            file,
            src: &file.source.raw,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

const RESTRICT: &[&[u8]] = &[
    b"reject", b"reject!", b"select", b"select!", b"filter", b"filter!", b"grep_v",
];

fn send_end(call: &CallNode<'_>) -> usize {
    if let Some(c) = call.closing_loc() {
        return c.end() as usize;
    }
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        return b.location().end() as usize;
    }
    if let Some(a) = call.arguments() {
        return a.location().end() as usize;
    }
    call.message_loc()
        .map(|m| m.end() as usize)
        .unwrap_or_else(|| call.location().start() as usize)
}

fn no_args(call: &CallNode<'_>) -> bool {
    call.arguments().is_none()
        && !call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
}

/// `(call $(lvar _) :nil?)`: the receiver's source.
fn nil_check_lvar<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let c = node.as_call_node()?;
    if c.name().as_slice() != b"nil?" || !no_args(&c) || c.block().is_some() {
        return None;
    }
    let r = c.receiver()?;
    r.as_local_variable_read_node().is_some().then_some(r)
}

/// `(call (call $(lvar _) :nil?) :!)`.
fn not_nil_check_lvar<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let c = node.as_call_node()?;
    if c.name().as_slice() != b"!" || !no_args(&c) || c.block().is_some() {
        return None;
    }
    nil_check_lvar(&c.receiver()?)
}

/// The block's body when it is a single expression (Parser has no `begin`).
fn single_body<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
    let body = block.body()?;
    let stmts = body.as_statements_node()?;
    let list = stmts.body();
    if list.iter().count() != 1 {
        return None;
    }
    list.iter().next()
}

/// The source range of the block's last Parser argument: `Err(())` when the
/// block has no arguments (upstream's `args.last` is nil), `Ok(None)` when it
/// cannot be a plain identifier (rest, keyword, block arguments).
fn last_arg_range(block: &BlockNode<'_>) -> Result<Option<(usize, usize)>, ()> {
    let Some(params) = block.parameters() else {
        return Err(());
    };
    let Some(bp) = params.as_block_parameters_node() else {
        return Ok(None);
    };
    let range = |n: &Node<'_>| (n.location().start() as usize, n.location().end() as usize);
    if let Some(l) = bp.locals().iter().last() {
        return Ok(Some(range(&l)));
    }
    let Some(p) = bp.parameters() else {
        return Err(());
    };
    if p.block().is_some() || p.keyword_rest().is_some() || p.keywords().iter().next().is_some() {
        return Ok(None);
    }
    if let Some(l) = p.posts().iter().last() {
        return Ok(Some(range(&l)));
    }
    if let Some(r) = p.rest()
        && r.as_implicit_rest_node().is_none()
    {
        return Ok(None);
    }
    if p.optionals().iter().next().is_some() {
        return Ok(None);
    }
    match p.requireds().iter().last() {
        Some(l) => Ok(Some(range(&l))),
        None => Err(()),
    }
}

enum BlockMatch {
    No,
    Yes,
    /// `args.last.source` on nil.
    Crash,
}

impl Checker<'_, '_> {
    fn slice(&self, n: &Node<'_>) -> &[u8] {
        let l = n.location();
        &self.src[l.start() as usize..l.end() as usize]
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        if !RESTRICT.contains(&name) {
            return;
        }
        // Parser's `send` node for an attribute/operator call is never one of
        // these; index calls are named `[]`.
        let Some(sel) = node.message_loc() else {
            return;
        };
        if self.cfg.ruby < 2.6 && (name == b"filter" || name == b"filter!") {
            return;
        }
        let begin = sel.start() as usize;
        let end = if self.block_pass_reject(node) || grep_v_with_nil(node) {
            send_end(node)
        } else {
            let Some(block) = node.block().and_then(|b| b.as_block_node()) else {
                return;
            };
            match self.match_block_method(node, &block) {
                BlockMatch::No => return,
                BlockMatch::Yes => block.location().end() as usize,
                BlockMatch::Crash => {
                    self.error(node, "undefined method `source' for nil");
                    return;
                }
            }
        };
        let Some(receiver) = node.receiver() else {
            self.error(node, "undefined method `receiver' for nil");
            return;
        };
        if !self.cfg.allowed.is_empty() {
            let rname = self.receiver_name(&receiver);
            if self.cfg.allowed.contains(&rname) {
                return;
            }
        }
        if self.cfg.ruby <= 3.0
            && let Some(rc) = receiver.as_call_node()
            && !rc.block().is_some_and(|b| b.as_block_node().is_some())
            && matches!(rc.name().as_slice(), b"to_enum" | b"lazy")
        {
            return;
        }
        let good = if name.ends_with(b"!") {
            "compact!"
        } else {
            "compact"
        };
        let message = format!(
            "Use `{good}` instead of `{}`.",
            self.file.source.text(begin, end)
        );
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: good.as_bytes().to_vec(),
                replacement_json: None,
            }]),
        );
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }

    fn error(&self, node: &CallNode<'_>, message: &str) {
        let (line, column) = self
            .file
            .source
            .line_index()
            .line_col(node.location().start() as usize);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "NoMethodError".into(),
            message: message.into(),
        });
    }

    /// `(call !nil? {:reject :reject!} (block_pass (sym :nil?)))`.
    fn block_pass_reject(&self, node: &CallNode<'_>) -> bool {
        if !matches!(node.name().as_slice(), b"reject" | b"reject!")
            || node.receiver().is_none()
            || node.arguments().is_some()
        {
            return false;
        }
        let Some(ba) = node.block().and_then(|b| b.as_block_argument_node()) else {
            return false;
        };
        ba.expression()
            .and_then(|e| e.as_symbol_node())
            .is_some_and(|s| s.unescaped() == b"nil?")
    }

    fn match_block_method(&self, node: &CallNode<'_>, block: &BlockNode<'_>) -> BlockMatch {
        // `(call !nil? {...})`: a receiver and no arguments.
        if node.receiver().is_none() || node.arguments().is_some() {
            return BlockMatch::No;
        }
        let is_reject = matches!(node.name().as_slice(), b"reject" | b"reject!");
        let is_select = matches!(
            node.name().as_slice(),
            b"select" | b"select!" | b"filter" | b"filter!"
        );
        let Some(body) = single_body(block) else {
            return BlockMatch::No;
        };
        let lvar = if is_reject {
            nil_check_lvar(&body)
        } else if is_select {
            not_nil_check_lvar(&body)
        } else {
            None
        };
        let params = block.parameters();
        if let Some(p) = &params
            && p.as_numbered_parameters_node().is_some()
        {
            // numblock: `(lvar :_1)`.
            let ok = self.cfg.ruby >= 2.7 && lvar.is_some_and(|l| self.slice(&l) == b"_1");
            return if ok { BlockMatch::Yes } else { BlockMatch::No };
        }
        if let Some(p) = &params
            && p.as_it_parameters_node().is_some()
        {
            // itblock (Ruby >= 3.4); below 3.4 `it` is a method call in
            // Parser and the block pattern needs an lvar.
            let it = |b: &Node<'_>| {
                let c = b.as_call_node()?;
                if c.name().as_slice() != b"nil?" || !no_args(&c) || c.block().is_some() {
                    return None;
                }
                c.receiver()?.as_it_local_variable_read_node().map(|_| ())
            };
            let found = if is_reject {
                it(&body)
            } else if is_select {
                body.as_call_node()
                    .filter(|c| c.name().as_slice() == b"!" && no_args(c) && c.block().is_none())
                    .and_then(|c| c.receiver())
                    .and_then(|r| it(&r))
            } else {
                None
            };
            let ok = self.cfg.itblock && found.is_some();
            return if ok { BlockMatch::Yes } else { BlockMatch::No };
        }
        let Some(lvar) = lvar else {
            return BlockMatch::No;
        };
        match last_arg_range(block) {
            Err(()) => BlockMatch::Crash,
            Ok(None) => BlockMatch::No,
            Ok(Some((b, e))) => {
                if &self.src[b..e] == self.slice(&lvar) {
                    BlockMatch::Yes
                } else {
                    BlockMatch::No
                }
            }
        }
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
            let name = node
                .as_call_node()
                .map(|c| c.name().as_slice().to_vec())
                .unwrap_or_default();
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
        let l = node.location();
        self.file
            .source
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
            .into_bytes()
    }
}

/// `grep_v_with_nil?`: `(call _ :grep_v {(nil) (const {nil? cbase} :NilClass)})`.
fn grep_v_with_nil(node: &CallNode<'_>) -> bool {
    if node.name().as_slice() != b"grep_v"
        || node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return false;
    }
    let Some(args) = node.arguments() else {
        return false;
    };
    let list = args.arguments();
    if list.iter().count() != 1 {
        return false;
    }
    let Some(a) = list.iter().next() else {
        return false;
    };
    if a.as_nil_node().is_some() {
        return true;
    }
    if let Some(c) = a.as_constant_read_node() {
        return c.name().as_slice() == b"NilClass";
    }
    if let Some(c) = a.as_constant_path_node() {
        return c.parent().is_none() && c.name().is_some_and(|n| n.as_slice() == b"NilClass");
    }
    false
}

/// `receiver` of the Parser node: `send`/`csend` and blocks (the call's
/// receiver), `defs` (its definee).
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
