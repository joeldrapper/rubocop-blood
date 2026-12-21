//! `Lint/AmbiguousRegexpLiteral`, from Prism's warnings and AST.
//!
//! Upstream (rubocop 1.92.3) reports every `ambiguous_literal` (target
//! below 3.0) or `ambiguous_regexp` diagnostic of the parser: the `/` of a
//! regexp that starts an unparenthesized command argument (`p /x/`). Both
//! engines emit it from the lexer, in an argument state after whitespace,
//! before a character that is neither whitespace nor `=`:
//!
//! * `parser_prism`: Prism's `ambiguous_slash` warning, which the
//!   translation turns into `ambiguous_regexp`. Prism emits it for versions
//!   up to 4.0 only, so a target of 4.1 has no offenses.
//! * `parser_whitequark`: the Parser gem lexer's own diagnostic, which sits
//!   exactly where Prism's warning does (same lex states, local variables
//!   included); the reason matches the target version, so every one counts.
//!   One exception: below 3.2 the Parser gem lexes a numbered parameter
//!   (`_1`..`_9`) as a method name, so `_1 /x/i` is `(send nil :_1
//!   (regexp ...))` with a diagnostic, where Prism (any version) reads a
//!   local divided (`_1 / x / i`) and stays silent. Those are found in the
//!   AST: a `/` call on a numbered parameter, after `w_space+` and before a
//!   character that is neither whitespace nor `=`. Their correction
//!   (`_1(/x/i)`) is only known when the regexp ends the command (a
//!   terminator or modifier keyword follows); otherwise (`_1 /x/i.foo`) the
//!   extent of Parser's arguments is unknown and the native path builds no
//!   correction. That is why the cop leaves `native_autocorrect` off:
//!   autocorrecting runs correct through the bridge, which matches upstream
//!   (`_1(/x/i.foo)`).
//!
//! Prism's warnings (`ParseResult::warnings`, identified by message) are the
//! diagnostic set for both, in Prism's order (upstream's, which matters when
//! a correction raises and ends the investigation). The runner parses for
//! the latest Prism version (4.1, no warning), so a file with a regexp right
//! after whitespace is parsed a second time for the target's version (4.0
//! for `parser_whitequark`).
//!
//! The correction (`find_offense_node`, then `Util#add_parentheses`) walks
//! the Parser ancestors of the regexp, rebuilt from the Prism ancestor stack:
//! `ArgumentsNode`, `ElseNode`, `ProgramNode` and a single-statement
//! `StatementsNode` have no Parser node; a call with a literal block is a
//! `send` inside a `block` (whose `receiver` is the call's); `super`,
//! `yield` and `defined?` dispatch with a nil receiver; a `MatchLastLineNode`
//! is a `match_current_line` around the regexp and a `MatchWriteNode` a
//! `match_with_lvasgn` (its `=~` call has no node of its own), as is any
//! `=~` call on a regexp without interpolation (the builder's `match_op`;
//! below 3.3 the Parser gem also folds interpolated plain strings); a
//! `Call*WriteNode`/`Index*WriteNode` is an `op_asgn`/`or_asgn`/`and_asgn`
//! around a `send` target (`recv.foo`, `recv[...]` with `[...]` as its
//! selector), which is on the path from its receiver or index arguments,
//! not from its value; every other
//! node is opaque (no receiver, wrapped whole). `Node#receiver ==` compares
//! by identity, else by Parser structure. Where upstream's corrector raises
//! (`defined?`, a block with parameters, `.()`), the cop records the
//! `NoMethodError` and stops, as upstream's `on_new_investigation` does;
//! `find_offense_node_by` runs before `add_offense`, so its own errors
//! (no regexp at the diagnostic) are raised on disabled lines too.
//!
//! `ParserEngine: prism` (rubocop-ast's `PrismParser`) goes to the bridge.

use super::nodes::Kind as NodeKind;
use super::util::{has_parser_args, literal_block, parser_sexp, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Version};

pub const COP_NAME: &str = "Lint/AmbiguousRegexpLiteral";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousRegexpLiteral),
    notes: "0 diffs: spec corpus, corpus (own/default config), default repos at whitequark \
            3.1/3.4 and parser_prism 3.3/4.0/4.1, edge files; -a/-A via the bridge. \
            native_autocorrect off: natively, whitequark <3.2 `_1 /x/i.foo` gets no \
            correction (upstream `_1(/x/i.foo)`); `prism` engine bridges",
};

const MSG: &str = "Ambiguous regexp literal. Parenthesize the method arguments if it's surely a \
                   regexp literal, or add a whitespace to the right of the `/` if it should be a \
                   division.";

const PRISM_WARNING: &[u8] =
    b"ambiguous `/`; wrap regexp in parentheses or add a space after `/` operator";

const KEYWORD_MAP_ERROR: &str =
    "undefined method `selector' for an instance of Parser::Source::Map::Keyword";
const COLLECTION_MAP_ERROR: &str =
    "undefined method `selector' for an instance of Parser::Source::Map::Collection";
const NIL_SELECTOR_ERROR: &str = "undefined method `end' for nil";
/// Raised by `find_offense_node_by`, before `add_offense` (so even on a
/// disabled line).
const NIL_PARENT_ERROR: &str = "undefined method `parent' for nil";
const NIL_CALL_TYPE_ERROR: &str = "undefined method `call_type?' for nil";

pub struct AmbiguousRegexpLiteral;

struct Cfg {
    /// The Prism version whose warnings stand for the parser's diagnostics
    /// (`None`: the parser emits none).
    version: Option<Version>,
    /// The Parser gem below 3.2 lexes a numbered parameter (`_1`) as a
    /// method name, so `_1 /x/i` is a command call with a regexp there,
    /// where Prism sees a local variable divided.
    numparam_command: bool,
    /// The Parser gem below 3.3 counts `/#{"a"}/` as a static regexp.
    legacy_static: bool,
}

impl super::NativeCop for AmbiguousRegexpLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let target = config.target_ruby_version();
        let engine = config.parser_engine();
        let whitequark = engine == "parser_whitequark";
        let version = match engine.as_str() {
            "parser_whitequark" => Some(Version::CRuby4_0),
            // `Prism::Translation::Parser41` parses as 4.1, where Prism no
            // longer warns.
            "parser_prism" if target >= 4.1 => None,
            "parser_prism" if target < 3.4 => Some(Version::CRuby3_3),
            "parser_prism" if target < 4.0 => Some(Version::CRuby3_4),
            "parser_prism" => Some(Version::CRuby4_0),
            other => return Err(format!("unsupported ParserEngine {other}")),
        };
        Ok(Box::new(Cfg {
            version,
            numparam_command: whitequark && target < 3.2,
            legacy_static: whitequark && target < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let Some(version) = self.version else {
            return vec![];
        };
        let src = &file.source.raw[..];
        // The warning needs whitespace before the `/`; most files have no
        // such regexp and skip the second parse.
        let mut candidates = Candidates {
            src,
            found: false,
            numparam_command: self.numparam_command,
            numparam_slashes: vec![],
        };
        let index = file.nodes();
        // The old walk checked the nodes its enter hooks saw.
        for id in index.ids_of_any(CANDIDATE_KINDS) {
            if index.entered(id) {
                candidates.check(index.node(id));
            }
        }
        let numparam = candidates.numparam_slashes;
        if !candidates.found && numparam.is_empty() {
            return vec![];
        }
        let mut diags: Vec<usize> = vec![];
        if candidates.found {
            // The runner's parse is for the latest Prism version, which no
            // longer warns: parse again for one that does (same bytes, so
            // the offsets line up with the runner's tree).
            let options = ruby_prism::Options::default().version(version).build();
            let reparse = ruby_prism::parse_with_options(src, &options);
            for w in reparse.warnings() {
                let start = w.location().start() as usize;
                if w.message() == PRISM_WARNING && !diags.contains(&start) {
                    diags.push(start);
                }
            }
        }
        // The Parser gem's own diagnostics for `_1 /x/`, in source order.
        for &(slash, _) in &numparam {
            let at = diags.iter().position(|&d| d > slash).unwrap_or(diags.len());
            diags.insert(at, slash);
        }
        if diags.is_empty() {
            return vec![];
        }
        let mut walker = Walker {
            src,
            diags: &diags,
            stack: vec![],
            plans: vec![],
            legacy_static: self.legacy_static,
        };
        // The old walk's stack held the ancestors its enter hooks saw,
        // outermost first; only regexps get past `check`'s first test.
        for id in index.ids_of_any(REGEXP_KINDS) {
            if !index.entered(id) {
                continue;
            }
            walker.stack.clear();
            walker.stack.extend(
                index
                    .ancestors(id)
                    .filter(|&a| index.entered(a))
                    .map(|a| dup(index.node(a))),
            );
            walker.stack.reverse();
            walker.check(index.node(id));
        }
        let mut plans = walker.plans;
        for (slash, call) in numparam {
            plans.push((slash, numparam_plan(src, slash, call)));
        }

        let mut offenses = vec![];
        for &d in &diags {
            // No regexp starting there: `nil.parent` raises upstream.
            let plan = plans
                .iter()
                .find(|(p, _)| *p == d)
                .map_or(Err(NIL_PARENT_ERROR), |(_, plan)| plan.clone());
            let (begin, end) = (d, d + 1);
            let mut corrector = None;
            let before_block = matches!(plan, Err(NIL_PARENT_ERROR | NIL_CALL_TYPE_ERROR));
            if before_block || file.enabled_lines(COP_NAME, begin, end) {
                match plan {
                    Ok(c) => corrector = Some(c),
                    Err(message) => {
                        file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: None,
                            column: None,
                            class: "NoMethodError".into(),
                            message: message.into(),
                        });
                        break;
                    }
                }
            }
            offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message: MSG.to_string(),
                begin,
                end,
                correctable: true,
                corrector,
                ..Default::default()
            });
        }
        offenses
    }
}

/// A Parser ancestor of the regexp, as `find_offense_node` and
/// `add_parentheses` see it.
struct PNode<'pr> {
    kind: Kind,
    begin: usize,
    end: usize,
    /// `node.receiver` (rubocop-ast's `Node#receiver` and its overrides).
    recv: Option<Node<'pr>>,
    /// `first_argument_is_regexp?` (a call whose first argument is a regexp).
    first_arg_regexp: bool,
    paren: Paren,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Call,
    Pair,
    Hash { braces: bool },
    Other,
}

/// What `add_parentheses` does with the node.
#[derive(Clone, Copy)]
enum Paren {
    /// No `arguments`: `corrector.wrap(node, '(', ')')`.
    Wrap,
    /// `arguments.empty?` → `insert_after(node, '()')`; otherwise
    /// `args_begin` (the selector's or keyword's end), or the error its
    /// lookup raises.
    Args {
        empty: bool,
        args_begin: Result<usize, &'static str>,
    },
}

struct Walker<'a, 'pr> {
    src: &'a [u8],
    diags: &'a [usize],
    stack: Vec<Node<'pr>>,
    /// The correction (or upstream's error) for each diagnostic's regexp.
    plans: Vec<(usize, Result<Corrector, &'static str>)>,
    legacy_static: bool,
}

/// Another handle to `n` (the old walk's stack held owned nodes).
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

/// The kinds `regexp_start` recognizes.
const REGEXP_KINDS: &[NodeKind] = &[
    NodeKind::RegularExpressionNode,
    NodeKind::InterpolatedRegularExpressionNode,
    NodeKind::MatchLastLineNode,
    NodeKind::InterpolatedMatchLastLineNode,
];

/// The kinds `Candidates::check` looks at.
const CANDIDATE_KINDS: &[NodeKind] = &[
    NodeKind::CallNode,
    NodeKind::RegularExpressionNode,
    NodeKind::InterpolatedRegularExpressionNode,
    NodeKind::MatchLastLineNode,
    NodeKind::InterpolatedMatchLastLineNode,
];

/// The `/` a regexp node starts with, and whether Prism made it a
/// `MatchLastLineNode` (Parser: `match_current_line` around the regexp).
fn regexp_start(node: &Node<'_>) -> Option<(usize, bool)> {
    let (loc, mcl) = match node {
        Node::RegularExpressionNode { .. } => {
            (node.as_regular_expression_node()?.opening_loc(), false)
        }
        Node::InterpolatedRegularExpressionNode { .. } => (
            node.as_interpolated_regular_expression_node()?
                .opening_loc(),
            false,
        ),
        Node::MatchLastLineNode { .. } => (node.as_match_last_line_node()?.opening_loc(), true),
        Node::InterpolatedMatchLastLineNode { .. } => (
            node.as_interpolated_match_last_line_node()?.opening_loc(),
            true,
        ),
        _ => return None,
    };
    Some((loc.start() as usize, mcl))
}

/// Finds a regexp opening with `/` right after whitespace, and (for the
/// Parser gem below 3.2) the `/` of `_1 /x/i`.
struct Candidates<'a> {
    src: &'a [u8],
    found: bool,
    numparam_command: bool,
    /// The `/` of each `_1 /x` division, with the `_1` (its range).
    numparam_slashes: Vec<(usize, (usize, usize))>,
}

impl Candidates<'_> {
    fn check(&mut self, node: &Node<'_>) {
        if self.numparam_command
            && let Some(call) = node.as_call_node()
            && let Some(slash) = numparam_slash(self.src, &call)
        {
            let recv = call.receiver().map(|r| range(&r)).unwrap_or_default();
            self.numparam_slashes.push((slash, recv));
        }
        if let Some((start, _)) = regexp_start(node)
            && self.src.get(start) == Some(&b'/')
            && start > 0
            && matches!(
                self.src[start - 1],
                b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c
            )
        {
            self.found = true;
        }
    }
}

/// Parser's `w_space` (`c_space` or a backslash-newline), on the
/// LF-normalized buffer.
fn w_space_len(src: &[u8], i: usize) -> usize {
    match src.get(i) {
        Some(b' ' | b'\t' | b'\r' | 0x0b | 0x0c) => 1,
        Some(b'\\') if src.get(i + 1) == Some(&b'\n') => 2,
        Some(b'\\') if src[i + 1..].starts_with(b"\r\n") => 3,
        _ => 0,
    }
}

/// The `/` the Parser gem's lexer (below 3.2) takes for an ambiguous
/// regexp: Prism's `_1 / x` whose receiver is a numbered parameter, then
/// `w_space+ '/' (c_any - c_space_nl - '=')`, as in its `expr_arg` state.
fn numparam_slash(src: &[u8], call: &ruby_prism::CallNode<'_>) -> Option<usize> {
    if call.name().as_slice() != b"/" || call.call_operator_loc().is_some() {
        return None;
    }
    let lvar = call.receiver()?.as_local_variable_read_node()?;
    if !matches!(lvar.name().as_slice(), [b'_', b'1'..=b'9']) {
        return None;
    }
    let slash = call.message_loc()?.start() as usize;
    let mut i = lvar.location().end() as usize;
    let mut ws = false;
    while i < slash {
        let n = w_space_len(src, i);
        if n == 0 {
            return None;
        }
        i += n;
        ws = true;
    }
    let next = *src.get(slash + 1)?;
    (ws && !matches!(next, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c | b'=')).then_some(slash)
}

/// The correction of `_1 /x/i` (Parser: `(send nil :_1 (regexp ...))`,
/// which `find_offense_node` returns as is): `_1(/x/i)`. Only when the
/// regexp (no interpolation) ends the command, i.e. a terminator follows;
/// otherwise the extent of Parser's arguments is unknown and the offense
/// gets no correction.
fn numparam_plan(
    src: &[u8],
    slash: usize,
    (begin, recv_end): (usize, usize),
) -> Result<Corrector, &'static str> {
    let fallback = Ok(Corrector::new(src.len()));
    let mut i = slash + 1;
    loop {
        match src.get(i) {
            None => return fallback,
            Some(b'\\') => i += 2,
            Some(b'/') => break,
            Some(b'#') if src.get(i + 1) == Some(&b'{') => return fallback,
            Some(_) => i += 1,
        }
    }
    i += 1;
    while src.get(i).is_some_and(u8::is_ascii_alphabetic) {
        i += 1;
    }
    let end = i;
    while matches!(src.get(i), Some(b' ' | b'\t')) {
        i += 1;
    }
    let rest = &src[i.min(src.len())..];
    let keyword = [
        &b"if"[..],
        b"unless",
        b"while",
        b"until",
        b"rescue",
        b"and",
        b"or",
    ]
    .iter()
    .any(|k| {
        rest.starts_with(k)
            && rest
                .get(k.len())
                .is_none_or(|&b| !(b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80))
    });
    let terminated = keyword
        || matches!(
            rest.first(),
            None | Some(b'\n' | b'\r' | b';' | b'}' | b')' | b']' | b'#')
        );
    if !terminated {
        return fallback;
    }
    let node = PNode {
        kind: Kind::Call,
        begin,
        end,
        recv: None,
        first_arg_regexp: true,
        paren: Paren::Args {
            empty: false,
            args_begin: Ok(recv_end),
        },
    };
    add_parentheses(src, &node)
}

/// `static_string` of one part of an interpolated regexp: a string, or an
/// interpolation of plain strings only.
fn static_part(node: &Node<'_>) -> bool {
    match node {
        Node::StringNode { .. } => true,
        Node::EmbeddedStatementsNode { .. } => node
            .as_embedded_statements_node()
            .and_then(|e| e.statements())
            .is_none_or(|s| {
                s.body()
                    .iter()
                    .all(|b| matches!(b, Node::StringNode { .. }))
            }),
        _ => false,
    }
}

fn is_regexp(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::RegularExpressionNode { .. } | Node::InterpolatedRegularExpressionNode { .. }
    )
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

impl<'pr> Walker<'_, 'pr> {
    fn check(&mut self, node: &Node<'pr>) {
        let Some((start, mcl)) = regexp_start(node) else {
            return;
        };
        if !self.diags.contains(&start) || self.plans.iter().any(|(p, _)| *p == start) {
            return;
        }
        let chain = self.chain(node, mcl);
        let plan = self.plan(&chain, node, mcl);
        self.plans.push((start, plan));
    }

    /// The Parser ancestors of `regexp`, parent first.
    fn chain(&self, regexp: &Node<'pr>, mcl: bool) -> Vec<PNode<'pr>> {
        let mut out = vec![];
        if mcl {
            let (begin, end) = range(regexp);
            out.push(other(begin, end));
        }
        let mut child_is_block = false;
        for (i, a) in self.stack.iter().enumerate().rev() {
            let below = i.checked_sub(1).map(|j| &self.stack[j]);
            match a {
                Node::ArgumentsNode { .. }
                | Node::ProgramNode { .. }
                | Node::ElseNode { .. }
                | Node::BlockNode { .. } => {}
                Node::StatementsNode { .. } => {
                    let multi = a.as_statements_node().is_some_and(|s| s.body().len() >= 2);
                    let own_begin = matches!(
                        below,
                        Some(
                            Node::ParenthesesNode { .. }
                                | Node::EmbeddedStatementsNode { .. }
                                | Node::BeginNode { .. }
                        )
                    );
                    if multi && !own_begin {
                        let (b, e) = range(a);
                        out.push(other(b, e));
                    }
                }
                Node::CallNode { .. } => {
                    if matches!(below, Some(Node::MatchWriteNode { .. })) {
                        // The `=~` of `match_with_lvasgn`.
                    } else if let Some(call) = a.as_call_node()
                        && self.match_with_lvasgn(&call)
                    {
                        let (b, e) = range(a);
                        out.push(other(b, e));
                    } else if let Some(call) = a.as_call_node() {
                        if !child_is_block {
                            out.push(self.send(&call));
                        }
                        if let Some(block) = literal_block(&call) {
                            let (b, e) = range(a);
                            out.push(block_node(b, e, call.receiver(), block.parameters()));
                        }
                    }
                }
                Node::SuperNode { .. } => {
                    if let Some(s) = a.as_super_node() {
                        let kw = s.keyword_loc();
                        let mut end = kw.end() as usize;
                        for l in [s.lparen_loc(), s.rparen_loc()].into_iter().flatten() {
                            end = end.max(l.end() as usize);
                        }
                        if let Some(args) = s.arguments() {
                            end = end.max(args.location().end() as usize);
                        }
                        let block = s.block();
                        let literal = block.as_ref().and_then(|b| b.as_block_node());
                        if let Some(b) = block
                            .as_ref()
                            .filter(|b| b.as_block_argument_node().is_some())
                        {
                            end = end.max(b.location().end() as usize);
                        }
                        if !child_is_block {
                            let empty = s.arguments().is_none()
                                && block.as_ref().is_none_or(|b| b.as_block_node().is_some());
                            out.push(dispatch(
                                kw.start() as usize,
                                end,
                                empty,
                                Ok(kw.end() as usize),
                            ));
                        }
                        if let Some(lb) = literal {
                            let (b, e) = range(a);
                            out.push(block_node(b, e, None, lb.parameters()));
                        }
                    }
                }
                Node::ForwardingSuperNode { .. } => {
                    if let Some(s) = a.as_forwarding_super_node() {
                        let kw = s.keyword_loc();
                        if !child_is_block {
                            let (b, e) = (kw.start() as usize, kw.end() as usize);
                            out.push(dispatch(b, e, true, Ok(e)));
                        }
                        if let Some(lb) = s.block() {
                            let (b, e) = range(a);
                            out.push(block_node(b, e, None, lb.parameters()));
                        }
                    }
                }
                Node::YieldNode { .. } => {
                    if let Some(y) = a.as_yield_node() {
                        let (b, e) = range(a);
                        let kw_end = y.keyword_loc().end() as usize;
                        out.push(dispatch(b, e, y.arguments().is_none(), Ok(kw_end)));
                    }
                }
                Node::DefinedNode { .. } => {
                    let (b, e) = range(a);
                    out.push(dispatch(b, e, false, Err(KEYWORD_MAP_ERROR)));
                }
                Node::LambdaNode { .. } => {
                    if let Some(l) = a.as_lambda_node() {
                        let (b, e) = range(a);
                        out.push(block_node(b, e, None, l.parameters()));
                    }
                }
                Node::CallOperatorWriteNode { .. }
                | Node::CallOrWriteNode { .. }
                | Node::CallAndWriteNode { .. }
                | Node::IndexOperatorWriteNode { .. }
                | Node::IndexOrWriteNode { .. }
                | Node::IndexAndWriteNode { .. } => {
                    let child = self.stack.get(i + 1).unwrap_or(regexp);
                    if let Some(lhs) = write_target(a, range(child)) {
                        out.push(lhs);
                    }
                    let (b, e) = range(a);
                    out.push(other(b, e));
                }
                Node::AssocNode { .. } => {
                    let (b, e) = range(a);
                    out.push(PNode {
                        kind: Kind::Pair,
                        ..other(b, e)
                    });
                }
                Node::KeywordHashNode { .. } | Node::HashNode { .. } => {
                    let (b, e) = range(a);
                    out.push(PNode {
                        kind: Kind::Hash {
                            braces: matches!(a, Node::HashNode { .. }),
                        },
                        ..other(b, e)
                    });
                }
                _ => {
                    let (b, e) = range(a);
                    out.push(other(b, e));
                }
            }
            child_is_block = matches!(a, Node::BlockNode { .. });
        }
        out
    }

    /// Whether the builder's `match_op` makes this `=~` a
    /// `match_with_lvasgn` (`static_regexp_node`): a regexp receiver
    /// without interpolation; the Parser gem below 3.3 also folds
    /// interpolations of plain strings (`static_string`).
    fn match_with_lvasgn(&self, call: &ruby_prism::CallNode<'pr>) -> bool {
        if call.name().as_slice() != b"=~" || call.call_operator_loc().is_some() {
            return false;
        }
        match call.receiver() {
            Some(Node::RegularExpressionNode { .. }) => true,
            Some(r @ Node::InterpolatedRegularExpressionNode { .. }) if self.legacy_static => r
                .as_interpolated_regular_expression_node()
                .is_some_and(|r| r.parts().iter().all(|p| static_part(&p))),
            _ => false,
        }
    }

    /// A Parser `send`/`csend`.
    fn send(&self, call: &ruby_prism::CallNode<'pr>) -> PNode<'pr> {
        let (begin, end) = send_range(call);
        let first_arg_regexp = call
            .arguments()
            .and_then(|a| a.arguments().iter().next())
            .is_some_and(|a| is_regexp(&a));
        PNode {
            kind: Kind::Call,
            begin,
            end,
            recv: call.receiver(),
            first_arg_regexp,
            paren: Paren::Args {
                empty: !has_parser_args(call),
                args_begin: call
                    .message_loc()
                    .map(|m| m.end() as usize)
                    .ok_or(NIL_SELECTOR_ERROR),
            },
        }
    }

    /// `find_offense_node(regexp.parent, regexp)`, then `add_parentheses`.
    fn plan(
        &self,
        chain: &[PNode<'pr>],
        regexp: &Node<'pr>,
        mcl: bool,
    ) -> Result<Corrector, &'static str> {
        if chain.is_empty() {
            return Err(NIL_CALL_TYPE_ERROR);
        }
        let mut i = 0;
        loop {
            let node = &chain[i];
            if node.first_arg_regexp || i + 1 == chain.len() {
                break;
            }
            let parent = &chain[i + 1];
            let climb = (parent.kind == Kind::Call && node.recv.is_some())
                || self.method_chain_to_regexp_receiver(chain, i, regexp, mcl)
                || node.kind == Kind::Pair
                || parent.kind == Kind::Pair
                || node.kind == Kind::Hash { braces: false };
            if !climb {
                break;
            }
            i += 1;
        }
        self.add_parentheses(&chain[i])
    }

    fn method_chain_to_regexp_receiver(
        &self,
        chain: &[PNode<'pr>],
        i: usize,
        regexp: &Node<'pr>,
        mcl: bool,
    ) -> bool {
        let Some(parent_receiver) = &chain[i + 1].recv else {
            return false;
        };
        if i + 2 >= chain.len() {
            return false;
        }
        // `Node#receiver` of the receiver: a call's (a call with a block
        // is a `block`, whose receiver is its call's).
        let Some(rr) = parent_receiver.as_call_node().and_then(|c| c.receiver()) else {
            return false;
        };
        if range(&rr) == range(regexp) {
            return true;
        }
        !mcl && is_regexp(&rr) && parser_sexp(self.src, &rr) == parser_sexp(self.src, regexp)
    }

    fn add_parentheses(&self, node: &PNode<'pr>) -> Result<Corrector, &'static str> {
        add_parentheses(self.src, node)
    }
}

/// `Util#add_parentheses`.
fn add_parentheses(src: &[u8], node: &PNode<'_>) -> Result<Corrector, &'static str> {
    let mut c = Corrector::new(src.len());
    let r = match node.paren {
        Paren::Wrap => c.wrap(node.begin, node.end, "(", ")"),
        Paren::Args { empty: true, .. } => c.insert_after(node.begin, node.end, "()"),
        Paren::Args {
            empty: false,
            args_begin,
        } => {
            let s = args_begin?;
            // `selector.end.resize(1)`: one character.
            let e = s
                + src[s..]
                    .iter()
                    .skip(1)
                    .take_while(|&&b| b & 0xC0 == 0x80)
                    .count()
                + usize::from(s < src.len());
            c.remove(s, e)
                .and_then(|_| c.insert_before(s, e, "("))
                .and_then(|_| c.insert_after(node.begin, node.end, ")"))
        }
    };
    r.map_err(|_| "corrector error")?;
    Ok(c)
}

/// The `send` target of a Parser `op_asgn`/`or_asgn`/`and_asgn` (Prism's
/// `Call*WriteNode`, `Index*WriteNode`), when `child` (the node on the
/// path to the regexp) is inside it: its receiver or index arguments.
fn write_target<'pr>(node: &Node<'pr>, child: (usize, usize)) -> Option<PNode<'pr>> {
    let on_path = |n: &Option<Node<'pr>>| n.as_ref().is_some_and(|n| range(n) == child);
    // The receiver, the selector's end (`foo`, or `[...]` for an index)
    // and the index arguments.
    let (recv, sel_end, args): (Option<Node<'pr>>, usize, Option<Node<'pr>>) = match node {
        Node::CallOperatorWriteNode { .. } => {
            let w = node.as_call_operator_write_node()?;
            (w.receiver(), w.message_loc()?.end() as usize, None)
        }
        Node::CallOrWriteNode { .. } => {
            let w = node.as_call_or_write_node()?;
            (w.receiver(), w.message_loc()?.end() as usize, None)
        }
        Node::CallAndWriteNode { .. } => {
            let w = node.as_call_and_write_node()?;
            (w.receiver(), w.message_loc()?.end() as usize, None)
        }
        Node::IndexOperatorWriteNode { .. } => {
            let w = node.as_index_operator_write_node()?;
            let args = w.arguments().map(|a| a.as_node());
            (w.receiver(), w.closing_loc().end() as usize, args)
        }
        Node::IndexOrWriteNode { .. } => {
            let w = node.as_index_or_write_node()?;
            let args = w.arguments().map(|a| a.as_node());
            (w.receiver(), w.closing_loc().end() as usize, args)
        }
        Node::IndexAndWriteNode { .. } => {
            let w = node.as_index_and_write_node()?;
            let args = w.arguments().map(|a| a.as_node());
            (w.receiver(), w.closing_loc().end() as usize, args)
        }
        _ => return None,
    };
    if !on_path(&recv) && !on_path(&args) {
        return None;
    }
    let begin = recv.as_ref().map_or(node.location().start() as usize, |r| {
        r.location().start() as usize
    });
    let first_arg_regexp = args
        .as_ref()
        .and_then(|a| a.as_arguments_node())
        .and_then(|a| a.arguments().iter().next())
        .is_some_and(|a| is_regexp(&a));
    Some(PNode {
        kind: Kind::Call,
        begin,
        end: sel_end,
        recv,
        first_arg_regexp,
        paren: Paren::Args {
            empty: args.is_none(),
            args_begin: Ok(sel_end),
        },
    })
}

fn other<'pr>(begin: usize, end: usize) -> PNode<'pr> {
    PNode {
        kind: Kind::Other,
        begin,
        end,
        recv: None,
        first_arg_regexp: false,
        paren: Paren::Wrap,
    }
}

/// `super`, `zsuper`, `yield`, `defined?`: `receiver` is nil, and they
/// respond to `arguments`.
fn dispatch<'pr>(
    begin: usize,
    end: usize,
    empty: bool,
    args_begin: Result<usize, &'static str>,
) -> PNode<'pr> {
    PNode {
        paren: Paren::Args { empty, args_begin },
        ..other(begin, end)
    }
}

/// A Parser `block`/`numblock`/`itblock` (lambdas included): its receiver
/// is its call's, `arguments` its parameters (none for `_1`/`it` blocks),
/// and `args_begin` raises (`Map::Collection` has no selector).
fn block_node<'pr>(
    begin: usize,
    end: usize,
    recv: Option<Node<'pr>>,
    params: Option<Node<'pr>>,
) -> PNode<'pr> {
    let empty = match &params {
        None => true,
        Some(p) => match p.as_block_parameters_node() {
            Some(bp) => bp.parameters().is_none() && bp.locals().iter().next().is_none(),
            // Numbered and `it` parameters.
            None => true,
        },
    };
    PNode {
        recv,
        paren: Paren::Args {
            empty,
            args_begin: Err(COLLECTION_MAP_ERROR),
        },
        ..other(begin, end)
    }
}
