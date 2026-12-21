//! `Style/SymbolProc`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_block`/`on_numblock`/`on_itblock` and
//! matches `symbol_proc?`. Parser-vs-Prism mapping:
//!
//! * The Parser `block`/`numblock`/`itblock` node is a `CallNode` whose
//!   `block` is a `BlockNode` (send part `send`/`csend`), a `SuperNode` /
//!   `ForwardingSuperNode` with a `BlockNode` (`super` / `zsuper`), or a
//!   `LambdaNode` (legacy Parser: `(block (send nil :lambda) ...)`, the
//!   only `lambda_literal?` send, whose method name is `lambda`). The block
//!   node's range is the Prism node's location; `loc.begin`/`loc.end` are
//!   the block's `opening_loc`/`closing_loc`.
//! * `(args (arg _var))`: `BlockParametersNode` with no block-locals
//!   (`;y` is a `shadowarg`) and exactly one `RequiredParameterNode`, no
//!   other parameters except an `ImplicitRestNode` (`|x,|`, which Parser
//!   also gives as `(args (arg :x))`; `destructuring_block_argument?` then
//!   rejects it because the args source has a comma). The args source is
//!   the `BlockParametersNode` location (pipes or parentheses included).
//! * numblock `$1`: `NumberedParametersNode` with `maximum == 1` (target
//!   Ruby >= 2.7); itblock: `ItParametersNode` (target Ruby >= 3.4). Below
//!   those versions Parser makes plain blocks without arguments (`_1`/`it`
//!   are method calls), which never match, while Prism still makes
//!   numbered/`it` blocks.
//! * `(send (lvar _var) $_)`: the body is a `StatementsNode` with one
//!   `CallNode` without `&.`, arguments or block, whose receiver is a
//!   `LocalVariableReadNode` of the parameter (`_1` for numblocks) or an
//!   `ItLocalVariableReadNode`. Operators (`-x`, `!x`, `not x`) are such
//!   calls too (`-@`, `!`).
//! * `proc_node?`: a `CallNode` `new` without `&.` or arguments on `Proc`
//!   or `::Proc`. `unsafe_*_usage?`: a `HashNode`/`ArrayNode` receiver.
//! * `send_node.arguments`: Prism's arguments (a block-pass can't coexist
//!   with a literal block); `parenthesized?` is a `)` closing (`rparen_loc`
//!   for `super`; an index call's `]` does not count).
//! * `in_pattern?` walks the visitor's ancestor stack: `InNode#pattern`,
//!   `MatchRequiredNode`/`MatchPredicateNode#pattern`; the pattern types are
//!   `ArrayPatternNode` (`array_pattern`, `array_pattern_with_tail`,
//!   `const_pattern`), `FindPatternNode`, `HashPatternNode`, `AssocNode`
//!   (`pair`), `AlternationPatternNode` (`match_alt`), `CapturePatternNode`
//!   (`match_as`), `ParenthesesNode` (`begin`); a `StatementsNode` has no
//!   Parser node. A guarded `in pat if cond` is Prism's `IfNode`/`UnlessNode`
//!   whose statements hold the pattern (Parser: `in_pattern(pat,
//!   if_guard(cond), body)`). A pin (`^(...)`) is not a pattern type.
//! * `AllowComments` (`CommentsHelp`): a comment starting on a line from the
//!   block's first line up to, not including, its `end`/`}` line, unless a
//!   disabled range of this cop covers that line range (`start...end`) or
//!   lies within it, as `Range#cover?` decides.
//! * Corrections: `replace` only (edits) without arguments; with
//!   arguments `insert_after` + `remove` (a corrector). Ranges follow
//!   `range_with_surrounding_comma(:right)` and
//!   `range_with_surrounding_space(side: :left)` on the CRLF-normalized
//!   buffer (a `\r\n` counts as one newline).

use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::{Id, Kind};
use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/SymbolProc";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SymbolProc),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g12, 41 offenses), 10 corpus variants (685 offenses), AllowMethodsWithArguments/AllowComments/AllowedMethods/AllowedPatterns/ActiveSupportExtensionsEnabled/TargetRubyVersion 3.4 variants on default repos, edge cases (numblock/itblock, lambdas in patterns and guards, super/zsuper, trailing commas, heredoc args, directives, CRLF, Shift_JIS, Ruby 2.6/2.7/3.4)",
};

pub struct SymbolProc;

struct Cfg {
    allowed: AllowedMethods,
    allow_methods_with_arguments: bool,
    allow_comments: bool,
    active_support: bool,
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for SymbolProc {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_some_and(Value::truthy);
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            allowed: AllowedMethods::from_config(cop_config)?,
            allow_methods_with_arguments: truthy("AllowMethodsWithArguments"),
            allow_comments: truthy("AllowComments"),
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let idx = file.source.line_index();
        // `processed_source.comment_index`: the 1-based lines comments start on.
        let comment_lines: HashSet<usize> = if self.allow_comments {
            crate::directives::comments(file.parse)
                .iter()
                .map(|c| idx.line_of(c.begin) + 1)
                .collect()
        } else {
            HashSet::new()
        };
        let mut w = Walker {
            file,
            cfg: self,
            comment_lines,
            id: 0,
            offenses: vec![],
        };
        let nodes = file.nodes();
        // `visit_branch_node_enter`: the nodes the visitor's enter hook saw.
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::LambdaNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
        ]) {
            if nodes.entered(id) {
                w.id = id;
                w.on_block(nodes.node(id));
            }
        }
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    comment_lines: HashSet<usize>,
    /// The node `on_block` is looking at.
    id: Id,
    offenses: Vec<Offense>,
}

/// The send part of a Parser block node.
enum Dispatch<'pr> {
    Call(ruby_prism::CallNode<'pr>),
    Lambda,
    Super(ruby_prism::SuperNode<'pr>),
    ZSuper,
}

/// A Parser `block`/`numblock`/`itblock` node.
struct BlockLike<'pr> {
    dispatch: Dispatch<'pr>,
    /// The block node's range.
    range: (usize, usize),
    open: Location<'pr>,
    close: Location<'pr>,
    params: Option<Node<'pr>>,
    body: Option<Node<'pr>>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn block_like<'pr>(node: &Node<'pr>) -> Option<BlockLike<'pr>> {
    let (dispatch, block) = if let Some(c) = node.as_call_node() {
        let b = c.block()?.as_block_node()?;
        (Dispatch::Call(c), b)
    } else if let Some(l) = node.as_lambda_node() {
        return Some(BlockLike {
            dispatch: Dispatch::Lambda,
            range: range(node),
            open: l.opening_loc(),
            close: l.closing_loc(),
            params: l.parameters(),
            body: l.body(),
        });
    } else if let Some(s) = node.as_super_node() {
        let b = s.block()?.as_block_node()?;
        (Dispatch::Super(s), b)
    } else {
        (Dispatch::ZSuper, node.as_forwarding_super_node()?.block()?)
    };
    Some(BlockLike {
        dispatch,
        range: range(node),
        open: block.opening_loc(),
        close: block.closing_loc(),
        params: block.parameters(),
        body: block.body(),
    })
}

/// What `symbol_proc?` captures (besides the dispatch node).
struct Match {
    /// The body's method name.
    method: String,
    /// The `args` node's range, for a `block` (not a numblock/itblock).
    args: Option<(usize, usize)>,
}

impl<'pr> Dispatch<'pr> {
    fn method_name(&self) -> &'pr [u8] {
        match self {
            Dispatch::Call(c) => c.name().as_slice(),
            Dispatch::Lambda => b"lambda",
            Dispatch::Super(_) | Dispatch::ZSuper => b"super",
        }
    }

    fn arguments(&self) -> Option<ruby_prism::ArgumentsNode<'pr>> {
        match self {
            Dispatch::Call(c) => c.arguments(),
            Dispatch::Super(s) => s.arguments(),
            Dispatch::Lambda | Dispatch::ZSuper => None,
        }
    }

    /// `send_node.loc.begin` when `parenthesized?`.
    fn open_paren(&self) -> Option<usize> {
        match self {
            Dispatch::Call(c) => {
                if c.closing_loc().is_some_and(|l| l.as_slice() == b")") {
                    c.opening_loc().map(|l| l.start() as usize)
                } else {
                    None
                }
            }
            Dispatch::Super(s) => {
                s.rparen_loc()?;
                s.lparen_loc().map(|l| l.start() as usize)
            }
            Dispatch::Lambda | Dispatch::ZSuper => None,
        }
    }
}

impl<'pr> Walker<'_, 'pr> {
    fn symbol_proc(&self, b: &BlockLike<'pr>) -> Option<Match> {
        let stmts = b.body.as_ref()?.as_statements_node()?;
        let body = stmts.body();
        if body.len() != 1 {
            return None;
        }
        let call = body.iter().next()?.as_call_node()?;
        if call.is_safe_navigation() || call.arguments().is_some() || call.block().is_some() {
            return None;
        }
        let recv = call.receiver()?;
        let method = name_text(self.file.source, call.name().as_slice(), call.message_loc());
        let params = b.params.as_ref()?;
        if let Some(bp) = params.as_block_parameters_node() {
            if bp.locals().iter().next().is_some() {
                return None;
            }
            let ps = bp.parameters()?;
            let mut reqs = ps.requireds().iter();
            let req = reqs.next()?.as_required_parameter_node()?;
            if reqs.next().is_some()
                || ps.optionals().iter().next().is_some()
                || ps
                    .rest()
                    .is_some_and(|r| r.as_implicit_rest_node().is_none())
                || ps.posts().iter().next().is_some()
                || ps.keywords().iter().next().is_some()
                || ps.keyword_rest().is_some()
                || ps.block().is_some()
            {
                return None;
            }
            let lvar = recv.as_local_variable_read_node()?;
            if lvar.name().as_slice() != req.name().as_slice() {
                return None;
            }
            return Some(Match {
                method,
                args: Some(range(params)),
            });
        }
        if let Some(np) = params.as_numbered_parameters_node() {
            if !self.cfg.numblock || np.maximum() != 1 {
                return None;
            }
            let lvar = recv.as_local_variable_read_node()?;
            if lvar.name().as_slice() != b"_1" {
                return None;
            }
            return Some(Match { method, args: None });
        }
        if params.as_it_parameters_node().is_some() {
            if !self.cfg.itblock || recv.as_it_local_variable_read_node().is_none() {
                return None;
            }
            return Some(Match { method, args: None });
        }
        None
    }

    fn on_block(&mut self, node: &Node<'pr>) {
        let Some(b) = block_like(node) else {
            return;
        };
        let Some(m) = self.symbol_proc(&b) else {
            return;
        };
        let dispatch_name = b.dispatch.method_name();
        if self.cfg.active_support {
            if let Dispatch::Call(c) = &b.dispatch
                && proc_node(c)
            {
                return;
            }
            if dispatch_name == b"lambda" || dispatch_name == b"proc" {
                return;
            }
        }
        if matches!(b.dispatch, Dispatch::Lambda) && self.in_pattern(node) {
            return;
        }
        if let Dispatch::Call(c) = &b.dispatch
            && let Some(recv) = c.receiver()
        {
            // `unsafe_hash_usage?` / `unsafe_array_usage?`
            if recv.as_hash_node().is_some() && matches!(dispatch_name, b"reject" | b"select") {
                return;
            }
            if recv.as_array_node().is_some() && matches!(dispatch_name, b"min" | b"max") {
                return;
            }
        }
        let dispatch_text = match &b.dispatch {
            Dispatch::Call(c) => name_text(self.file.source, dispatch_name, c.message_loc()),
            _ => self.file.source.quote_bytes(dispatch_name).text,
        };
        if self.cfg.allowed.allowed(&dispatch_text) {
            return;
        }
        if self.cfg.allow_methods_with_arguments && b.dispatch.arguments().is_some() {
            return;
        }
        if let Some((s, e)) = m.args
            && self.file.source.raw[s..e].contains(&b',')
        {
            return;
        }
        if self.cfg.allow_comments && self.allow_comments(&b) {
            return;
        }
        self.register_offense(&b, &m.method, &dispatch_text);
    }

    /// `PatternMatchingHelp#in_pattern?` over the ancestor stack.
    fn in_pattern(&self, node: &Node<'pr>) -> bool {
        // The old visitor's stack: the ancestors its enter hook saw,
        // outermost first.
        let nodes = self.file.nodes();
        let mut stack: Vec<&Node<'pr>> = nodes
            .ancestors(self.id)
            .filter(|&a| nodes.entered(a))
            .map(|a| nodes.node(a))
            .collect();
        stack.reverse();
        let mut child = range(node);
        let mut i = stack.len();
        while i > 0 {
            i -= 1;
            let a = stack[i];
            if let Some(n) = a.as_in_node() {
                return range(&n.pattern()) == child;
            }
            if let Some(n) = a.as_match_required_node() {
                return range(&n.pattern()) == child;
            }
            if let Some(n) = a.as_match_predicate_node() {
                return range(&n.pattern()) == child;
            }
            if a.as_statements_node().is_some() {
                continue;
            }
            if a.as_array_pattern_node().is_some()
                || a.as_find_pattern_node().is_some()
                || a.as_hash_pattern_node().is_some()
                || a.as_assoc_node().is_some()
                || a.as_alternation_pattern_node().is_some()
                || a.as_capture_pattern_node().is_some()
                || a.as_parentheses_node().is_some()
            {
                child = range(a);
                continue;
            }
            // `in pat if cond`: the guard holds the pattern in its statements.
            let predicate = if let Some(n) = a.as_if_node() {
                n.predicate()
            } else if let Some(n) = a.as_unless_node() {
                n.predicate()
            } else {
                return false;
            };
            let guard = i > 0
                && stack[i - 1]
                    .as_in_node()
                    .is_some_and(|n| range(&n.pattern()) == range(a));
            return guard && range(&predicate) != child;
        }
        false
    }

    /// `allow_comments?` once `AllowComments` is known to be on.
    fn allow_comments(&self, b: &BlockLike<'pr>) -> bool {
        let idx = self.file.source.line_index();
        let start = idx.line_of(b.range.0) as i64 + 1;
        let end = idx.line_of(b.close.start() as usize) as i64 + 1;
        let contains = (start..end).any(|l| self.comment_lines.contains(&(l as usize)));
        contains && !self.comments_contain_disables(start, end)
    }

    /// `comments_contain_disables?` for the node lines `start...end`.
    fn comments_contain_disables(&self, start: i64, end: i64) -> bool {
        let Some(ranges) = self
            .file
            .comment_config
            .and_then(|cc| cc.disabled_ranges_for(COP_NAME))
        else {
            return false;
        };
        ranges.iter().any(|r| {
            let (b, d) = (r.begin, r.end);
            // `(b..d).cover?(start...end)`
            let covers = start < end && b <= start && start <= d && end - 1 <= d;
            // `(start...end).cover?(b..d)`
            let covered = b <= d && start <= b && b < end && d < end;
            covers || covered
        })
    }

    fn register_offense(&mut self, b: &BlockLike<'pr>, method: &str, block_method: &str) {
        let src = self.file.source;
        let lambda = matches!(b.dispatch, Dispatch::Lambda);
        let (begin, end) = if lambda {
            b.range
        } else {
            (b.open.start() as usize, b.close.end() as usize)
        };
        let message = if lambda {
            let idx = src.line_index();
            let original =
                if idx.line_of(b.open.start() as usize) == idx.line_of(b.close.start() as usize) {
                    format!("`{}`", src.exact_text(b.range.0, b.range.1))
                } else {
                    "a lambda literal with a block".to_string()
                };
            format!("Use `lambda(&:{method})` instead of {original}.")
        } else {
            format!("Pass `&:{method}` as an argument to `{block_method}` instead of a block.")
        };
        let message_state = src.formatted_state(&message);
        let mut o = offense(COP_NAME, Severity::Convention, message, begin, end, None)
            .with_message_state(message_state);
        o.correctable = true;
        if let Some(args) = b.dispatch.arguments() {
            if let Some(c) = self.autocorrect_with_args(b, &args, method) {
                o.corrector = Some(c);
            }
        } else if lambda {
            let text = src.text_bytes(&format!("lambda(&:{method})"));
            o.edits = vec![edit(b.range.0, b.range.1, text)];
        } else {
            let (s, e) = self.block_range_with_space(b);
            o.edits = vec![edit(s, e, src.text_bytes(&format!("(&:{method})")))];
        }
        self.offenses.push(o);
    }

    fn autocorrect_with_args(
        &self,
        b: &BlockLike<'pr>,
        args: &ruby_prism::ArgumentsNode<'pr>,
        method: &str,
    ) -> Option<Corrector> {
        let raw = &self.file.source.raw;
        let last = args.arguments().iter().last()?;
        let (s, mut e) = range(&last);
        // `range_with_surrounding_comma(arg_range, :right)`
        while e < raw.len() && raw[e] == b',' {
            e += 1;
        }
        let mut replacement = format!(" &:{method}");
        if !self.file.source.text(s, e).ends_with(',') {
            replacement.insert(0, ',');
        }
        let mut c = Corrector::new(raw.len());
        c.insert_after(s, e, self.file.source.text_bytes(&replacement))
            .ok()?;
        let (rs, re) = self.block_range_with_space(b);
        c.remove(rs, re).ok()?;
        Some(c)
    }

    /// `block_range_with_space`: from `begin_pos_for_replacement` to the
    /// block's end, widened left over spaces/tabs, then newlines.
    fn block_range_with_space(&self, b: &BlockLike<'pr>) -> (usize, usize) {
        let raw = &self.file.source.raw;
        let begin = match b.dispatch.open_paren() {
            Some(p) if b.dispatch.arguments().is_none() => p,
            _ => b.open.start() as usize,
        };
        let mut pos = begin;
        while pos > 0 && matches!(raw[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && raw[pos - 1] == b'\n' {
            pos -= 1;
            if pos > 0 && raw[pos - 1] == b'\r' {
                pos -= 1;
            }
        }
        (pos, b.close.end() as usize)
    }
}

/// A method name as upstream's `Symbol#to_s` gives it in a message (UTF-8):
/// the selector's text when it spells the name (decoded from the source's
/// encoding; a binary source's bytes spelled, see
/// `SourceFile::exact_text`), otherwise the name itself (operators such
/// as `-@`).
fn name_text(src: &crate::source::SourceFile, name: &[u8], loc: Option<Location<'_>>) -> String {
    match loc {
        Some(l) if l.as_slice() == name => src.exact_text(l.start() as usize, l.end() as usize),
        _ => src.quote_bytes(name).text,
    }
}

/// `proc_node?`: `(send (const {nil? cbase} :Proc) :new)`.
fn proc_node(c: &ruby_prism::CallNode<'_>) -> bool {
    !c.is_safe_navigation()
        && c.name().as_slice() == b"new"
        && c.arguments().is_none()
        && c.receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Proc"]))
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}
