//! `Style/MethodCallWithArgsParentheses`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend`/`on_yield` (never
//! `super`) with one of two styles:
//!
//! * `require_parentheses` reports a call with arguments and without
//!   parentheses (the Parser `send` range), unless allowed by name, an
//!   operator or setter, a macro (`IgnoreMacros`), or a call with a `do`
//!   block that is itself a command argument.
//! * `omit_parentheses` (`OmitParentheses`) reports the `(`...`)` of a call
//!   that passes a long list of filters, and only once its exact correction
//!   is verified by reparsing (`ReparsedEquivalence`, in
//!   [`super::mixins::reparsed_equivalence`], with whitespace and line
//!   continuations ignored outside literals, since Parser does not record
//!   them).
//!
//! The filters look at Parser parents, ancestors and siblings, rebuilt here
//! from Prism's ancestors as a [`P`] chain (see [`Finder::chain`]): a call
//! with a literal block is that block's child, `StatementsNode`s with two or
//! more statements are `begin`s (except directly in `(...)`, `#{...}` and a
//! rescue-less `begin`), a rescue modifier's value sits in a `resbody`, a
//! call shorthand assignment (`a.b += 1`) holds a `send`, and so on. Every
//! Prism `CallNode` is a Parser `send`/`csend` (index calls included),
//! except the `=~` of a `MatchWriteNode` (`match_with_lvasgn`).
//!
//! Upstream quirks reproduced: `assignment?` is `setter_method?` on a send
//! (so `a.b = foo(x)` counts as an assignment), `assignment_in_condition?`
//! is true for an assignment anywhere directly in a conditional's body,
//! `inside_string_interpolation?` is any `dstr` ancestor, and a
//! `require_parentheses` correction of `foo  (a)` (two spaces) replaces
//! both spaces and adds no `)`.

use super::mixins::allowed_methods::AllowedMethods;
use super::mixins::reparsed_equivalence as re;
use super::nodes::{Id, Kind, NodeIndex};
use crate::config::value::{Regexp, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit, YieldNode};
use std::sync::Arc;

pub const COP_NAME: &str = "Style/MethodCallWithArgsParentheses";

const REQUIRE_MSG: &str = "Use parentheses for method calls with arguments.";
const OMIT_MSG: &str = "Omit parentheses for method calls with arguments.";

pub const COP: super::Cop = super::Cop {
    native: Some(&MethodCallWithArgsParentheses),
    status: super::Status::Verified,
    notes: "Verified 0 diffs incl. -a/-A: spec corpus (21 configs, 88 offenses, 72 files corrected); 10 real-world runs \
            own+default config (716,580 offenses, all cops) and --only (448,986 offenses, 27,209 files corrected); \
            -c variants on the 5 default repos, offenses/-a/-A each: require_parentheses (227,819), TargetRubyVersion 3.4 \
            (require and omit), omit_parentheses (216,408), AllowParenthesesInMultilineCall/Chaining/CamelCaseMethod/\
            StringInterpolation (212,669/204,423/187,592/212,921), AllowedMethods+AllowedPatterns (58,029), IgnoreMacros \
            false (421,731), IncludedMacros+IncludedMacroPatterns (313,025); edge cases (macros, yield/super, forwarding, \
            operators/setters, &., chains, interpolation, default args, when/ternary/range/&&, heredocs, endless defs, \
            it/numbered blocks, multi-line calls, comments, CRLF, Latin-1, binary, invalid UTF-8, BOM, directives) at \
            Ruby 2.7 and 3.4; `it` blocks at 2.7/3.3/3.4/4.0 with default, parser_whitequark and parser_prism engines \
            (an `it` read is `(send nil :it)` unless Config#it_block); bridged (configure Err): IncludedMacros or \
            IncludedMacroPatterns not an array of strings, a pattern that does not compile, AllowedPatterns entries that \
            are not strings/regexps or do not compile",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MethodCallWithArgsParentheses;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Require,
    Omit,
}

struct Configured {
    style: Style,
    allowed: AllowedMethods,
    ignore_macros: bool,
    included_macros: Vec<String>,
    included_patterns: Vec<Arc<Regexp>>,
    multiline: bool,
    chaining: bool,
    camel_case: bool,
    interpolation: bool,
    safe: bool,
    parser: re::Parser,
    /// `Config#it_block`: whether an `it` read is an `lvar` (in an
    /// `itblock`) rather than Parser's `(send nil :it)`.
    it_block: bool,
}

impl super::NativeCop for MethodCallWithArgsParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle").and_then(Value::as_str) {
            Some("require_parentheses") => Style::Require,
            Some("omit_parentheses") => Style::Omit,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        // `cop_config.fetch(key, []).map(...)`: anything but an array raises.
        let list = |k: &str| -> Result<Vec<Value>, String> {
            match cop_config.get(k) {
                None => Ok(vec![]),
                Some(Value::Array(a)) => Ok((**a).clone()),
                Some(v) => Err(format!("{k} is not an array: {}", v.inspect())),
            }
        };
        let mut included_macros = vec![];
        for v in list("IncludedMacros")? {
            match v {
                // `to_sym`, compared with the method name.
                Value::Str(s) => included_macros.push(s),
                v => return Err(format!("unsupported IncludedMacros entry {}", v.inspect())),
            }
        }
        let mut included_patterns = vec![];
        for v in list("IncludedMacroPatterns")? {
            let re = match v {
                Value::Str(s) => Arc::new(Regexp::new(s, 0)),
                Value::Regexp(r) => r,
                v => {
                    return Err(format!(
                        "unsupported IncludedMacroPatterns entry {}",
                        v.inspect()
                    ));
                }
            };
            if re.compiled().is_none() {
                return Err(format!(
                    "invalid IncludedMacroPatterns entry /{}/",
                    re.source
                ));
            }
            included_patterns.push(re);
        }
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            allowed: AllowedMethods::from_config(cop_config)?,
            ignore_macros: truthy("IgnoreMacros"),
            included_macros,
            included_patterns,
            multiline: truthy("AllowParenthesesInMultilineCall"),
            chaining: truthy("AllowParenthesesInChaining"),
            camel_case: truthy("AllowParenthesesInCamelCaseMethod"),
            interpolation: truthy("AllowParenthesesInStringInterpolation"),
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            parser: re::Parser::for_config(config),
            it_block: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let mut comment_lines: Vec<usize> = file
            .parse
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        comment_lines.sort_unstable();
        let mut finder = Finder {
            cfg: self,
            file,
            src: &file.source.raw,
            index,
            comment_lines,
            stack: vec![],
            offenses: vec![],
            pending: vec![],
        };
        finder.run(file.nodes());
        let mut offenses = finder.offenses;
        let pending = finder.pending;
        if pending.is_empty() {
            return offenses;
        }
        let corrections: Vec<re::Correction> = pending
            .iter()
            .map(|p| re::Correction {
                edits: p.edits.clone(),
                scope: p.scope,
            })
            .collect();
        let opts = re::Options {
            ignore_layout: true,
            ..re::Options::default()
        };
        for k in re::verified_corrections(file.source, self.parser, &corrections, opts) {
            let p = &pending[k];
            let edits = p
                .edits
                .iter()
                .map(|(b, e, t)| Edit {
                    begin: *b,
                    end: *e,
                    replacement: t.clone(),
                    replacement_json: None,
                })
                .collect();
            let mut o = super::util::offense(
                COP_NAME,
                Severity::Convention,
                OMIT_MSG.to_string(),
                p.begin,
                p.end,
                Some(edits),
            );
            o.correction_safe = self.safe;
            offenses.push(o);
        }
        offenses
    }
}

/// An `omit_parentheses` candidate (`@pending_omit_offenses`).
struct Pending {
    begin: usize,
    end: usize,
    edits: Vec<(usize, usize, Vec<u8>)>,
    scope: Option<(usize, usize)>,
}

/// The Parser node types the filters distinguish.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum T {
    #[default]
    Other,
    Send,
    Csend,
    Yield,
    Super,
    /// `block`, `numblock`, `itblock` (a lambda literal too).
    Block,
    Begin,
    Kwbegin,
    Pair,
    Array,
    Hash,
    Range,
    Splat,
    Kwsplat,
    BlockPass,
    If,
    When,
    While,
    Until,
    Case,
    CaseMatch,
    And,
    Or,
    Optarg,
    Kwoptarg,
    Class,
    Module,
    Sclass,
    Def,
    Defs,
    Const,
    /// `lvasgn`... `casgn`, `op_asgn`, `or_asgn`, `and_asgn`.
    Asgn,
    Masgn,
    Rescue,
    Return,
    Next,
    Break,
    Defined,
    MatchPattern,
    MatchPatternP,
    Dstr,
}

/// One Parser node of a chain: the node itself (index 0) or an ancestor,
/// with what the filters ask about it and about its relation to the
/// previous entry (its child on the path).
#[derive(Clone, Copy, Debug, Default)]
struct P {
    t: T,
    /// `source_range.begin_pos` (raw bytes).
    begin: usize,
    single_line: bool,
    /// The child has a non-nil right sibling (`right_sibling`).
    next_sib: bool,
    /// Block: the child is its send. If: the child is its condition.
    first: bool,
    /// Send/Csend/Super/Yield: the child is one of `arguments`.
    arg: bool,
    /// Send/Csend: `index_argument?` for the child.
    index_arg: bool,
    /// Begin/Array/Hash: `loc.begin`; If: ternary; And/Or: `&&`/`||`;
    /// Block: braces; Def/Defs: endless.
    flag: bool,
    /// Block: `class_constructor?`.
    ctor: bool,
    /// `assignment?`, with `loc.operator.begin_pos`.
    asgn_op: Option<usize>,
    /// Send/Csend/Super/Yield: `operator_method? || setter_method?`.
    op_or_setter: bool,
    /// Send/Csend/Super/Yield: `parenthesized?`.
    parens: bool,
    /// Send: an argument is a `&&`/`||`.
    logical_arg: bool,
    /// If: the child is its condition; the `if`'s index in the stack.
    condition_of: Option<usize>,
}

impl P {
    fn is_call(&self) -> bool {
        matches!(self.t, T::Send | T::Csend | T::Super | T::Yield)
    }

    fn conditional(&self) -> bool {
        matches!(self.t, T::If | T::While | T::Until | T::Case | T::CaseMatch)
    }
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start()
        && la.end() == lb.end()
        && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// rubocop-ast's `OPERATOR_METHODS`.
fn operator_method(name: &[u8]) -> bool {
    matches!(
        name,
        b"|" | b"^"
            | b"&"
            | b"<=>"
            | b"=="
            | b"==="
            | b"=~"
            | b">"
            | b">="
            | b"<"
            | b"<="
            | b"<<"
            | b">>"
            | b"+"
            | b"-"
            | b"*"
            | b"/"
            | b"%"
            | b"**"
            | b"~"
            | b"+@"
            | b"-@"
            | b"!@"
            | b"~@"
            | b"[]"
            | b"[]="
            | b"!"
            | b"!="
            | b"!~"
            | b"`"
    )
}

/// `&&`/`||` (`logical_operator?` of an `and`/`or`).
fn logical(node: &Node<'_>) -> bool {
    if let Some(a) = node.as_and_node() {
        return a.operator_loc().as_slice() == b"&&";
    }
    if let Some(o) = node.as_or_node() {
        return o.operator_loc().as_slice() == b"||";
    }
    false
}

/// The Parser arguments of a call (a block-pass included).
fn call_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        v.push(b);
    }
    v
}

/// The candidate: a `send`/`csend` or a `yield`.
enum Subject<'a, 'pr> {
    Call(&'a CallNode<'pr>),
    Yield(&'a YieldNode<'pr>),
}

impl<'pr> Subject<'_, 'pr> {
    fn name(&self) -> &'pr [u8] {
        match self {
            Subject::Call(c) => c.name().as_slice(),
            Subject::Yield(_) => b"yield",
        }
    }

    fn args(&self) -> Vec<Node<'pr>> {
        match self {
            Subject::Call(c) => call_args(c),
            Subject::Yield(y) => y
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default(),
        }
    }

    fn receiver(&self) -> Option<Node<'pr>> {
        match self {
            Subject::Call(c) => c.receiver(),
            Subject::Yield(_) => None,
        }
    }

    /// The Parser node's range.
    fn range(&self) -> (usize, usize) {
        match self {
            Subject::Call(c) => super::util::send_range(c),
            Subject::Yield(y) => {
                let l = y.location();
                (l.start() as usize, l.end() as usize)
            }
        }
    }

    /// `loc.begin`/`loc.end` when `parenthesized?` (`loc.end` is `)`).
    fn parens(&self) -> Option<(usize, usize)> {
        let (o, c) = match self {
            Subject::Call(c) => (c.opening_loc()?, c.closing_loc()?),
            Subject::Yield(y) => (y.lparen_loc()?, y.rparen_loc()?),
        };
        (c.as_slice() == b")").then_some((o.start() as usize, c.start() as usize))
    }

    /// The end of `loc.selector` (`loc.keyword` for `yield`).
    fn selector_end(&self) -> Option<usize> {
        match self {
            Subject::Call(c) => c.message_loc().map(|m| m.end() as usize),
            Subject::Yield(y) => Some(y.keyword_loc().end() as usize),
        }
    }

    fn literal_block(&self) -> Option<ruby_prism::BlockNode<'pr>> {
        match self {
            Subject::Call(c) => c.block().and_then(|b| b.as_block_node()),
            Subject::Yield(_) => None,
        }
    }

    fn setter(&self) -> bool {
        match self {
            Subject::Call(c) => c.equal_loc().is_some(),
            Subject::Yield(_) => false,
        }
    }

    fn implicit_call(&self) -> bool {
        match self {
            Subject::Call(c) => c.name().as_slice() == b"call" && c.message_loc().is_none(),
            Subject::Yield(_) => false,
        }
    }
}

struct Finder<'a, 'f, 'pr> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    index: &'a crate::source::LineIndex,
    /// Sorted 0-based lines of the comments' starts.
    comment_lines: Vec<usize>,
    /// The Prism ancestors of the node being visited, itself included.
    stack: Vec<&'a Node<'pr>>,
    offenses: Vec<Offense>,
    pending: Vec<Pending>,
}

impl<'pr> Finder<'_, '_, 'pr> {
    fn line(&self, byte: usize) -> usize {
        self.index.line_of(byte)
    }

    fn single_line(&self, b: usize, e: usize) -> bool {
        self.line(b) == self.line(e)
    }

    fn loc_p(&self, t: T, node: &Node<'_>) -> P {
        let l = node.location();
        P {
            t,
            begin: l.start() as usize,
            single_line: self.single_line(l.start() as usize, l.end() as usize),
            ..P::default()
        }
    }

    /// The entry of a Parser `block` for Prism's block of `owner` (a call,
    /// `super`, `zsuper`) or a lambda literal.
    fn block_p(
        &self,
        begin: usize,
        opening: ruby_prism::Location<'_>,
        closing: ruby_prism::Location<'_>,
    ) -> P {
        P {
            t: T::Block,
            begin,
            single_line: self.single_line(opening.start() as usize, closing.start() as usize),
            flag: closing.as_slice() == b"}",
            ..P::default()
        }
    }

    /// The entry of a call-like node for its child `child` (`gc` below it).
    fn call_p(
        &self,
        t: T,
        node: &Node<'pr>,
        args: &[Node<'pr>],
        receiver: Option<Node<'pr>>,
        child: &Node<'pr>,
        gc: Option<&Node<'pr>>,
    ) -> P {
        let mut p = self.loc_p(t, node);
        if let Some(c) = node.as_call_node() {
            let (b, e) = super::util::send_range(&c);
            p.single_line = self.single_line(b, e);
        }
        if receiver.as_ref().is_some_and(|r| same(r, child)) {
            p.next_sib = true;
            return p;
        }
        let arg = if child.as_arguments_node().is_some() {
            gc
        } else {
            Some(child)
        };
        if let Some(arg) = arg
            && let Some(i) = args.iter().position(|a| same(a, arg))
        {
            p.arg = true;
            p.next_sib = i + 1 < args.len();
            if let Some(c) = node.as_call_node() {
                match c.name().as_slice() {
                    b"[]" => p.index_arg = true,
                    b"[]=" => p.index_arg = i + 1 < args.len(),
                    _ => {}
                }
            }
        }
        p
    }

    /// The Parser chain of the node on top of the stack: itself, then its
    /// Parser ancestors, innermost first.
    fn chain(&self, me: P) -> Vec<P> {
        let stack = &self.stack;
        let n = stack.len();
        let mut out = vec![me];
        if let Some(c) = stack[n - 1].as_call_node()
            && let Some(b) = c.block().and_then(|b| b.as_block_node())
        {
            let mut p = self.block_p(
                c.location().start() as usize,
                b.opening_loc(),
                b.closing_loc(),
            );
            p.first = true;
            p.next_sib = true;
            p.ctor = super::util::is_class_constructor_send(&c);
            out.push(p);
        }
        let mut j = n - 1;
        while j > 0 {
            j -= 1;
            let p = stack[j];
            let c = stack[j + 1];
            let gc = stack.get(j + 2).copied();
            let parent = if j > 0 { Some(stack[j - 1]) } else { None };
            if p.as_program_node().is_some() {
                break;
            }
            if let Some(s) = p.as_statements_node() {
                let body = s.body();
                let holder = parent.is_some_and(|g| {
                    g.as_parentheses_node().is_some()
                        || g.as_embedded_statements_node().is_some()
                        || g.as_begin_node().is_some_and(|b| {
                            b.begin_keyword_loc().is_some()
                                && b.rescue_clause().is_none()
                                && b.ensure_clause().is_none()
                        })
                });
                if body.len() >= 2 && !holder {
                    let mut e = self.loc_p(T::Begin, p);
                    e.next_sib = !body.last().is_some_and(|l| same(&l, c));
                    out.push(e);
                }
                continue;
            }
            if p.as_arguments_node().is_some()
                || p.as_else_node().is_some()
                || p.as_ensure_node().is_some()
                || p.as_implicit_node().is_some()
                || p.as_block_parameters_node().is_some()
                || p.as_match_write_node().is_some()
                || p.as_forwarding_super_node().is_some()
            {
                continue;
            }
            if let Some(b) = p.as_begin_node() {
                let explicit = b.begin_keyword_loc().is_some();
                let rescue = b.rescue_clause().is_some();
                let ensure = b.ensure_clause().is_some();
                let mut l = self.loc_p(T::Other, p);
                if c.as_ensure_node().is_none() {
                    if rescue {
                        l.t = T::Rescue;
                        l.next_sib = c.as_statements_node().is_some()
                            || (c.as_rescue_node().is_some() && b.else_clause().is_some());
                        out.push(l);
                    }
                    if ensure {
                        l.t = T::Other;
                        l.next_sib = true;
                        out.push(l);
                    }
                } else {
                    l.t = T::Other;
                    l.next_sib = false;
                    out.push(l);
                }
                if explicit {
                    let mut k = self.loc_p(T::Kwbegin, p);
                    if !rescue
                        && !ensure
                        && let (Some(s), Some(gc)) = (b.statements(), gc)
                    {
                        k.next_sib = !s.body().iter().last().is_some_and(|l| same(&l, gc));
                    }
                    out.push(k);
                }
                continue;
            }
            if let Some(r) = p.as_rescue_node() {
                if r.subsequent().is_some_and(|s| same(&s.as_node(), c)) {
                    continue;
                }
                let exceptions: Vec<Node<'pr>> = r.exceptions().iter().collect();
                if let Some(i) = exceptions.iter().position(|e| same(e, c)) {
                    let mut a = self.loc_p(T::Array, p);
                    a.next_sib = i + 1 < exceptions.len();
                    out.push(a);
                }
                let mut rb = self.loc_p(T::Other, p);
                rb.next_sib = if r.statements().is_some_and(|s| same(&s.as_node(), c)) {
                    false
                } else {
                    r.statements().is_some()
                };
                out.push(rb);
                continue;
            }
            if let Some(m) = p.as_rescue_modifier_node() {
                if same(&m.expression(), c) {
                    let mut e = self.loc_p(T::Rescue, p);
                    e.next_sib = true;
                    out.push(e);
                } else {
                    out.push(self.loc_p(T::Other, p));
                    out.push(self.loc_p(T::Rescue, p));
                }
                continue;
            }
            if let Some(call) = p.as_call_node() {
                if call
                    .block()
                    .is_some_and(|b| b.as_block_node().is_some() && same(&b, c))
                {
                    continue;
                }
                if parent.is_some_and(|g| g.as_match_write_node().is_some()) {
                    out.push(self.loc_p(T::Other, p));
                    continue;
                }
                let args = call_args(&call);
                let t = if call.is_safe_navigation() {
                    T::Csend
                } else {
                    T::Send
                };
                let mut e = self.call_p(t, p, &args, call.receiver(), c, gc);
                e.op_or_setter =
                    operator_method(call.name().as_slice()) || call.equal_loc().is_some();
                e.asgn_op = call.equal_loc().map(|l| l.start() as usize);
                e.parens = call.closing_loc().is_some_and(|l| l.as_slice() == b")");
                e.logical_arg = args.iter().any(logical);
                out.push(e);
                if let Some(b) = call.block().and_then(|b| b.as_block_node()) {
                    let mut bp = self.block_p(
                        call.location().start() as usize,
                        b.opening_loc(),
                        b.closing_loc(),
                    );
                    bp.first = true;
                    bp.next_sib = true;
                    bp.ctor = super::util::is_class_constructor_send(&call);
                    out.push(bp);
                }
                continue;
            }
            if let Some(s) = p.as_super_node() {
                if s.block()
                    .is_some_and(|b| b.as_block_node().is_some() && same(&b, c))
                {
                    continue;
                }
                let mut args: Vec<Node<'pr>> = s
                    .arguments()
                    .map(|a| a.arguments().iter().collect())
                    .unwrap_or_default();
                if let Some(b) = s.block()
                    && b.as_block_argument_node().is_some()
                {
                    args.push(b);
                }
                let mut e = self.call_p(T::Super, p, &args, None, c, gc);
                e.parens = s.rparen_loc().is_some();
                out.push(e);
                if let Some(b) = s.block().and_then(|b| b.as_block_node()) {
                    let mut bp = self.block_p(
                        s.location().start() as usize,
                        b.opening_loc(),
                        b.closing_loc(),
                    );
                    bp.first = true;
                    bp.next_sib = true;
                    out.push(bp);
                }
                continue;
            }
            if let Some(y) = p.as_yield_node() {
                let args: Vec<Node<'pr>> = y
                    .arguments()
                    .map(|a| a.arguments().iter().collect())
                    .unwrap_or_default();
                let mut e = self.call_p(T::Yield, p, &args, None, c, gc);
                e.parens = y.rparen_loc().is_some();
                out.push(e);
                continue;
            }
            if let Some(b) = p.as_block_node() {
                let begin = parent.map_or(p.location().start() as usize, |g| {
                    g.location().start() as usize
                });
                let mut e = self.block_p(begin, b.opening_loc(), b.closing_loc());
                e.ctor = parent
                    .and_then(|g| g.as_call_node())
                    .is_some_and(|g| super::util::is_class_constructor_send(&g));
                e.next_sib = b.parameters().is_some_and(|x| same(&x, c)) && b.body().is_some();
                out.push(e);
                continue;
            }
            if let Some(l) = p.as_lambda_node() {
                let mut e = self.block_p(
                    l.location().start() as usize,
                    l.opening_loc(),
                    l.closing_loc(),
                );
                e.next_sib = l.parameters().is_some_and(|x| same(&x, c)) && l.body().is_some();
                out.push(e);
                continue;
            }
            // `c` is an element of `list` followed by another. `c` (a child
            // of a sibling of the statements, or of the statements itself)
            // lies within the list's span only when it is one of its
            // elements, so this needs no scan of the list.
            let later = |list: ruby_prism::NodeList<'pr>, c: &Node<'pr>| -> bool {
                let (Some(first), Some(last)) = (list.first(), list.last()) else {
                    return false;
                };
                let l = c.location();
                !same(&last, c)
                    && l.start() >= first.location().start()
                    && l.end() <= last.location().end()
            };
            let stmt_later = |s: Option<ruby_prism::StatementsNode<'pr>>| -> bool {
                match (s, gc) {
                    (Some(s), Some(gc)) => later(s.body(), gc),
                    _ => false,
                }
            };
            let mut e = self.loc_p(T::Other, p);
            if let Some(x) = p.as_parentheses_node() {
                e.t = T::Begin;
                e.flag = true;
                e.next_sib = stmt_later(x.body().and_then(|b| b.as_statements_node()));
            } else if let Some(x) = p.as_embedded_statements_node() {
                e.t = T::Begin;
                e.flag = true;
                e.next_sib = stmt_later(x.statements());
            } else if let Some(x) = p.as_interpolated_string_node() {
                e.t = T::Dstr;
                e.next_sib = later(x.parts(), c);
            } else if let Some(x) = p.as_keyword_hash_node() {
                e.t = T::Hash;
                e.next_sib = later(x.elements(), c);
            } else if let Some(x) = p.as_hash_node() {
                e.t = T::Hash;
                e.flag = true;
                e.next_sib = later(x.elements(), c);
            } else if let Some(x) = p.as_assoc_node() {
                e.t = T::Pair;
                e.next_sib = same(&x.key(), c);
            } else if p.as_assoc_splat_node().is_some() {
                e.t = T::Kwsplat;
            } else if p.as_splat_node().is_some() {
                e.t = T::Splat;
            } else if p.as_block_argument_node().is_some() {
                e.t = T::BlockPass;
            } else if let Some(x) = p.as_array_node() {
                e.t = T::Array;
                e.flag = x.opening_loc().is_some();
                e.next_sib = later(x.elements(), c);
            } else if let Some(x) = p.as_range_node() {
                e.t = T::Range;
                e.next_sib = x.left().is_some_and(|l| same(&l, c)) && x.right().is_some();
            } else if let Some(x) = p.as_and_node() {
                e.t = T::And;
                e.flag = logical(p);
                e.next_sib = same(&x.left(), c);
            } else if let Some(x) = p.as_or_node() {
                e.t = T::Or;
                e.flag = logical(p);
                e.next_sib = same(&x.left(), c);
            } else if let Some(x) = p.as_if_node() {
                let guard = parent
                    .and_then(|g| g.as_in_node())
                    .is_some_and(|g| same(&g.pattern(), p));
                if !guard {
                    e.t = T::If;
                    e.flag = x.if_keyword_loc().is_none();
                    e.first = same(&x.predicate(), c);
                    e.condition_of = e.first.then_some(j);
                    e.next_sib = if e.first {
                        x.statements().is_some()
                    } else if x.statements().is_some_and(|s| same(&s.as_node(), c)) {
                        x.subsequent().is_some()
                    } else {
                        false
                    };
                }
            } else if let Some(x) = p.as_unless_node() {
                let guard = parent
                    .and_then(|g| g.as_in_node())
                    .is_some_and(|g| same(&g.pattern(), p));
                if !guard {
                    e.t = T::If;
                    e.first = same(&x.predicate(), c);
                    e.condition_of = e.first.then_some(j);
                    // (if cond else_body then_body)
                    e.next_sib = if e.first {
                        x.else_clause().is_some()
                    } else if x.else_clause().is_some_and(|s| same(&s.as_node(), c)) {
                        x.statements().is_some()
                    } else {
                        false
                    };
                }
            } else if p.as_case_node().is_some() {
                e.t = T::Case;
            } else if p.as_case_match_node().is_some() {
                e.t = T::CaseMatch;
            } else if let Some(x) = p.as_when_node() {
                e.t = T::When;
                e.next_sib = later(x.conditions(), c)
                    || (x.conditions().iter().any(|w| same(&w, c)) && x.statements().is_some());
            } else if let Some(x) = p.as_while_node() {
                if !x.is_begin_modifier() {
                    e.t = T::While;
                    e.first = same(&x.predicate(), c);
                    e.next_sib = e.first && x.statements().is_some();
                }
            } else if let Some(x) = p.as_until_node() {
                if !x.is_begin_modifier() {
                    e.t = T::Until;
                    e.first = same(&x.predicate(), c);
                    e.next_sib = e.first && x.statements().is_some();
                }
            } else if let Some(x) = p.as_def_node() {
                e.t = if x.receiver().is_some() {
                    T::Defs
                } else {
                    T::Def
                };
                e.flag = x.end_keyword_loc().is_none();
            } else if p.as_optional_parameter_node().is_some() {
                e.t = T::Optarg;
            } else if p.as_optional_keyword_parameter_node().is_some() {
                e.t = T::Kwoptarg;
            } else if p.as_class_node().is_some() {
                e.t = T::Class;
            } else if p.as_module_node().is_some() {
                e.t = T::Module;
            } else if p.as_singleton_class_node().is_some() {
                e.t = T::Sclass;
            } else if p.as_constant_path_node().is_some() {
                e.t = T::Const;
            } else if let Some(x) = p.as_multi_write_node() {
                let mut m = e;
                m.t = T::Masgn;
                m.asgn_op = Some(x.operator_loc().start() as usize);
                if same(&x.value(), c) {
                    e = m;
                } else {
                    e.next_sib = true;
                    out.push(e);
                    e = m;
                    e.next_sib = true;
                }
            } else if let Some(x) = p.as_return_node() {
                e.t = T::Return;
                e.next_sib = x.arguments().is_some_and(|a| match gc {
                    Some(gc) => later(a.arguments(), gc),
                    None => false,
                });
            } else if let Some(x) = p.as_next_node() {
                e.t = T::Next;
                e.next_sib = x.arguments().is_some_and(|a| match gc {
                    Some(gc) => later(a.arguments(), gc),
                    None => false,
                });
            } else if let Some(x) = p.as_break_node() {
                e.t = T::Break;
                e.next_sib = x.arguments().is_some_and(|a| match gc {
                    Some(gc) => later(a.arguments(), gc),
                    None => false,
                });
            } else if p.as_defined_node().is_some() {
                e.t = T::Defined;
            } else if p.as_match_predicate_node().is_some() {
                e.t = T::MatchPatternP;
            } else if p.as_match_required_node().is_some() {
                e.t = T::MatchPattern;
            } else if let Some(op) = asgn_operator(p) {
                e.t = T::Asgn;
                e.asgn_op = Some(op);
                if let Some(recv) = shorthand_call_receiver(p, c) {
                    // `a.b += 1`, `a[i] += 1`: the child is in the `send`.
                    let mut s = e;
                    s.t = T::Send;
                    s.asgn_op = None;
                    s.next_sib = recv;
                    s.arg = !recv;
                    out.push(s);
                } else if !same(&asgn_value(p), c) {
                    e.next_sib = true;
                }
            }
            out.push(e);
        }
        out
    }

    /// `reparse_scope`: the innermost `def`/`defs`/`class`/`module`/`sclass`
    /// met descending from the root through the nodes containing the range.
    fn reparse_scope(&self, begin: usize, end: usize) -> Option<(usize, usize)> {
        let mut scope = None;
        for anc in &self.stack {
            let l = anc.location();
            if (l.start() as usize) > begin || (l.end() as usize) < end {
                break;
            }
            if anc.as_def_node().is_some()
                || anc.as_class_node().is_some()
                || anc.as_module_node().is_some()
                || anc.as_singleton_class_node().is_some()
            {
                scope = Some((l.start() as usize, l.end() as usize));
            }
        }
        scope
    }

    fn me(&self, s: &Subject<'_, 'pr>) -> P {
        let (b, e) = s.range();
        P {
            t: match s {
                Subject::Call(c) if c.is_safe_navigation() => T::Csend,
                Subject::Call(_) => T::Send,
                Subject::Yield(_) => T::Yield,
            },
            begin: b,
            single_line: self.single_line(b, e),
            ..P::default()
        }
    }

    fn check(&mut self, s: Subject<'_, 'pr>) {
        match self.cfg.style {
            Style::Require => self.require_parentheses(&s),
            Style::Omit => self.omit_parentheses(&s),
        }
    }

    // ---- require_parentheses ----

    fn require_parentheses(&mut self, s: &Subject<'_, 'pr>) {
        let name = String::from_utf8_lossy(s.name());
        if self.cfg.allowed.allowed(&name) || self.cfg.allowed.matches_allowed_pattern(&name) {
            return;
        }
        let args = s.args();
        let chain = self.chain(self.me(s));
        if self.eligible_for_parentheses_omission(s, &chain, &name) {
            return;
        }
        if args.is_empty() || s.parens().is_some() {
            return;
        }
        let Some(sel_end) = s.selector_end() else {
            return;
        };
        let (begin, end) = s.range();
        let parenthesized = self.args_parenthesized(&args);
        let resize = if parenthesized { 2 } else { 1 };
        let ab_end = self.advance_chars(sel_end, resize);
        let mut corrector = Corrector::new(self.src.len());
        let mut ok = corrector.replace(sel_end, ab_end, "(").is_ok();
        if !parenthesized {
            ok = ok && corrector.insert_after(end, end, ")").is_ok();
        }
        let mut o = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: REQUIRE_MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector: ok.then_some(corrector),
            ..Default::default()
        };
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }

    /// The byte `n` characters after `byte` (past the end: `byte + n`).
    fn advance_chars(&self, byte: usize, n: usize) -> usize {
        let chars = self.index.char_offset(byte) + n;
        super::util::byte_at_char(self.file.source, chars)
    }

    fn eligible_for_parentheses_omission(
        &self,
        s: &Subject<'_, 'pr>,
        chain: &[P],
        name: &str,
    ) -> bool {
        if self.do_end_block_in_command_arguments(s, chain) {
            return true;
        }
        if operator_method(s.name()) || s.setter() {
            return true;
        }
        // ignored_macro?
        self.cfg.ignore_macros
            && s.receiver().is_none()
            && self.in_macro_scope(chain, 0)
            && !self.cfg.included_macros.iter().any(|m| m == name)
            && !self.cfg.included_patterns.iter().any(|p| p.is_match(name))
    }

    /// `in_macro_scope?` of `chain[k]`.
    fn in_macro_scope(&self, chain: &[P], k: usize) -> bool {
        let Some(p) = chain.get(k + 1) else {
            return true; // root?
        };
        match p.t {
            T::Class | T::Module | T::Sclass => true,
            T::Block if p.ctor => true,
            T::Kwbegin | T::Begin | T::Block => self.in_macro_scope(chain, k + 1),
            T::If => {
                p.condition_of.is_none_or(|i| self.condition_is_branch(i))
                    && self.in_macro_scope(chain, k + 1)
            }
            _ => false,
        }
    }

    /// Whether the `if`/`unless` at `stack[i]` has a branch equal to its
    /// condition. Upstream's `(if _condition <%0 _>)` finds the node among
    /// the branches by `==`, so it takes such a condition (`if puts 1 then
    /// puts 1 end`) for a branch.
    fn condition_is_branch(&self, i: usize) -> bool {
        let (condition, statements, other) = if let Some(x) = self.stack[i].as_if_node() {
            (x.predicate(), x.statements(), x.subsequent())
        } else if let Some(x) = self.stack[i].as_unless_node() {
            let other = x.else_clause().map(|e| e.as_node());
            (x.predicate(), x.statements(), other)
        } else {
            return false;
        };
        let other = match other {
            Some(o) => match o.as_else_node() {
                Some(e) => e.statements().map(|s| s.as_node()),
                None => Some(o), // elsif
            },
            None => None,
        };
        let encoding = self.file.source.encoding();
        let parser = &self.cfg.parser;
        let eq = super::util::ParserEq {
            src: self.src,
            file_path: Some(self.file.path.as_os_str().as_encoded_bytes()),
            fold_signed_numeric: parser.whitequark,
            legacy_static_regexp: parser.whitequark && parser.target < 3.3,
            it_blocks: self.cfg.it_block,
            stale_heredoc_hash: false,
            transcoded: !encoding.is_binary() && encoding.name != "UTF-8",
            numblock: parser.target >= 2.7,
        };
        [statements.map(|s| s.as_node()), other]
            .into_iter()
            .flatten()
            .any(|branch| eq.equals_body(&condition, branch))
    }

    fn do_end_block_in_command_arguments(&self, s: &Subject<'_, 'pr>, chain: &[P]) -> bool {
        let Some(b) = s.literal_block() else {
            return false;
        };
        if b.closing_loc().as_slice() != b"end" {
            return false;
        }
        // chain[1] is the block; walk its ancestors.
        for anc in &chain[2..] {
            if anc.is_call() && !anc.op_or_setter && anc.arg {
                return !anc.parens;
            }
            let boundary = matches!(
                anc.t,
                T::Block
                    | T::Def
                    | T::Defs
                    | T::Class
                    | T::Module
                    | T::Sclass
                    | T::Kwbegin
                    | T::Break
                    | T::Next
                    | T::Return
            ) || (matches!(anc.t, T::Send | T::Csend) && anc.index_arg)
                || (matches!(anc.t, T::Begin | T::Array | T::Hash) && anc.flag);
            if boundary {
                return false;
            }
        }
        false
    }

    // ---- omit_parentheses ----

    fn omit_parentheses(&mut self, s: &Subject<'_, 'pr>) {
        let Some((open, close)) = s.parens() else {
            return;
        };
        let args = s.args();
        let chain = self.chain(self.me(s));
        // inside_endless_method_def?
        if !args.is_empty()
            && chain[1..]
                .iter()
                .any(|p| matches!(p.t, T::Def | T::Defs) && p.flag)
        {
            return;
        }
        if self.require_parentheses_for_hash_value_omission(&args, &chain) {
            return;
        }
        // syntax_like_method_call?
        if s.implicit_call() || operator_method(s.name()) {
            return;
        }
        // method_call_before_constant_resolution?
        if chain.get(1).is_some_and(|p| p.t == T::Const) {
            return;
        }
        if self.legitimate_call_with_parentheses(s, &args, &chain, close) {
            return;
        }
        // allowed_camel_case_method_call?
        if s.name().first().is_some_and(u8::is_ascii_uppercase)
            && (args.is_empty() || self.cfg.camel_case)
        {
            return;
        }
        // allowed_string_interpolation_method_call?
        if self.cfg.interpolation && inside_string_interpolation(&chain) {
            return;
        }
        if self.code_after_closing_parenthesis_on_its_own_line(&args, close) {
            return;
        }
        if let Some(first) = args.first() {
            let from = self.line(open);
            let to = self.line(first.location().start() as usize);
            let i = self.comment_lines.partition_point(|&l| l < from);
            if self.comment_lines.get(i).is_some_and(|&l| l < to) {
                return;
            }
        }
        if self.args_parenthesized(&args) {
            return;
        }
        let Some(sel_end) = s.selector_end() else {
            return;
        };
        let (begin, end) = s.range();
        let mut ab_end = self.advance_chars(sel_end, 1);
        let replacement: &[u8] = if self.parentheses_at_the_end_of_multiline_call(begin, end, open)
        {
            while ab_end < self.src.len() && matches!(self.src[ab_end], b' ' | b'\t') {
                ab_end += 1;
            }
            b" \\"
        } else {
            b" "
        };
        let scope = self.reparse_scope(begin, end);
        self.pending.push(Pending {
            begin: open,
            end: close + 1,
            edits: vec![
                (sel_end, ab_end, replacement.to_vec()),
                (close, close + 1, vec![]),
            ],
            scope,
        });
    }

    fn require_parentheses_for_hash_value_omission(&self, args: &[Node<'pr>], chain: &[P]) -> bool {
        let Some(last) = args.last() else {
            return false;
        };
        let elements = if let Some(h) = last.as_keyword_hash_node() {
            h.elements()
        } else if let Some(h) = last.as_hash_node() {
            h.elements()
        } else {
            return false;
        };
        let omitted = elements
            .iter()
            .filter_map(|e| e.as_assoc_node())
            .last()
            .is_some_and(|p| p.value().as_implicit_node().is_some());
        if !omitted {
            return false;
        }
        let Some(parent) = chain.get(1) else {
            return false;
        };
        if parent.conditional() || parent.single_line {
            return true;
        }
        // !last_expression?
        if parent.asgn_op.is_some() {
            chain.get(2).is_some_and(|g| g.next_sib)
        } else {
            parent.next_sib
        }
    }

    fn legitimate_call_with_parentheses(
        &self,
        s: &Subject<'_, 'pr>,
        args: &[Node<'pr>],
        chain: &[P],
        close: usize,
    ) -> bool {
        call_in_literals(chain, 0)
            || chain.get(1).is_some_and(|p| p.t == T::When)
            || self.call_with_ambiguous_arguments(s, args, chain)
            || call_in_logical_operators(chain, 0)
            || call_in_optional_arguments(chain, 0)
            || chain
                .get(1)
                .is_some_and(|p| p.t == T::Class && p.single_line)
            || (self.cfg.multiline && !chain[0].single_line)
            || (self.cfg.chaining && allowed_chained_call(s))
            || assignment_in_condition(chain)
            || command_assignment_in_expression(chain)
            || forwards_anonymous_rest_arguments(args)
            || self.trailing_comma(args, close)
    }

    fn call_with_ambiguous_arguments(
        &self,
        s: &Subject<'_, 'pr>,
        args: &[Node<'pr>],
        chain: &[P],
    ) -> bool {
        // call_with_braced_block?
        if s.literal_block()
            .is_some_and(|b| b.closing_loc().as_slice() == b"}")
        {
            return true;
        }
        // call_in_argument_with_block?
        if chain.get(1).is_some_and(|p| p.t == T::Block)
            && chain
                .get(2)
                .is_some_and(|g| matches!(g.t, T::Send | T::Csend | T::Super | T::Yield))
        {
            return true;
        }
        if call_as_argument_or_chain(chain, 0) || call_in_match_pattern(chain, 0) {
            return true;
        }
        let mut d = Descendants::default();
        if let Some(r) = s.receiver() {
            d.visit(&r);
        }
        for a in args {
            d.visit(a);
        }
        // hash_literal_in_arguments?
        // Without `Config#it_block`, an `it` read is `(send nil :it)`.
        let hash_arg = args.iter().any(|n| {
            n.as_hash_node().is_some()
                || ((n.as_call_node().is_some_and(|c| {
                    !c.is_safe_navigation()
                        && !c.block().is_some_and(|b| b.as_block_node().is_some())
                }) || (!self.cfg.it_block && n.as_it_local_variable_read_node().is_some()))
                    && d.braced_hash)
        });
        if hash_arg {
            return true;
        }
        // ambiguous_range_argument?
        if args
            .first()
            .and_then(|a| a.as_range_node())
            .is_some_and(|r| r.left().is_none())
            || args
                .last()
                .and_then(|a| a.as_range_node())
                .is_some_and(|r| r.right().is_none())
        {
            return true;
        }
        d.ambiguous
    }

    fn code_after_closing_parenthesis_on_its_own_line(
        &self,
        args: &[Node<'pr>],
        close: usize,
    ) -> bool {
        let Some(last) = args.last() else {
            return false;
        };
        if self.line(last.location().end() as usize) == self.line(close) {
            return false;
        }
        let line_end = super::util::line_end_of(self.src, close);
        let rest = trim(&self.src[close + 1..line_end.max(close + 1)]);
        !rest.is_empty() && rest[0] != b'#'
    }

    fn parentheses_at_the_end_of_multiline_call(
        &self,
        begin: usize,
        end: usize,
        open: usize,
    ) -> bool {
        if self.single_line(begin, end) {
            return false;
        }
        let line_end = super::util::line_end_of(self.src, open);
        self.src[open + 1..line_end.max(open + 1)]
            .iter()
            .all(|&c| matches!(c, b' ' | b'\t' | b'\r' | b'\n' | 0x0b | 0x0c))
    }

    /// `args_parenthesized?`: one argument, a `(expr)` whose parentheses
    /// can merge with the call's.
    fn args_parenthesized(&self, args: &[Node<'pr>]) -> bool {
        if args.len() != 1 {
            return false;
        }
        let Some(paren) = args[0].as_parentheses_node() else {
            return false;
        };
        let Some(stmts) = paren.body().and_then(|b| b.as_statements_node()) else {
            return false;
        };
        let body: Vec<Node<'pr>> = stmts.body().iter().collect();
        if body.len() != 1 || !mergeable_parentheses(&body[0]) {
            return false;
        }
        // semicolon_around_grouped_expression?
        let pl = paren.location();
        let el = body[0].location();
        let (eb, ee) = (el.start() as usize, el.end() as usize);
        !self
            .file
            .tokens()
            .within(pl.start() as usize, pl.end() as usize)
            .any(|t| t.semicolon() && !(t.begin >= eb && t.end <= ee))
    }

    /// `trailing_comma?`.
    fn trailing_comma(&self, args: &[Node<'pr>], close: usize) -> bool {
        let Some(last) = args.last() else {
            return false;
        };
        let from = last.location().end() as usize;
        self.file.tokens().within(from, close).any(|t| t.comma())
    }

    fn visit_subject(&mut self, s: Subject<'_, 'pr>) {
        self.check(s);
    }
}

/// `strip`.
fn trim(s: &[u8]) -> &[u8] {
    let ws = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c | 0);
    let b = s.iter().position(|c| !ws(c)).unwrap_or(s.len());
    let e = s.iter().rposition(|c| !ws(c)).map_or(b, |i| i + 1);
    &s[b..e.max(b)]
}

fn mergeable_parentheses(node: &Node<'_>) -> bool {
    if node.as_and_node().is_some() || node.as_or_node().is_some() {
        return logical(node);
    }
    if let Some(i) = node.as_if_node() {
        // modifier_form?: `if`/`unless` without `end` (a ternary is not).
        return !(i.if_keyword_loc().is_some() && i.end_keyword_loc().is_none());
    }
    if let Some(u) = node.as_unless_node() {
        return u.end_keyword_loc().is_some();
    }
    if let Some(w) = node.as_while_node() {
        return w.is_begin_modifier() || w.end_keyword_loc().is_some();
    }
    if let Some(w) = node.as_until_node() {
        return w.is_begin_modifier() || w.end_keyword_loc().is_some();
    }
    if let Some(c) = node.as_call_node() {
        // `send` (no literal block, not `&.`): `!keyword?` (`not x`).
        if !c.is_safe_navigation() && !c.block().is_some_and(|b| b.as_block_node().is_some()) {
            return !(c.name().as_slice() == b"!"
                && c.message_loc().is_some_and(|m| m.as_slice() == b"not"));
        }
        return true;
    }
    !(node.as_rescue_modifier_node().is_some()
        || node.as_multi_write_node().is_some()
        || node.as_match_required_node().is_some()
        || node.as_match_predicate_node().is_some())
}

/// The operator's start of an assignment node other than `masgn`.
fn asgn_operator(node: &Node<'_>) -> Option<usize> {
    macro_rules! op {
        ($($as:ident => $loc:ident),* $(,)?) => {
            $(if let Some(x) = node.$as() { return Some(x.$loc().start() as usize); })*
        };
    }
    op!(
        as_local_variable_write_node => operator_loc,
        as_instance_variable_write_node => operator_loc,
        as_class_variable_write_node => operator_loc,
        as_global_variable_write_node => operator_loc,
        as_constant_write_node => operator_loc,
        as_constant_path_write_node => operator_loc,
        as_local_variable_operator_write_node => binary_operator_loc,
        as_instance_variable_operator_write_node => binary_operator_loc,
        as_class_variable_operator_write_node => binary_operator_loc,
        as_global_variable_operator_write_node => binary_operator_loc,
        as_constant_operator_write_node => binary_operator_loc,
        as_constant_path_operator_write_node => binary_operator_loc,
        as_call_operator_write_node => binary_operator_loc,
        as_index_operator_write_node => binary_operator_loc,
        as_local_variable_or_write_node => operator_loc,
        as_instance_variable_or_write_node => operator_loc,
        as_class_variable_or_write_node => operator_loc,
        as_global_variable_or_write_node => operator_loc,
        as_constant_or_write_node => operator_loc,
        as_constant_path_or_write_node => operator_loc,
        as_call_or_write_node => operator_loc,
        as_index_or_write_node => operator_loc,
        as_local_variable_and_write_node => operator_loc,
        as_instance_variable_and_write_node => operator_loc,
        as_class_variable_and_write_node => operator_loc,
        as_global_variable_and_write_node => operator_loc,
        as_constant_and_write_node => operator_loc,
        as_constant_path_and_write_node => operator_loc,
        as_call_and_write_node => operator_loc,
        as_index_and_write_node => operator_loc,
    );
    None
}

/// The value of an assignment node ([`asgn_operator`]).
fn asgn_value<'pr>(node: &Node<'pr>) -> Node<'pr> {
    macro_rules! val {
        ($($as:ident),* $(,)?) => {
            $(if let Some(x) = node.$as() { return x.value(); })*
        };
    }
    val!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
    );
    unreachable!("asgn_value of a non-assignment")
}

/// For a call/index shorthand assignment and a child that is in its
/// Parser `send` (the receiver or an index argument): `Some(true)` for the
/// receiver, `Some(false)` for an argument.
fn shorthand_call_receiver(node: &Node<'_>, child: &Node<'_>) -> Option<bool> {
    let (recv, value) = if let Some(x) = node.as_call_operator_write_node() {
        (x.receiver(), x.value())
    } else if let Some(x) = node.as_call_or_write_node() {
        (x.receiver(), x.value())
    } else if let Some(x) = node.as_call_and_write_node() {
        (x.receiver(), x.value())
    } else if let Some(x) = node.as_index_operator_write_node() {
        (x.receiver(), x.value())
    } else if let Some(x) = node.as_index_or_write_node() {
        (x.receiver(), x.value())
    } else {
        let x = node.as_index_and_write_node()?;
        (x.receiver(), x.value())
    };
    if same(&value, child) {
        return None;
    }
    Some(recv.is_some_and(|r| same(&r, child)))
}

/// The parent of `chain[k]`, skipping a block (`node.parent.any_block_type?
/// ? node.parent.parent : node.parent`).
fn parent_skipping_block(chain: &[P], k: usize) -> Option<(usize, &P)> {
    let p = chain.get(k + 1)?;
    if p.t == T::Block {
        chain.get(k + 2).map(|g| (k + 2, g))
    } else {
        Some((k + 1, p))
    }
}

fn call_in_literals(chain: &[P], k: usize) -> bool {
    let Some((_, p)) = parent_skipping_block(chain, k) else {
        return false;
    };
    matches!(
        p.t,
        T::Pair | T::Array | T::Range | T::Splat | T::Kwsplat | T::BlockPass
    ) || (p.t == T::If && p.flag)
}

fn call_in_logical_operators(chain: &[P], k: usize) -> bool {
    let Some((pi, p)) = parent_skipping_block(chain, k) else {
        return false;
    };
    if (matches!(p.t, T::And | T::Or) && p.flag)
        || command_assignment_before_keyword_operator(chain, pi)
    {
        return true;
    }
    p.t == T::Send && p.logical_arg
}

fn command_assignment_before_keyword_operator(chain: &[P], mut k: usize) -> bool {
    if chain[k].asgn_op.is_none() {
        return false;
    }
    while chain.get(k + 1).is_some_and(|p| p.asgn_op.is_some()) {
        k += 1;
    }
    chain
        .get(k + 1)
        .is_some_and(|op| matches!(op.t, T::And | T::Or) && !op.flag)
}

fn call_in_optional_arguments(chain: &[P], k: usize) -> bool {
    chain
        .get(k + 1)
        .is_some_and(|p| matches!(p.t, T::Optarg | T::Kwoptarg))
}

fn assigned_before(parent: &P, target: &P) -> bool {
    parent.asgn_op.is_some_and(|op| op < target.begin)
}

fn call_as_argument_or_chain(chain: &[P], k: usize) -> bool {
    chain
        .get(k + 1)
        .is_some_and(|p| p.is_call() && !assigned_before(p, &chain[k]))
}

fn call_in_match_pattern(chain: &[P], k: usize) -> bool {
    chain
        .get(k + 1)
        .is_some_and(|p| matches!(p.t, T::MatchPattern | T::MatchPatternP))
}

fn assignment_in_condition(chain: &[P]) -> bool {
    match (chain.get(1), chain.get(2)) {
        (Some(p), Some(g)) => p.asgn_op.is_some() && (g.conditional() || g.t == T::When),
        _ => false,
    }
}

fn command_assignment_in_expression(chain: &[P]) -> bool {
    // assigned_value
    let v = match chain.get(1) {
        Some(p) if p.t == T::Rescue => 1,
        Some(p) if p.t == T::Block && p.first => 1,
        _ => 0,
    };
    // outermost_assignment
    let mut a = v;
    while let Some(p) = chain.get(a + 1) {
        if p.asgn_op.is_none() || p.t == T::Masgn || !assigned_before(p, &chain[a]) {
            break;
        }
        a += 1;
    }
    if a == v {
        return false;
    }
    call_in_literals(chain, a)
        || call_in_logical_operators(chain, a)
        || call_in_optional_arguments(chain, a)
        || call_as_argument_or_chain(chain, a)
        || call_in_match_pattern(chain, a)
        || chain
            .get(a + 1)
            .is_some_and(|p| matches!(p.t, T::Masgn | T::Return | T::Next | T::Break | T::Defined))
}

/// `inside_string_interpolation?`: a `dstr` at or above the first `begin`
/// ancestor.
fn inside_string_interpolation(chain: &[P]) -> bool {
    let Some(i) = chain[1..].iter().position(|p| p.t == T::Begin) else {
        return false;
    };
    chain[1 + i..].iter().any(|p| p.t == T::Dstr)
}

/// `forwards_anonymous_rest_arguments?`.
fn forwards_anonymous_rest_arguments(args: &[Node<'_>]) -> bool {
    args.iter().any(|a| {
        if a.as_splat_node().is_some_and(|s| s.expression().is_none()) {
            return true;
        }
        let elements = if let Some(h) = a.as_keyword_hash_node() {
            h.elements()
        } else if let Some(h) = a.as_hash_node() {
            h.elements()
        } else {
            return false;
        };
        elements
            .iter()
            .any(|e| e.as_assoc_splat_node().is_some_and(|s| s.value().is_none()))
    })
}

/// `allowed_chained_call_with_parentheses?` (with the option on).
fn allowed_chained_call(s: &Subject<'_, '_>) -> bool {
    // `descendants.first`: the receiver, or else the first argument.
    let first = match s {
        Subject::Call(c) => c.receiver().or_else(|| call_args(c).into_iter().next()),
        Subject::Yield(_) => s.args().into_iter().next(),
    };
    let mut cur = first;
    while let Some(n) = cur {
        let Some(c) = n.as_call_node() else {
            return false;
        };
        if c.is_safe_navigation() || c.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        if c.closing_loc().is_some_and(|l| l.as_slice() == b")") {
            return true;
        }
        cur = c.receiver().or_else(|| call_args(&c).into_iter().next());
    }
    false
}

/// What `call_with_ambiguous_arguments?` and `hash_literal_in_arguments?`
/// ask about the call's Parser descendants (its receiver and arguments).
#[derive(Default)]
struct Descendants {
    /// `forwarded_args`, `any_block`, `ambiguous_literal?` or
    /// `logical_operator?`.
    ambiguous: bool,
    /// A hash literal with braces.
    braced_hash: bool,
}

impl Descendants {
    fn check(&mut self, n: &Node<'_>) {
        if self.ambiguous && self.braced_hash {
            return;
        }
        if n.as_hash_node().is_some() {
            self.braced_hash = true;
        }
        let hit = n.as_forwarding_arguments_node().is_some()
            || n.as_block_node().is_some()
            || n.as_lambda_node().is_some()
            || n.as_splat_node().is_some_and(|s| s.expression().is_some())
            || n.as_assoc_splat_node().is_some_and(|s| s.value().is_some())
            || n.as_block_argument_node().is_some()
            || n.as_if_node().is_some_and(|i| i.if_keyword_loc().is_none())
            || slash_regexp(n)
            || signed_numeric(n)
            || unary_send(n)
            || logical(n);
        if hit {
            self.ambiguous = true;
        }
    }
}

fn slash_regexp(n: &Node<'_>) -> bool {
    let open = if let Some(r) = n.as_regular_expression_node() {
        r.opening_loc()
    } else if let Some(r) = n.as_interpolated_regular_expression_node() {
        r.opening_loc()
    } else if let Some(r) = n.as_match_last_line_node() {
        r.opening_loc()
    } else if let Some(r) = n.as_interpolated_match_last_line_node() {
        r.opening_loc()
    } else {
        return false;
    };
    open.as_slice() == b"/"
}

fn signed_numeric(n: &Node<'_>) -> bool {
    let numeric = n.as_integer_node().is_some()
        || n.as_float_node().is_some()
        || n.as_rational_node().is_some()
        || n.as_imaginary_node().is_some();
    numeric && matches!(n.location().as_slice().first(), Some(b'+' | b'-'))
}

/// A unary operator `send` (its receiver is a descendant whose parent is
/// `unary_operation?`).
fn unary_send(n: &Node<'_>) -> bool {
    let Some(c) = n.as_call_node() else {
        return false;
    };
    if c.is_safe_navigation() || c.receiver().is_none() {
        return false;
    }
    if c.block().is_some_and(|b| b.as_block_node().is_some()) {
        return false;
    }
    let Some(sel) = c.message_loc() else {
        return false;
    };
    operator_method(c.name().as_slice()) && sel.start() == c.location().start()
}

impl<'pr> Visit<'pr> for Descendants {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    // Reached without the enter hooks from some parents (a `super`'s block,
    // index assignments, find patterns): checking twice is harmless.
    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.check(&node.as_node());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        self.check(&node.as_node());
        ruby_prism::visit_block_argument_node(self, node);
    }

    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        self.check(&node.as_node());
        ruby_prism::visit_splat_node(self, node);
    }
}

impl<'a, 'pr> Finder<'a, '_, 'pr> {
    /// Checks every call and `yield` in walk order, each with the stack the
    /// old walk held at it: every node ruby-prism's visitor entered (branch
    /// or leaf), plus the nodes of the kinds below that it reaches through
    /// typed fields unless the top is the same node (same range and kind),
    /// outermost first, the call or `yield` itself last. The stack is kept
    /// from one to the next: entries that do not contain the next node are
    /// popped and its remaining ancestors pushed by the same rule.
    fn run(&mut self, nodes: &'a NodeIndex<'pr>) {
        fn key<'n>(n: &Node<'n>) -> (u32, u32, std::mem::Discriminant<Node<'n>>) {
            let l = n.location();
            (l.start(), l.end(), std::mem::discriminant(n))
        }
        let mut ids: Vec<Id> = vec![];
        let mut path: Vec<Id> = vec![];
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::YieldNode]) {
            while ids.last().is_some_and(|&t| !nodes.contains(t, id)) {
                ids.pop();
                self.stack.pop();
            }
            let top = ids.last().copied();
            path.clear();
            path.push(id);
            path.extend(nodes.ancestors(id).take_while(|&a| Some(a) != top));
            for &a in path.iter().rev() {
                let node = nodes.node(a);
                let push = nodes.entered(a)
                    || (matches!(
                        nodes.kind(a),
                        Kind::CallNode
                            | Kind::StatementsNode
                            | Kind::ArgumentsNode
                            | Kind::ElseNode
                            | Kind::EnsureNode
                            | Kind::RescueNode
                            | Kind::BlockNode
                            | Kind::BlockArgumentNode
                            | Kind::ParametersNode
                            | Kind::ConstantPathNode
                            | Kind::SplatNode
                            | Kind::LocalVariableTargetNode
                    ) && !self.stack.last().is_some_and(|t| key(t) == key(node)));
                if push {
                    ids.push(a);
                    self.stack.push(node);
                }
            }
            let node = nodes.node(id);
            if let Some(call) = node.as_call_node() {
                // A `MatchWriteNode` visits its call directly.
                let n = self.stack.len();
                let match_write = n >= 2 && self.stack[n - 2].as_match_write_node().is_some();
                if !match_write {
                    self.visit_subject(Subject::Call(&call));
                }
            } else {
                let y = node.as_yield_node().expect("a YieldNode");
                self.visit_subject(Subject::Yield(&y));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// Calls `f` with the cop's config from `cop_yaml` (its indented keys;
    /// `ALLCOPS---\nCOP` gives the `AllCops` keys too).
    fn with_config<T>(
        cop_yaml: &str,
        f: impl FnOnce(&crate::config::CopConfig, &crate::config::Config) -> T,
    ) -> T {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-mcwap-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            match cop_yaml.split_once("---\n") {
                Some((all, cop)) => {
                    format!("AllCops:\n{all}{COP_NAME}:\n  Enabled: true\n{cop}")
                }
                None => format!(
                    "AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n  Enabled: true\n{cop_yaml}"
                ),
            },
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let out = f(&cop_config, &config);
        std::fs::remove_dir_all(&dir).ok();
        out
    }

    /// (begin, end, message, correctable) per offense, in source order.
    fn run(src: &str, cop_yaml: &str) -> Vec<(usize, usize, String, bool)> {
        with_config(cop_yaml, |cop_config, config| {
            let cop = MethodCallWithArgsParentheses
                .configure(cop_config, config)
                .unwrap();
            let path = std::path::PathBuf::from("/t.rb");
            let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
            let parse = ruby_prism::parse(&source.raw);
            let file = FileContext::new(&path, &source, &parse, config);
            let mut offenses = cop.investigate(&file);
            offenses.sort_by_key(|o| o.begin);
            offenses
                .into_iter()
                .map(|o| (o.begin, o.end, o.message, o.correctable))
                .collect()
        })
    }

    // The expected ranges are upstream 1.92.3's, from its JSON output.
    #[test]
    fn require_parentheses() {
        let src =
            "def m\n  foo 1, 2\n  a&.bar x\n  yield 1\n  x.y = 2\n  attr_reader :a\nend\nputs 1\n";
        let req = |b, e| (b, e, REQUIRE_MSG.to_string(), true);
        assert_eq!(
            run(src, ""),
            vec![req(8, 16), req(19, 27), req(30, 37), req(50, 64)]
        );
        // `IgnoreMacros: false` adds the top-level `puts 1`.
        assert_eq!(run(src, "  IgnoreMacros: false\n").len(), 5);
        assert_eq!(run(src, "  AllowedMethods: [foo, bar]\n").len(), 2);
        assert_eq!(run(src, "  AllowedPatterns: ['\\Ay']\n").len(), 3);
    }

    #[test]
    fn a_condition_equal_to_a_branch_is_in_macro_scope() {
        for src in [
            "if puts 1 then puts 1 else puts 1 end\n",
            "if puts 1 then a else puts  1 end\n",
            "unless puts 1 then puts(1) end\n",
            "puts 1 if puts 1\n",
            "if yield 1 then yield 1 end\n",
            "if (puts 1; foo 2) then puts 1; foo 2 end\n",
            "if foo { puts 1 } then foo { puts 1 } end\n",
        ] {
            assert_eq!(run(src, ""), vec![], "{src}");
        }
        for src in [
            "if puts 1 then puts 2 end\n",
            "if puts 1 then puts 1; a end\n",
            "if puts 1 then a elsif puts 1 then b end\n",
            "while puts 1 do puts 1 end\n",
        ] {
            assert!(!run(src, "").is_empty(), "{src}");
        }
    }

    #[test]
    fn omit_parentheses() {
        let src = "foo(1, 2)\nx = bar(1)\n[baz(1)]\nqux(1).y\nfoo(\n  1\n)\n\"#{foo(1)}\"\n";
        let omit = |b, e| (b, e, OMIT_MSG.to_string(), true);
        let style = "  EnforcedStyle: omit_parentheses\n";
        assert_eq!(
            run(src, style),
            vec![omit(3, 9), omit(17, 20), omit(42, 49), omit(56, 59)]
        );
        let allow = format!(
            "{style}  AllowParenthesesInMultilineCall: true\n  AllowParenthesesInStringInterpolation: true\n"
        );
        assert_eq!(run(src, &allow), vec![omit(3, 9), omit(17, 20)]);
    }

    #[test]
    fn it_reads_are_sends_without_it_blocks() {
        // `hash_literal_in_arguments?`: `(send nil :it)` is a send argument.
        let src = "[1].each { foo(it, [{ a: 1 }]) }\n";
        let omit = "  EnforcedStyle: omit_parentheses\n";
        let flagged = vec![(14, 30, OMIT_MSG.to_string(), true)];
        assert_eq!(run(src, omit), flagged);
        for all in [
            "  TargetRubyVersion: 3.3\n",
            "  TargetRubyVersion: 3.4\n  ParserEngine: parser_whitequark\n",
            "  TargetRubyVersion: 3.3\n  ParserEngine: parser_prism\n",
        ] {
            assert!(run(src, &format!("{all}---\n{omit}")).is_empty(), "{all}");
        }
        let prism = format!("  TargetRubyVersion: 3.4\n  ParserEngine: parser_prism\n---\n{omit}");
        assert_eq!(run(src, &prism), flagged);
    }

    #[test]
    fn unsupported_config_goes_to_the_bridge() {
        for yaml in [
            "  IncludedMacros: foo\n",
            "  IncludedMacros: [1]\n",
            "  IncludedMacroPatterns: ['(']\n",
            "  IncludedMacroPatterns: '^foo'\n",
            "  AllowedPatterns: ['(']\n",
        ] {
            let err = with_config(yaml, |cop_config, config| {
                MethodCallWithArgsParentheses
                    .configure(cop_config, config)
                    .is_err()
            });
            assert!(err, "{yaml}");
        }
    }
}
