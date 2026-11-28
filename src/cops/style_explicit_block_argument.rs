//! `Style/ExplicitBlockArgument`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(block $_ (args $...) (yield $...))`
//! from `on_yield`, finds the nearest `def`/`defs` ancestor, and corrects by
//! removing the block and appending `&block` to the call and (once per
//! `def`, the `@def_nodes` set) to the method's parameters.
//!
//! Parser-vs-Prism mapping:
//!
//! * `(block $send ...)`: a `CallNode`, `SuperNode` (`super`) or
//!   `ForwardingSuperNode` (`zsuper`) carrying a `BlockNode`, or a
//!   `LambdaNode` (Parser builds `->` as `(block (send nil :lambda) ...)`,
//!   whose `send` is just the `->` token). Numbered-parameter and `it`
//!   blocks are `numblock`/`itblock` in Parser and never match; below the
//!   Ruby versions that have them, their body can't be a bare `yield` whose
//!   arguments match the (empty) block arguments, so skipping them is exact.
//! * The block's body must be a `StatementsNode` holding just the
//!   `YieldNode`. The offense range is the Prism node's location (it covers
//!   receiver through `end`/`}`, as Parser's `block` does); the `send` range
//!   is `util::send_range` for a call, the keyword (through `)` / the last
//!   argument) for `super`, the `->` for a lambda.
//! * `(args ...)`: the block parameters in Parser's order (requireds,
//!   optionals, rest, posts, keywords, keyword rest, block, then `;` locals as
//!   `shadowarg`s). Prism's `ImplicitRestNode` (`|a,|`) has no Parser arg.
//! * `yielding_arguments?` compares `yield_arg.children.first` with
//!   `block_arg.children.first`. A block arg's first child is its name
//!   symbol, `nil` when anonymous (`*`, `**`, `**nil`), or a node (`mlhs`).
//!   A yield argument's first child is modelled by [`first_child`]: the name
//!   of an `lvar`/`lvasgn`/`def`, the value of a `sym`, `nil` for childless
//!   nodes and receiver-less `send`/`const`/`casgn`, anything else never
//!   equal. Upstream quirks this reproduces (on purpose): `{ |x| yield :x }`
//!   and `{ |*x| yield x }` are offenses, and so is `{ |*| yield foo }`
//!   (both first children are `nil`).
//! * `block_name_taken?` walks the `def`'s descendants for `argument` and
//!   `lvasgn` nodes named `block`: every Prism parameter node, the
//!   `LocalVariable*WriteNode`s and a `LocalVariableTargetNode` outside a
//!   pattern (inside one it is a `match_var`; `MatchWriteNode` targets are
//!   not `lvasgn`). A pre-pass marks each `def` that has one.
//! * Upstream quirk reproduced: a lambda's "send" is the `->` token, so
//!   `-> (x) { yield x }` corrects to `->(&block)` (invalid Ruby).
//! * The corrector block (and so the `@def_nodes` side effect) only runs on
//!   an enabled line, as `add_offense` does. A corrector that ends up empty
//!   (`can_add_block_argument?` false) leaves the offense uncorrectable.
//!   A corrector call that would clobber (upstream raises
//!   `ClobberingError`; no shape found that does) drops the correction.

use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockLocalVariableNode, BlockNode, BlockParameterNode, BlockParametersNode, CallNode, DefNode,
    ForwardingSuperNode, InNode, KeywordRestParameterNode, LambdaNode, LocalVariableAndWriteNode,
    LocalVariableOperatorWriteNode, LocalVariableOrWriteNode, LocalVariableTargetNode,
    LocalVariableWriteNode, MatchPredicateNode, MatchRequiredNode, MatchWriteNode, Node,
    OptionalKeywordParameterNode, OptionalParameterNode, ParametersNode, PinnedExpressionNode,
    RequiredKeywordParameterNode, RequiredParameterNode, RestParameterNode, SuperNode, Visit,
    YieldNode,
};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/ExplicitBlockArgument";

const MSG: &str =
    "Consider using explicit block argument in the surrounding method's signature over `yield`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ExplicitBlockArgument),
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos (default + src), adversarial set at Ruby 2.7/3.1/3.4 incl. CRLF, ISO-8859-1/Shift_JIS fixtures (LF+CRLF, -A byte-identical); no cop options",
};

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

pub struct ExplicitBlockArgument;

impl super::NativeCop for ExplicitBlockArgument {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            ruby32: config.target_ruby_version() >= 3.2,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg {
    ruby32: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let root = file.parse.node();
        let mut names = NameCollector {
            defs: vec![],
            taken: HashSet::new(),
            in_pattern: false,
        };
        names.visit(&root);
        let mut w = Walker {
            file,
            ruby32: self.ruby32,
            taken: names.taken,
            defs: vec![],
            cands: HashMap::new(),
            def_nodes: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&root);
        w.offenses
    }
}

/// A byte range.
type R = (usize, usize);

/// `children.first` of a Parser node, as far as the comparison needs it.
#[derive(PartialEq, Eq)]
enum First {
    Sym(Vec<u8>),
    Nil,
    /// A node, string or number: never equal to the other side.
    Other,
}

/// How `add_block_argument` changes a node.
enum Add {
    /// `insert_argument`: after the last argument (`None`: it is a
    /// `blockarg`), parenthesizing a command call there first.
    Insert {
        last: Option<R>,
        paren: Option<Paren>,
    },
    /// `corrector.replace(range, "<open>&name<close>")`.
    Replace { range: R, open: &'static str },
    /// `correct_call_node`: parenthesized (`Some(begin..end)`) or not.
    CallLike {
        node: R,
        parens: Option<R>,
        zsuper: bool,
    },
    /// `corrector.insert_after(node.loc.name, "(&name)")`.
    AfterName(R),
}

/// `parenthesize_arguments` of a command call that is the last argument.
struct Paren {
    selector_end: usize,
    first_arg_begin: usize,
    last_arg: R,
}

/// A block whose body is a bare `yield`, keyed by the yield's offset.
struct Cand {
    block: R,
    send_end: usize,
    zsuper: bool,
    args_match: bool,
    add: Add,
}

struct DefInfo {
    start: usize,
    forwarding: bool,
    /// `block_argument?`: the block parameter's name (`""` when anonymous).
    blockarg: Option<String>,
    /// `zsuper_arguments_forwardable?` for Ruby < 3.2 and for any Ruby.
    forwardable_old: bool,
    forwardable: bool,
    /// `build_new_arguments_for_zsuper`.
    zsuper_args: Vec<String>,
    add: Add,
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    ruby32: bool,
    taken: HashSet<usize>,
    defs: Vec<DefInfo>,
    cands: HashMap<usize, Cand>,
    def_nodes: HashSet<usize>,
    offenses: Vec<Offense>,
}

fn range(loc: &ruby_prism::Location<'_>) -> R {
    (loc.start() as usize, loc.end() as usize)
}

fn node_range(node: &Node<'_>) -> R {
    range(&node.location())
}

/// The yield inside a body that is just one `yield`.
fn sole_yield<'pr>(body: Option<Node<'pr>>) -> Option<YieldNode<'pr>> {
    let stmts = body?.as_statements_node()?;
    let list = stmts.body();
    if list.iter().count() != 1 {
        return None;
    }
    list.iter().next()?.as_yield_node()
}

/// `children.first` of a block parameter.
fn param_first(node: &Node<'_>) -> Option<First> {
    let name = |n: Option<ruby_prism::ConstantId<'_>>| match n {
        Some(n) => First::Sym(n.as_slice().to_vec()),
        None => First::Nil,
    };
    Some(if let Some(p) = node.as_required_parameter_node() {
        First::Sym(p.name().as_slice().to_vec())
    } else if let Some(p) = node.as_optional_parameter_node() {
        First::Sym(p.name().as_slice().to_vec())
    } else if let Some(p) = node.as_rest_parameter_node() {
        name(p.name())
    } else if let Some(p) = node.as_required_keyword_parameter_node() {
        First::Sym(p.name().as_slice().to_vec())
    } else if let Some(p) = node.as_optional_keyword_parameter_node() {
        First::Sym(p.name().as_slice().to_vec())
    } else if let Some(p) = node.as_keyword_rest_parameter_node() {
        name(p.name())
    } else if let Some(p) = node.as_block_parameter_node() {
        name(p.name())
    } else if let Some(p) = node.as_block_local_variable_node() {
        First::Sym(p.name().as_slice().to_vec())
    } else if node.as_implicit_rest_node().is_some() {
        return None;
    } else if node.as_no_keywords_parameter_node().is_some()
        || node.as_forwarding_parameter_node().is_some()
    {
        First::Nil
    } else {
        First::Other
    })
}

/// The block's Parser `args` children, as their first children.
fn block_args(params: Option<BlockParametersNode<'_>>) -> Vec<First> {
    let mut out = vec![];
    let Some(bp) = params else {
        return out;
    };
    if let Some(p) = bp.parameters() {
        let mut push = |n: Node<'_>| {
            if let Some(f) = param_first(&n) {
                out.push(f);
            }
        };
        p.requireds().iter().for_each(&mut push);
        p.optionals().iter().for_each(&mut push);
        if let Some(r) = p.rest() {
            push(r);
        }
        p.posts().iter().for_each(&mut push);
        p.keywords().iter().for_each(&mut push);
        if let Some(r) = p.keyword_rest() {
            push(r);
        }
        if let Some(b) = p.block() {
            push(b);
        }
    }
    for l in bp.locals().iter() {
        if let Some(f) = param_first(&l) {
            out.push(f);
        }
    }
    out
}

/// `children.first` of a yield argument (see the module docs).
fn first_child(node: &Node<'_>) -> First {
    let sym = |s: &[u8]| First::Sym(s.to_vec());
    if let Some(n) = node.as_local_variable_read_node() {
        return sym(n.name().as_slice());
    }
    if let Some(n) = node.as_local_variable_write_node() {
        return sym(n.name().as_slice());
    }
    if let Some(n) = node.as_symbol_node() {
        return sym(n.unescaped());
    }
    if let Some(n) = node.as_def_node() {
        return if n.receiver().is_some() {
            First::Other
        } else {
            sym(n.name().as_slice())
        };
    }
    if let Some(n) = node.as_call_node() {
        let literal = n.block().is_some_and(|b| b.as_block_node().is_some());
        return if n.receiver().is_none() && !literal {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_super_node() {
        let literal = n.block().is_some_and(|b| b.as_block_node().is_some());
        return if n.arguments().is_none() && !literal {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_forwarding_super_node() {
        return if n.block().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_yield_node() {
        return if n.arguments().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_array_node() {
        return if n.elements().iter().next().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_hash_node() {
        return if n.elements().iter().next().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_parentheses_node() {
        return if n.body().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_begin_node() {
        return if n.statements().is_none()
            && n.rescue_clause().is_none()
            && n.else_clause().is_none()
            && n.ensure_clause().is_none()
        {
            First::Nil
        } else {
            First::Other
        };
    }
    if let Some(n) = node.as_range_node() {
        return if n.left().is_none() {
            First::Nil
        } else {
            First::Other
        };
    }
    if node.as_nil_node().is_some()
        || node.as_true_node().is_some()
        || node.as_false_node().is_some()
        || node.as_self_node().is_some()
        || node.as_constant_read_node().is_some()
        || node.as_constant_write_node().is_some()
        || node.as_redo_node().is_some()
        || node.as_retry_node().is_some()
    {
        return First::Nil;
    }
    First::Other
}

/// `yielding_arguments?`.
fn yielding_arguments(block: Vec<First>, yield_node: &YieldNode<'_>) -> bool {
    let yields: Vec<First> = yield_node
        .arguments()
        .map(|a| a.arguments().iter().map(|n| first_child(&n)).collect())
        .unwrap_or_default();
    yields.len() == block.len() && yields.iter().zip(block.iter()).all(|(y, b)| y == b)
}

/// `command_call?(node)`, with what `parenthesize_arguments` needs.
fn command_call(node: &Node<'_>) -> Option<Paren> {
    let call = node.as_call_node()?;
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None; // a `block` node, not a `send`
    }
    let block_arg = call.block().map(|b| node_range(&b));
    let first = call
        .arguments()
        .and_then(|a| a.arguments().iter().next().map(|n| node_range(&n)))
        .or(block_arg)?;
    let last = block_arg.or_else(|| {
        call.arguments()
            .and_then(|a| a.arguments().iter().last().map(|n| node_range(&n)))
    })?;
    let parenthesized = call.closing_loc().is_some_and(|c| c.as_slice() == b")");
    if parenthesized
        || OPERATOR_METHODS.contains(&call.name().as_slice())
        || call.is_attribute_write()
    {
        return None;
    }
    let selector = call.message_loc()?;
    Some(Paren {
        selector_end: selector.end() as usize,
        first_arg_begin: first.0,
        last_arg: last,
    })
}

/// `insert_argument` on a call's arguments (`last` is the last one).
fn insert_for(last: &Node<'_>) -> Add {
    Add::Insert {
        last: Some(node_range(last)),
        paren: command_call(last),
    }
}

/// The last of a parameter list, by position (Parser's `last_argument`).
fn last_param<'pr>(p: &ParametersNode<'pr>) -> Option<Node<'pr>> {
    let mut all: Vec<Node<'pr>> = vec![];
    all.extend(p.requireds().iter());
    all.extend(p.optionals().iter());
    all.extend(p.rest());
    all.extend(p.posts().iter());
    all.extend(p.keywords().iter());
    all.extend(p.keyword_rest());
    all.extend(p.block());
    all.into_iter().max_by_key(|n| n.location().end() as usize)
}

fn def_info(file: &super::FileContext<'_>, node: &DefNode<'_>) -> DefInfo {
    // Correction text copied from the source goes through Parser's buffer
    // view (transcoded to UTF-8, CRLF normalised), as `arg.source` and
    // `arg.name.to_s` give it upstream.
    let text = |r: R| {
        let mut out = vec![];
        file.source.buffer_bytes(r.0, r.1, &mut out);
        String::from_utf8_lossy(&out).into_owned()
    };
    // A keyword's `name_loc` includes its `:`.
    let label = |r: R| text((r.0, r.1 - 1));
    let params = node.parameters();
    let mut forwarding = false;
    let mut blockarg = None;
    let mut has_mlhs = false;
    let mut anonymous = false;
    let mut zsuper_args = vec![];
    let mut last = None;
    if let Some(p) = &params {
        forwarding = p
            .keyword_rest()
            .is_some_and(|k| k.as_forwarding_parameter_node().is_some());
        if let Some(b) = p.block() {
            blockarg = Some(
                b.as_block_parameter_node()
                    .and_then(|b| b.name_loc())
                    .map(|l| text(range(&l)))
                    .unwrap_or_default(),
            );
        }
        let required = |n: &Node<'_>, has_mlhs: &mut bool, out: &mut Vec<String>| {
            if n.as_required_parameter_node().is_some() {
                out.push(text(node_range(n)));
            } else if n.as_multi_target_node().is_some() {
                *has_mlhs = true;
            }
        };
        for n in p.requireds().iter() {
            required(&n, &mut has_mlhs, &mut zsuper_args);
        }
        for n in p.optionals().iter() {
            if let Some(o) = n.as_optional_parameter_node() {
                zsuper_args.push(text(range(&o.name_loc())));
            }
        }
        if let Some(r) = p.rest()
            && let Some(rp) = r.as_rest_parameter_node()
        {
            anonymous |= rp.name().is_none();
            zsuper_args.push(text(node_range(&r)));
        }
        for n in p.posts().iter() {
            required(&n, &mut has_mlhs, &mut zsuper_args);
        }
        for n in p.keywords().iter() {
            let name = if let Some(k) = n.as_required_keyword_parameter_node() {
                label(range(&k.name_loc()))
            } else if let Some(k) = n.as_optional_keyword_parameter_node() {
                label(range(&k.name_loc()))
            } else {
                continue;
            };
            zsuper_args.push(format!("{name}: {name}"));
        }
        if let Some(k) = p.keyword_rest()
            && let Some(kr) = k.as_keyword_rest_parameter_node()
        {
            anonymous |= kr.name().is_none();
            zsuper_args.push(text(node_range(&k)));
        }
        last = last_param(p);
    }
    let add = if let Some(last) = last {
        Add::Insert {
            last: if last.as_block_parameter_node().is_some() {
                None
            } else {
                Some(node_range(&last))
            },
            paren: None,
        }
    } else if let (Some(l), Some(r)) = (node.lparen_loc(), node.rparen_loc()) {
        Add::Replace {
            range: (l.start() as usize, r.end() as usize),
            open: "(",
        }
    } else {
        Add::AfterName(range(&node.name_loc()))
    };
    DefInfo {
        start: node.location().start() as usize,
        forwarding,
        blockarg,
        forwardable_old: !has_mlhs && !anonymous,
        forwardable: !has_mlhs,
        zsuper_args,
        add,
    }
}

impl Walker<'_, '_> {
    fn candidate(
        &mut self,
        block: R,
        send: R,
        yield_node: Option<YieldNode<'_>>,
        params: Option<BlockParametersNode<'_>>,
        zsuper: bool,
        add: impl FnOnce() -> Add,
    ) {
        let Some(y) = yield_node else {
            return;
        };
        let args_match = yielding_arguments(block_args(params), &y);
        self.cands.insert(
            y.location().start() as usize,
            Cand {
                block,
                send_end: send.1,
                zsuper,
                args_match,
                add: add(),
            },
        );
    }

    fn literal_block<'pr>(block: Option<Node<'pr>>) -> Option<BlockNode<'pr>> {
        block.and_then(|b| b.as_block_node())
    }

    fn block_params<'pr>(b: &BlockNode<'pr>) -> Option<Option<BlockParametersNode<'pr>>> {
        match b.parameters() {
            None => Some(None),
            Some(p) => p.as_block_parameters_node().map(Some),
        }
    }

    fn on_call(&mut self, node: &CallNode<'_>) {
        let Some(b) = Self::literal_block(node.block()) else {
            return;
        };
        let Some(params) = Self::block_params(&b) else {
            return;
        };
        let send = super::util::send_range(node);
        let add = || {
            if let Some(last) = node.arguments().and_then(|a| a.arguments().iter().last()) {
                insert_for(&last)
            } else if node.name().as_slice() == b"[]" && node.call_operator_loc().is_none() {
                Add::Replace {
                    range: node.message_loc().map_or(send, |m| range(&m)),
                    open: "[",
                }
            } else {
                let parens = match (node.opening_loc(), node.closing_loc()) {
                    (Some(o), Some(c)) if c.as_slice() == b")" => {
                        Some((o.start() as usize, c.end() as usize))
                    }
                    _ => None,
                };
                Add::CallLike {
                    node: send,
                    parens,
                    zsuper: false,
                }
            }
        };
        self.candidate(
            range(&node.location()),
            send,
            sole_yield(b.body()),
            params,
            false,
            add,
        );
    }

    fn on_super(&mut self, node: &SuperNode<'_>) {
        let Some(b) = Self::literal_block(node.block()) else {
            return;
        };
        let Some(params) = Self::block_params(&b) else {
            return;
        };
        let kw = range(&node.keyword_loc());
        let mut end = kw.1;
        if let Some(a) = node.arguments() {
            end = end.max(a.location().end() as usize);
        }
        if let Some(r) = node.rparen_loc() {
            end = end.max(r.end() as usize);
        }
        let send = (kw.0, end);
        let add = || {
            if let Some(last) = node.arguments().and_then(|a| a.arguments().iter().last()) {
                insert_for(&last)
            } else {
                let parens = match (node.lparen_loc(), node.rparen_loc()) {
                    (Some(o), Some(c)) => Some((o.start() as usize, c.end() as usize)),
                    _ => None,
                };
                Add::CallLike {
                    node: send,
                    parens,
                    zsuper: false,
                }
            }
        };
        self.candidate(
            range(&node.location()),
            send,
            sole_yield(b.body()),
            params,
            false,
            add,
        );
    }

    fn on_zsuper(&mut self, node: &ForwardingSuperNode<'_>) {
        let Some(b) = node.block() else {
            return;
        };
        let Some(params) = Self::block_params(&b) else {
            return;
        };
        let send = range(&node.keyword_loc());
        self.candidate(
            range(&node.location()),
            send,
            sole_yield(b.body()),
            params,
            true,
            || Add::CallLike {
                node: send,
                parens: None,
                zsuper: true,
            },
        );
    }

    fn on_lambda(&mut self, node: &LambdaNode<'_>) {
        let params = match node.parameters() {
            None => None,
            Some(p) => match p.as_block_parameters_node() {
                Some(p) => Some(p),
                None => return,
            },
        };
        // Parser's `(send nil :lambda)` for `->`: no arguments, no parens.
        let send = range(&node.operator_loc());
        self.candidate(
            range(&node.location()),
            send,
            sole_yield(node.body()),
            params,
            false,
            || Add::CallLike {
                node: send,
                parens: None,
                zsuper: false,
            },
        );
    }

    fn on_yield(&mut self, node: &YieldNode<'_>) {
        let Some(cand) = self.cands.remove(&(node.location().start() as usize)) else {
            return;
        };
        if !cand.args_match {
            return;
        }
        let Some(def) = self.defs.last() else {
            return;
        };
        if def.forwarding {
            return;
        }
        let block_name = def.blockarg.clone().unwrap_or_else(|| "block".to_string());
        let (begin, end) = cand.block;
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        );
        let line0 = super::util::line0(self.file.source, begin);
        if self.file.enabled_line(COP_NAME, line0) {
            let taken = def.blockarg.is_none() && self.taken.contains(&def.start);
            let forwardable = if self.ruby32 {
                def.forwardable
            } else {
                def.forwardable_old
            };
            if !taken && (!cand.zsuper || forwardable) {
                let mut c = Corrector::new(self.file.source.raw.len());
                let first_for_def = self.def_nodes.insert(def.start);
                let ok = self.correct(&mut c, &cand, def, &block_name, first_for_def);
                if ok && !c.is_empty() {
                    offense.correctable = true;
                    offense.corrector = Some(c);
                }
            }
        }
        self.offenses.push(offense);
    }

    fn correct(
        &self,
        c: &mut Corrector,
        cand: &Cand,
        def: &DefInfo,
        name: &str,
        first_for_def: bool,
    ) -> bool {
        if c.remove(cand.send_end, cand.block.1).is_err() {
            return false;
        }
        if !self.add_block_argument(c, &cand.add, name, &def.zsuper_args) {
            return false;
        }
        if first_for_def && !self.add_block_argument(c, &def.add, name, &def.zsuper_args) {
            return false;
        }
        true
    }

    fn add_block_argument(
        &self,
        c: &mut Corrector,
        add: &Add,
        name: &str,
        zargs: &[String],
    ) -> bool {
        let src = &self.file.source.raw;
        match add {
            Add::Insert { last, paren } => {
                let Some(last) = last else {
                    return true; // `unless last_arg.blockarg_type?`
                };
                if let Some(p) = paren
                    && (c.replace(p.selector_end, p.first_arg_begin, "(").is_err()
                        || c.insert_after(p.last_arg.0, p.last_arg.1, ")").is_err())
                {
                    return false;
                }
                // `range_with_surrounding_comma(range, :right)`.
                let mut stop = last.1;
                while src.get(stop) == Some(&b',') {
                    stop += 1;
                }
                let replacement = if src[last.0..stop].ends_with(b",") {
                    format!(" &{name}")
                } else {
                    format!(", &{name}")
                };
                c.insert_after(last.0, stop, replacement).is_ok()
            }
            Add::Replace { range, open } => {
                let close = if *open == "[" { "]" } else { ")" };
                c.replace(range.0, range.1, format!("{open}&{name}{close}"))
                    .is_ok()
            }
            Add::CallLike {
                node,
                parens,
                zsuper,
            } => {
                let new_arguments = if *zsuper {
                    let mut args = zargs.to_vec();
                    args.push(format!("&{name}"));
                    args.join(", ")
                } else {
                    format!("&{name}")
                };
                match parens {
                    Some(p) => c.replace(p.0, p.1, format!("({new_arguments})")).is_ok(),
                    None => c
                        .insert_after(node.0, node.1, format!("({new_arguments})"))
                        .is_ok(),
                }
            }
            Add::AfterName(r) => c.insert_after(r.0, r.1, format!("(&{name})")).is_ok(),
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        let info = def_info(self.file, node);
        self.defs.push(info);
        ruby_prism::visit_def_node(self, node);
        self.defs.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.on_super(node);
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        self.on_zsuper(node);
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.on_lambda(node);
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &YieldNode<'pr>) {
        self.on_yield(node);
        ruby_prism::visit_yield_node(self, node);
    }
}

/// Marks each `def` with an `argument` or `lvasgn` descendant named `block`.
struct NameCollector {
    defs: Vec<usize>,
    taken: HashSet<usize>,
    in_pattern: bool,
}

impl NameCollector {
    fn name(&mut self, name: &[u8]) {
        if name == b"block" {
            self.taken.extend(self.defs.iter().copied());
        }
    }

    fn opt(&mut self, name: Option<ruby_prism::ConstantId<'_>>) {
        if let Some(n) = name {
            self.name(n.as_slice());
        }
    }

    fn with_pattern(&mut self, on: bool, f: impl FnOnce(&mut Self)) {
        let saved = std::mem::replace(&mut self.in_pattern, on);
        f(self);
        self.in_pattern = saved;
    }
}

impl<'pr> Visit<'pr> for NameCollector {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.defs.push(node.location().start() as usize);
        self.with_pattern(false, |c| ruby_prism::visit_def_node(c, node));
        self.defs.pop();
    }

    fn visit_required_parameter_node(&mut self, node: &RequiredParameterNode<'pr>) {
        self.name(node.name().as_slice());
    }

    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.name(node.name().as_slice());
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_rest_parameter_node(&mut self, node: &RestParameterNode<'pr>) {
        self.opt(node.name());
    }

    fn visit_required_keyword_parameter_node(&mut self, node: &RequiredKeywordParameterNode<'pr>) {
        self.name(node.name().as_slice());
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.name(node.name().as_slice());
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }

    fn visit_keyword_rest_parameter_node(&mut self, node: &KeywordRestParameterNode<'pr>) {
        self.opt(node.name());
    }

    fn visit_block_parameter_node(&mut self, node: &BlockParameterNode<'pr>) {
        self.opt(node.name());
    }

    fn visit_block_local_variable_node(&mut self, node: &BlockLocalVariableNode<'pr>) {
        self.name(node.name().as_slice());
    }

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.name(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        self.name(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        self.name(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.name(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        if !self.in_pattern {
            self.name(node.name().as_slice());
        }
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn` has no `lvasgn` children.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.with_pattern(true, |c| {
            let pattern = node.pattern();
            if let Some(guard) = pattern.as_if_node() {
                if let Some(s) = guard.statements() {
                    c.visit_statements_node(&s);
                }
                c.with_pattern(false, |c| c.visit(&guard.predicate()));
            } else if let Some(guard) = pattern.as_unless_node() {
                if let Some(s) = guard.statements() {
                    c.visit_statements_node(&s);
                }
                c.with_pattern(false, |c| c.visit(&guard.predicate()));
            } else {
                c.visit(&pattern);
            }
        });
        if let Some(s) = node.statements() {
            self.with_pattern(false, |c| c.visit_statements_node(&s));
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.value()));
        self.with_pattern(true, |c| c.visit(&node.pattern()));
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.value()));
        self.with_pattern(true, |c| c.visit(&node.pattern()));
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        self.with_pattern(false, |c| c.visit(&node.expression()));
    }
}
