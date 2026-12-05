//! `Style/ArgumentsForwarding`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `def`/`defs` with a body. It
//! takes the def's `restarg`, `kwrestarg` and `blockarg` when their source is
//! one of the configured redundant names (or the bare `*`/`**`/`&`), every
//! `send`/`csend`/`super`/`yield` descendant of the def (parameters
//! included, nested defs included, Parser pre-order), and the names of the
//! body's `lvar`s (except those directly under `splat`/`kwsplat`/
//! `block_pass`) and `lvasgn`s. Each send is classified (`SendNodeClassifier`)
//! and offenses are added for `...` forwarding, or (Ruby >= 3.2) for
//! anonymous `*`/`**`/`&`. Everything below follows upstream's code path,
//! including its order of `add_offense` calls (offense ranges are dropped
//! when already reported, and the `@parenthesized_nodes` set only fills when
//! a corrector block runs, i.e. on enabled lines).
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser call is a Prism `CallNode` (not the call of a `MatchWriteNode`,
//!   which is `match_with_lvasgn`), plus the implicit `[]` send of
//!   `Index{Operator,Or,And}WriteNode` and `IndexTargetNode`; `super` is
//!   `SuperNode` (`ForwardingSuperNode` is `zsuper`, not collected), `yield`
//!   is `YieldNode`. Parser arguments are Prism's arguments plus a
//!   `BlockArgumentNode` (`block_pass`); a keyword hash or `{}` is `hash`,
//!   `SplatNode`/`AssocSplatNode`/`BlockArgumentNode` without an expression
//!   are `forwarded_restarg`/`forwarded_kwrestarg`/`(block_pass nil)`.
//! * Parser `args` children are the Prism parameters in source order
//!   (`ForwardingParameterNode` is `forward_arg`, `**nil` is `kwnilarg`).
//! * A call with a literal block (and `super`/`zsuper` with one) sits inside
//!   a Parser `block`: the call itself, its receiver and arguments have a
//!   block ancestor, as does everything under a `LambdaNode`. Ancestors go
//!   up to the file root, so a def inside a block counts too.
//! * `block_literal?`: the call/super has a literal `BlockNode`.
//! * The Parser body of a def is its lone statement when it has one; that
//!   node is not its own descendant, so a body that is just `args` or
//!   `args = ...` does not reference `args` (upstream quirk, reproduced).
//! * `lvasgn` is `LocalVariableWriteNode`, the `LocalVariable*WriteNode`
//!   operator forms, and a `LocalVariableTargetNode` outside patterns and
//!   `MatchWriteNode` targets (multiple assignment, `rescue => e`, `for`).
//! * Parser visits `unless`'s else branch before its body (`(if c else
//!   body)`), so sends are collected in that order.
//! * Send ranges exclude a literal block (`util::send_range`); an index
//!   send ends at its `]`.

use super::util::{literal_block, operator_method, parser_args, send_range};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    AssocSplatNode, BlockArgumentNode, CallNode, DefNode, ForwardingSuperNode, InNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, LambdaNode,
    LocalVariableAndWriteNode, LocalVariableOperatorWriteNode, LocalVariableOrWriteNode,
    LocalVariableReadNode, LocalVariableTargetNode, LocalVariableWriteNode, MatchPredicateNode,
    MatchRequiredNode, MatchWriteNode, Node, SplatNode, SuperNode, UnlessNode, Visit, YieldNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/ArgumentsForwarding";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArgumentsForwarding),
    notes: "native; 0 diffs: spec corpus (385), 5 repos own+default config (4879), default repos + edge files \
            at TargetRubyVersion 2.7/3.0/3.1/3.2/3.3/3.4, UseAnonymousForwarding false, AllowOnlyRestArgument \
            false (2.7, 3.1), custom and empty Redundant*ArgumentNames, Naming/BlockForwarding explicit; \
            difftest -a/-A (rails, mastodon, discourse) and specs -A; edge-file -a/-A per variant",
};

const FORWARDING_MSG: &str = "Use shorthand syntax `...` for arguments forwarding.";
const ARGS_MSG: &str = "Use anonymous positional arguments forwarding (`*`).";
const KWARGS_MSG: &str = "Use anonymous keyword arguments forwarding (`**`).";
const BLOCK_MSG: &str = "Use anonymous block arguments forwarding (`&`).";

pub struct ArgumentsForwarding;

pub struct Cfg {
    ruby: f64,
    use_anonymous: bool,
    allow_only_rest: bool,
    rest_names: Vec<Vec<u8>>,
    kwrest_names: Vec<Vec<u8>>,
    block_names: Vec<Vec<u8>>,
    /// `config.for_enabled_cop('Naming/BlockForwarding')['EnforcedStyle'] == 'explicit'`.
    explicit_block_name: bool,
}

/// `cop_config.fetch(name, []).map { "#{keyword}#{n}" } << keyword`.
fn names(cop_config: &CopConfig, key: &str, keyword: &str) -> Result<Vec<Vec<u8>>, String> {
    let mut out = vec![];
    match cop_config.get(key) {
        None => {}
        Some(Value::Array(a)) => {
            for v in a.iter() {
                let s = match v {
                    Value::Str(s) | Value::Sym(s) => s.clone(),
                    Value::Int(i) => i.to_string(),
                    _ => return Err(format!("unsupported {key} element")),
                };
                out.push(format!("{keyword}{s}").into_bytes());
            }
        }
        Some(_) => return Err(format!("unsupported {key}")),
    }
    out.push(keyword.as_bytes().to_vec());
    Ok(out)
}

impl super::NativeCop for ArgumentsForwarding {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let flag = |key: &str, default: bool| cop_config.get(key).map_or(default, Value::truthy);
        let explicit_block_name = config.cop_enabled_in_config("Naming/BlockForwarding")
            && config
                .for_cop_owned("Naming/BlockForwarding")
                .get("EnforcedStyle")
                .is_some_and(|v| *v == Value::str("explicit"));
        Ok(Box::new(Cfg {
            ruby: config.target_ruby_version(),
            use_anonymous: flag("UseAnonymousForwarding", false),
            allow_only_rest: flag("AllowOnlyRestArgument", true),
            rest_names: names(cop_config, "RedundantRestArgumentNames", "*")?,
            kwrest_names: names(cop_config, "RedundantKeywordRestArgumentNames", "**")?,
            block_names: names(cop_config, "RedundantBlockArgumentNames", "&")?,
            explicit_block_name,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut st = State {
            cfg: self,
            file,
            offenses: vec![],
            locations: HashSet::new(),
            parenthesized: HashSet::new(),
        };
        let mut w = Walker {
            st: &mut st,
            depth: 0,
        };
        w.visit(&file.parse.node());
        st.offenses
    }
}

type Range = (usize, usize);

fn range(n: &Node<'_>) -> Range {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// A forwardable def parameter (`restarg`/`kwrestarg`/`blockarg`).
#[derive(Clone)]
struct Param {
    range: Range,
    name: Option<Vec<u8>>,
}

/// The def as the classifier sees it.
struct DefInfo {
    is_def: bool,
    /// Parser `args` children, as ranges, in source order.
    params: Vec<Range>,
    has_optarg: bool,
    has_kwargs: bool,
    /// `def_all_anonymous_args?`'s `(args ... (restarg) (kwrestarg) (blockarg nil?))`.
    all_anonymous: bool,
    /// The parameters are parenthesized.
    parens: bool,
    start: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SendKind {
    /// `send` (or the implicit `[]` send of an index write)
    Send,
    Csend,
    Super,
    Yield,
}

/// A Parser `send`/`csend`/`super`/`yield`.
struct SendInfo<'pr> {
    kind: SendKind,
    range: Range,
    args: Vec<Node<'pr>>,
    /// Has an `any_block` ancestor.
    in_block: bool,
    block_literal: bool,
    /// `setter_method? || (operator_method? && !loc.dot)`.
    op_or_setter: bool,
    parens: bool,
    /// End of the selector/keyword (`args_begin`).
    selector_end: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Classification {
    AllAnonymous,
    All,
    RestOrKwrest,
}

struct Classified {
    send: usize,
    c: Classification,
    fr: Option<Range>,
    fk: Option<Range>,
    fb: Option<Range>,
}

/// Where parentheses may be added: the def's parameters or a send.
#[derive(Clone, Copy)]
enum ParenTarget {
    DefArgs {
        def_start: usize,
        parens: bool,
        first: usize,
        last: usize,
    },
    Send(usize),
}

struct State<'s, 'a> {
    cfg: &'s Cfg,
    file: &'s super::FileContext<'a>,
    offenses: Vec<Offense>,
    locations: HashSet<Range>,
    parenthesized: HashSet<(u8, usize, usize)>,
}

fn lvar_named(n: &Node<'_>, name: &[u8]) -> bool {
    n.as_local_variable_read_node()
        .is_some_and(|l| l.name().as_slice() == name)
}

fn hash_elements<'pr>(n: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    if let Some(h) = n.as_keyword_hash_node() {
        return Some(h.elements().iter().collect());
    }
    n.as_hash_node().map(|h| h.elements().iter().collect())
}

fn is_hash(n: &Node<'_>) -> bool {
    n.as_keyword_hash_node().is_some() || n.as_hash_node().is_some()
}

fn anon_splat(n: &Node<'_>) -> bool {
    n.as_splat_node().is_some_and(|s| s.expression().is_none())
}

fn anon_kwsplat(n: &Node<'_>) -> bool {
    n.as_assoc_splat_node().is_some_and(|s| s.value().is_none())
}

fn anon_block_pass(n: &Node<'_>) -> bool {
    n.as_block_argument_node()
        .is_some_and(|b| b.expression().is_none())
}

impl State<'_, '_> {
    fn src(&self) -> &[u8] {
        &self.file.source.raw
    }

    fn on_def(&mut self, def: &DefNode<'_>, outer_in_block: bool) {
        let Some(body) = def.body() else {
            return;
        };
        let cfg = self.cfg;
        // Parameters.
        let mut params: Vec<Range> = vec![];
        let (mut rest, mut kwrest, mut block) = (None, None, None);
        let (mut has_optarg, mut has_kwargs, mut all_anonymous) = (false, false, false);
        if let Some(p) = def.parameters() {
            params.extend(p.requireds().iter().map(|n| range(&n)));
            params.extend(p.optionals().iter().map(|n| range(&n)));
            has_optarg = !p.optionals().is_empty();
            if let Some(r) = p.rest() {
                params.push(range(&r));
                if let Some(r) = r.as_rest_parameter_node() {
                    rest = Some(Param {
                        range: range(&r.as_node()),
                        name: r.name().map(|n| n.as_slice().to_vec()),
                    });
                }
            }
            params.extend(p.posts().iter().map(|n| range(&n)));
            params.extend(p.keywords().iter().map(|n| range(&n)));
            has_kwargs = !p.keywords().is_empty();
            if let Some(k) = p.keyword_rest() {
                params.push(range(&k));
                if let Some(k) = k.as_keyword_rest_parameter_node() {
                    kwrest = Some(Param {
                        range: range(&k.as_node()),
                        name: k.name().map(|n| n.as_slice().to_vec()),
                    });
                }
            }
            if let Some(b) = p.block() {
                params.push(range(&b));
                if let Some(b) = b.as_block_parameter_node() {
                    block = Some(Param {
                        range: range(&b.as_node()),
                        name: b.name().map(|n| n.as_slice().to_vec()),
                    });
                }
            }
            all_anonymous = p.posts().is_empty()
                && p.keywords().is_empty()
                && rest.as_ref().is_some_and(|r| r.name.is_none())
                && kwrest.as_ref().is_some_and(|r| r.name.is_none())
                && block.as_ref().is_some_and(|r| r.name.is_none());
        }
        params.sort();
        let info = DefInfo {
            is_def: def.receiver().is_none(),
            params,
            has_optarg,
            has_kwargs,
            all_anonymous,
            parens: def.lparen_loc().is_some(),
            start: def.location().start() as usize,
        };
        let file = self.file;
        // Upstream matches the names in its decoded (UTF-8) buffer, so a
        // non-UTF-8 file's parameter is decoded before comparing.
        let redundant = |p: Option<Param>, list: &[Vec<u8>]| -> Option<Param> {
            p.filter(|p| {
                let text = file.source.text(p.range.0, p.range.1);
                list.iter().any(|n| n.as_slice() == text.as_bytes())
            })
        };
        let rest = redundant(rest, &cfg.rest_names);
        let kwrest = redundant(kwrest, &cfg.kwrest_names);
        let block = redundant(block, &cfg.block_names);

        // Sends and local variable references.
        let skip_root = body.as_statements_node().and_then(|s| {
            let stmts: Vec<Node<'_>> = s.body().iter().collect();
            match stmts.as_slice() {
                [only]
                    if only.as_local_variable_read_node().is_some()
                        || only.as_local_variable_write_node().is_some() =>
                {
                    Some(range(only))
                }
                _ => None,
            }
        });
        let mut col = Collector {
            depth: usize::from(outer_in_block),
            sends: vec![],
            refs: HashSet::new(),
            collect_refs: false,
            pattern: 0,
            skip_root,
        };
        if let Some(r) = def.receiver() {
            col.visit(&r);
        }
        if let Some(p) = def.parameters() {
            col.visit(&p.as_node());
        }
        col.collect_refs = true;
        col.visit(&body);
        let Collector { sends, refs, .. } = col;

        let classified: Vec<Classified> = sends
            .iter()
            .enumerate()
            .filter_map(|(i, s)| self.classify(&info, i, s, &refs, &rest, &kwrest, &block))
            .collect();
        if classified.is_empty() {
            return;
        }
        let only_all = classified
            .iter()
            .all(|c| c.c != Classification::RestOrKwrest);
        let elsewhere = sends.iter().enumerate().any(|(i, s)| {
            !classified.iter().any(|c| c.send == i)
                && s.args.iter().any(|a| match hash_elements(a) {
                    Some(els) => els.iter().any(anon_kwsplat),
                    None => anon_splat(a),
                })
        });
        if only_all && !elsewhere {
            self.add_forward_all_offenses(&info, &sends, &classified, &rest, &kwrest, &block);
        } else if cfg.ruby >= 3.2 {
            self.add_post_ruby_32_offenses(&info, &sends, &classified, &rest, &kwrest, &block);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn classify(
        &self,
        def: &DefInfo,
        idx: usize,
        send: &SendInfo<'_>,
        refs: &HashSet<Vec<u8>>,
        rest: &Option<Param>,
        kwrest: &Option<Param>,
        block: &Option<Param>,
    ) -> Option<Classified> {
        let rest_name = rest.as_ref().and_then(|p| p.name.as_deref());
        let kwrest_name = kwrest.as_ref().and_then(|p| p.name.as_deref());
        let block_name = block.as_ref().and_then(|p| p.name.as_deref());
        let referenced = |n: Option<&[u8]>| n.is_some_and(|n| refs.contains(n));
        let args = &send.args;

        // forwarded_rest_arg: `(splat (lvar name))`.
        let fr_idx = if referenced(rest_name) {
            None
        } else {
            rest_name.and_then(|name| {
                args.iter().position(|a| {
                    a.as_splat_node()
                        .and_then(|s| s.expression())
                        .is_some_and(|e| lvar_named(&e, name))
                })
            })
        };
        let fr = fr_idx.map(|i| range(&args[i]));
        // forwarded_kwrest_arg: `(hash <$(kwsplat (lvar name)) ...>)`.
        let fk: Option<(Range, usize)> = if referenced(kwrest_name) {
            None
        } else {
            kwrest_name.and_then(|name| {
                args.iter().find_map(|a| {
                    let els = hash_elements(a)?;
                    let n = els.len();
                    els.iter()
                        .find(|e| {
                            e.as_assoc_splat_node()
                                .and_then(|s| s.value())
                                .is_some_and(|v| lvar_named(&v, name))
                        })
                        .map(|e| (range(e), n))
                })
            })
        };
        // forwarded_block_arg: `(block_pass {(lvar name) nil?})`.
        let fb: Option<Range> = if referenced(block_name) {
            None
        } else {
            args.iter().find_map(|a| {
                let b = a.as_block_argument_node()?;
                match b.expression() {
                    None => Some(range(a)),
                    Some(e) if block_name.is_some_and(|n| lvar_named(&e, n)) => Some(range(a)),
                    _ => None,
                }
            })
        };
        if fr.is_none() && fk.is_none() && fb.is_none() {
            return None;
        }

        let send_all_anonymous = send.kind == SendKind::Send
            && args.len() >= 3
            && anon_splat(&args[args.len() - 3])
            && hash_elements(&args[args.len() - 2])
                .is_some_and(|els| els.len() == 1 && anon_kwsplat(&els[0]))
            && anon_block_pass(&args[args.len() - 1]);
        let c = if !send.in_block && def.is_def && def.all_anonymous && send_all_anonymous {
            Classification::AllAnonymous
        } else if self.can_forward_all(def, send, refs, rest, kwrest, block, fr_idx, fk, fb) {
            Classification::All
        } else {
            Classification::RestOrKwrest
        };
        Some(Classified {
            send: idx,
            c,
            fr,
            fk: fk.map(|f| f.0),
            fb,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn can_forward_all(
        &self,
        def: &DefInfo,
        send: &SendInfo<'_>,
        refs: &HashSet<Vec<u8>>,
        rest: &Option<Param>,
        kwrest: &Option<Param>,
        block: &Option<Param>,
        fr_idx: Option<usize>,
        fk: Option<(Range, usize)>,
        fb: Option<Range>,
    ) -> bool {
        let ruby = self.cfg.ruby;
        let name = |p: &Option<Param>| p.as_ref().and_then(|p| p.name.clone());
        let referenced = |p: &Option<Param>| name(p).is_some_and(|n| refs.contains(&n));
        if referenced(rest) || referenced(kwrest) || referenced(block) {
            return false;
        }
        if ruby <= 3.0 && def.has_optarg {
            return false;
        }
        if ruby >= 3.2 && !(fr_idx.is_some() && fk.is_some()) {
            return false;
        }
        // offensive_block_forwarding?
        if send.block_literal {
            return false;
        }
        let offensive = if block.is_some() {
            fb.is_some()
        } else {
            !self.cfg.allow_only_rest
        };
        if !offensive {
            return false;
        }
        if def.has_kwargs || fk.is_some_and(|(_, n)| n != 1) {
            return false;
        }
        // no_additional_args?
        let count = [rest, kwrest, block].iter().filter(|p| p.is_some()).count();
        let missing =
            (name(rest).is_some() && fr_idx.is_none()) || (name(kwrest).is_some() && fk.is_none());
        let no_additional = !missing && def.params.len() == count && send.args.len() == count;
        if no_additional {
            return true;
        }
        // no_post_splat_args?
        ruby >= 3.0
            && match fr_idx {
                None => true,
                Some(i) => match send.args.get(i + 1) {
                    None => true,
                    Some(a) => is_hash(a) || a.as_block_argument_node().is_some(),
                },
            }
    }

    fn allow_in_block(&self, send: &SendInfo<'_>, node: Option<Range>) -> bool {
        node.is_some() && (self.cfg.ruby >= 3.4 || !send.in_block)
    }

    fn add_forward_all_offenses(
        &mut self,
        def: &DefInfo,
        sends: &[SendInfo<'_>],
        classified: &[Classified],
        rest: &Option<Param>,
        kwrest: &Option<Param>,
        block: &Option<Param>,
    ) {
        let def_args = self.def_target(def);
        for c in classified {
            let send = &sends[c.send];
            if c.fr.is_none() && c.fk.is_none() && c.c != Classification::AllAnonymous {
                if self.allow_in_block(send, c.fb) {
                    self.block_arg_offense(true, def_args, block.as_ref().map(|b| b.range), sends);
                    self.block_arg_offense(true, ParenTarget::Send(c.send), c.fb, sends);
                }
                return;
            }
            let first = c.fr.or(c.fk).unwrap_or_else(|| {
                let a = send
                    .args
                    .iter()
                    .rev()
                    .find(|a| anon_splat(a))
                    .expect("anonymous splat");
                range(a)
            });
            let last = range(send.args.last().expect("argument"));
            self.forward_all_offense(ParenTarget::Send(c.send), (first.0, last.1), sends);
        }
        let (Some(first), Some(last)) = (rest.as_ref().or(kwrest.as_ref()), def.params.last())
        else {
            return;
        };
        let (first, last) = (first.range, *last);
        self.forward_all_offense(def_args, (first.0, last.1), sends);
    }

    fn add_post_ruby_32_offenses(
        &mut self,
        def: &DefInfo,
        sends: &[SendInfo<'_>],
        classified: &[Classified],
        rest: &Option<Param>,
        kwrest: &Option<Param>,
        block: &Option<Param>,
    ) {
        if !self.cfg.use_anonymous {
            return;
        }
        if self.cfg.ruby < 3.4 && classified.iter().any(|c| sends[c.send].in_block) {
            return;
        }
        let def_args = self.def_target(def);
        for c in classified {
            let send = &sends[c.send];
            let target = ParenTarget::Send(c.send);
            if self.allow_in_block(send, c.fr) {
                let r = rest.as_ref().expect("rest").range;
                self.anonymous_offense(true, def_args, r, ARGS_MSG, "*", sends);
                self.anonymous_offense(true, target, c.fr.unwrap(), ARGS_MSG, "*", sends);
            }
            if self.allow_in_block(send, c.fk) {
                let r = kwrest.as_ref().expect("kwrest").range;
                let add = c.fr.is_none();
                self.anonymous_offense(add, def_args, r, KWARGS_MSG, "**", sends);
                self.anonymous_offense(add, target, c.fk.unwrap(), KWARGS_MSG, "**", sends);
            }
            if self.allow_in_block(send, c.fb) {
                let add = c.fr.is_none();
                self.block_arg_offense(add, def_args, block.as_ref().map(|b| b.range), sends);
                self.block_arg_offense(add, target, c.fb, sends);
            }
        }
    }

    fn def_target(&self, def: &DefInfo) -> ParenTarget {
        let (first, last) = match (def.params.first(), def.params.last()) {
            (Some(f), Some(l)) => (f.0, l.1),
            _ => (def.start, def.start),
        };
        ParenTarget::DefArgs {
            def_start: def.start,
            parens: def.parens,
            first,
            last,
        }
    }

    /// `register_forward_block_arg_offense`.
    fn block_arg_offense(
        &mut self,
        add_parens: bool,
        target: ParenTarget,
        block_arg: Option<Range>,
        sends: &[SendInfo<'_>],
    ) {
        let Some(r) = block_arg else {
            return;
        };
        if self.cfg.ruby <= 3.0 || &self.src()[r.0..r.1] == b"&" || self.cfg.explicit_block_name {
            return;
        }
        self.anonymous_offense(add_parens, target, r, BLOCK_MSG, "&", sends);
    }

    /// `register_forward_args_offense` / `register_forward_kwargs_offense`
    /// and the offense of `register_forward_block_arg_offense`.
    fn anonymous_offense(
        &mut self,
        add_parens: bool,
        target: ParenTarget,
        r: Range,
        msg: &str,
        replacement: &str,
        sends: &[SendInfo<'_>],
    ) {
        self.add_offense(r, msg, |st, c| {
            if add_parens {
                st.add_parens_if_missing(target, c, sends);
            }
            let _ = c.replace(r.0, r.1, replacement);
        });
    }

    /// `register_forward_all_offense`.
    fn forward_all_offense(&mut self, target: ParenTarget, r: Range, sends: &[SendInfo<'_>]) {
        self.add_offense(r, FORWARDING_MSG, |st, c| {
            st.add_parens_if_missing(target, c, sends);
            let _ = c.replace(r.0, r.1, "...");
        });
    }

    fn add_offense(
        &mut self,
        r: Range,
        msg: &str,
        correct: impl FnOnce(&mut Self, &mut Corrector),
    ) {
        if !self.locations.insert(r) {
            return;
        }
        let mut offense = super::util::offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            r.0,
            r.1,
            None,
        );
        if self.file.enabled_lines(COP_NAME, r.0, r.1) {
            let mut c = Corrector::new(self.src().len());
            let before = self.parenthesized.len();
            correct(self, &mut c);
            offense.correctable = true;
            if self.parenthesized.len() == before {
                // Only `replace` was called.
                offense.edits = c
                    .as_replacements()
                    .into_iter()
                    .map(|(begin, end, replacement)| Edit {
                        begin,
                        end,
                        replacement,
                        replacement_json: None,
                    })
                    .collect();
            } else {
                offense.corrector = Some(c);
            }
        }
        self.offenses.push(offense);
    }

    fn add_parens_if_missing(
        &mut self,
        target: ParenTarget,
        c: &mut Corrector,
        sends: &[SendInfo<'_>],
    ) {
        match target {
            ParenTarget::DefArgs {
                def_start,
                parens,
                first,
                last,
            } => {
                if parens || !self.parenthesized.insert((0, def_start, 0)) {
                    return;
                }
                // `range_with_surrounding_space(side: :left)`: `[ \t]`, then newlines.
                let src = self.src();
                let mut p = first;
                while p > 0 && matches!(src[p - 1], b' ' | b'\t') {
                    p -= 1;
                }
                while p > 0
                    && (src[p - 1] == b'\n'
                        || (src[p - 1] == b'\r' && p < src.len() && src[p] == b'\n'))
                {
                    p -= 1;
                }
                let _ = c.replace(p, first, "(");
                let _ = c.insert_after(first, last, ")");
            }
            ParenTarget::Send(i) => {
                let s = &sends[i];
                if s.parens {
                    return;
                }
                if matches!(s.kind, SendKind::Send | SendKind::Csend) && s.op_or_setter {
                    return;
                }
                if !self.parenthesized.insert((1, s.range.0, s.range.1)) {
                    return;
                }
                if s.args.is_empty() {
                    let _ = c.insert_after(s.range.0, s.range.1, "()");
                    return;
                }
                let Some(p) = s.selector_end else {
                    return;
                };
                let _ = c.remove(p, p + 1);
                let _ = c.insert_before(p, p + 1, "(");
                let _ = c.insert_after(s.range.1, s.range.1, ")");
            }
        }
    }
}

/// The main walk: every def, knowing whether it has a block ancestor.
struct Walker<'w, 's, 'a> {
    st: &'w mut State<'s, 'a>,
    depth: usize,
}

impl<'pr> Visit<'pr> for Walker<'_, '_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.st.on_def(node, self.depth > 0);
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let lit = usize::from(literal_block(node).is_some());
        self.depth += lit;
        ruby_prism::visit_call_node(self, node);
        self.depth -= lit;
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let lit = usize::from(node.block().is_some_and(|b| b.as_block_node().is_some()));
        self.depth += lit;
        ruby_prism::visit_super_node(self, node);
        self.depth -= lit;
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let lit = usize::from(node.block().is_some());
        self.depth += lit;
        ruby_prism::visit_forwarding_super_node(self, node);
        self.depth -= lit;
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.depth += 1;
        ruby_prism::visit_lambda_node(self, node);
        self.depth -= 1;
    }
}

/// One def's descendants: sends (pre-order) and the body's referenced
/// local variable names.
struct Collector<'pr> {
    depth: usize,
    sends: Vec<SendInfo<'pr>>,
    refs: HashSet<Vec<u8>>,
    collect_refs: bool,
    pattern: usize,
    skip_root: Option<Range>,
}

impl<'pr> Collector<'pr> {
    fn reference(&mut self, node: &Node<'pr>, name: &[u8]) {
        if self.collect_refs && self.skip_root != Some(range(node)) {
            self.refs.insert(name.to_vec());
        }
    }

    fn index_send(
        &mut self,
        receiver: Option<Node<'pr>>,
        start: usize,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<BlockArgumentNode<'pr>>,
        closing_end: usize,
        safe: bool,
    ) {
        let start = receiver.map_or(start, |r| r.location().start() as usize);
        self.sends.push(SendInfo {
            kind: if safe {
                SendKind::Csend
            } else {
                SendKind::Send
            },
            range: (start, closing_end),
            args: parser_args(args, block.map(|b| b.as_node())),
            in_block: self.depth > 0,
            block_literal: false,
            op_or_setter: true,
            parens: false,
            selector_end: None,
        });
    }
}

impl<'pr> Visit<'pr> for Collector<'pr> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let lit = literal_block(node).is_some();
        self.depth += usize::from(lit);
        let name = node.name();
        self.sends.push(SendInfo {
            kind: if node.is_safe_navigation() {
                SendKind::Csend
            } else {
                SendKind::Send
            },
            range: send_range(node),
            args: parser_args(node.arguments(), node.block()),
            in_block: self.depth > 0,
            block_literal: lit,
            op_or_setter: node.equal_loc().is_some()
                || (operator_method(name.as_slice()) && node.call_operator_loc().is_none()),
            parens: node.closing_loc().is_some_and(|l| l.as_slice() == b")"),
            selector_end: node.message_loc().map(|l| l.end() as usize),
        });
        ruby_prism::visit_call_node(self, node);
        self.depth -= usize::from(lit);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let lit = node.block().is_some_and(|b| b.as_block_node().is_some());
        self.depth += usize::from(lit);
        let loc = node.location();
        let mut end = node.keyword_loc().end() as usize;
        if let Some(a) = node.arguments() {
            end = end.max(a.location().end() as usize);
        }
        if let Some(r) = node.rparen_loc() {
            end = end.max(r.end() as usize);
        }
        if let Some(b) = node.block()
            && b.as_block_argument_node().is_some()
        {
            end = end.max(b.location().end() as usize);
        }
        self.sends.push(SendInfo {
            kind: SendKind::Super,
            range: (loc.start() as usize, end),
            args: parser_args(node.arguments(), node.block()),
            in_block: self.depth > 0,
            block_literal: lit,
            op_or_setter: false,
            parens: node.rparen_loc().is_some(),
            selector_end: Some(node.keyword_loc().end() as usize),
        });
        ruby_prism::visit_super_node(self, node);
        self.depth -= usize::from(lit);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        let lit = usize::from(node.block().is_some());
        self.depth += lit;
        ruby_prism::visit_forwarding_super_node(self, node);
        self.depth -= lit;
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.depth += 1;
        ruby_prism::visit_lambda_node(self, node);
        self.depth -= 1;
    }

    fn visit_yield_node(&mut self, node: &YieldNode<'pr>) {
        let loc = node.location();
        self.sends.push(SendInfo {
            kind: SendKind::Yield,
            range: (loc.start() as usize, loc.end() as usize),
            args: parser_args(node.arguments(), None),
            in_block: self.depth > 0,
            block_literal: false,
            op_or_setter: false,
            parens: node.rparen_loc().is_some(),
            selector_end: Some(node.keyword_loc().end() as usize),
        });
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        let start = node.location().start() as usize;
        self.index_send(
            node.receiver(),
            start,
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
            node.is_safe_navigation(),
        );
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        let start = node.location().start() as usize;
        self.index_send(
            node.receiver(),
            start,
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
            node.is_safe_navigation(),
        );
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        let start = node.location().start() as usize;
        self.index_send(
            node.receiver(),
            start,
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
            node.is_safe_navigation(),
        );
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        let start = node.location().start() as usize;
        self.index_send(
            Some(node.receiver()),
            start,
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
            false,
        );
        ruby_prism::visit_index_target_node(self, node);
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: no send, no `lvasgn`.
        ruby_prism::visit_call_node(self, &node.call());
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit(&e.as_node());
        }
        if let Some(s) = node.statements() {
            self.visit(&s.as_node());
        }
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        self.pattern += 1;
        self.visit(&node.pattern());
        self.pattern -= 1;
        if let Some(s) = node.statements() {
            self.visit(&s.as_node());
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.pattern += 1;
        self.visit(&node.pattern());
        self.pattern -= 1;
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.pattern += 1;
        self.visit(&node.pattern());
        self.pattern -= 1;
    }

    fn visit_splat_node(&mut self, node: &SplatNode<'pr>) {
        if node
            .expression()
            .is_some_and(|e| e.as_local_variable_read_node().is_some())
        {
            return;
        }
        ruby_prism::visit_splat_node(self, node);
    }

    fn visit_assoc_splat_node(&mut self, node: &AssocSplatNode<'pr>) {
        if node
            .value()
            .is_some_and(|e| e.as_local_variable_read_node().is_some())
        {
            return;
        }
        ruby_prism::visit_assoc_splat_node(self, node);
    }

    fn visit_block_argument_node(&mut self, node: &BlockArgumentNode<'pr>) {
        if node
            .expression()
            .is_some_and(|e| e.as_local_variable_read_node().is_some())
        {
            return;
        }
        ruby_prism::visit_block_argument_node(self, node);
    }

    fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
        self.reference(&node.as_node(), node.name().as_slice());
    }

    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.reference(&node.as_node(), node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.reference(&node.as_node(), node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        self.reference(&node.as_node(), node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        self.reference(&node.as_node(), node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        if self.pattern == 0 {
            self.reference(&node.as_node(), node.name().as_slice());
        }
    }
}
