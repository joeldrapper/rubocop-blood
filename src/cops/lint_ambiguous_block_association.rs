//! `Lint/AmbiguousBlockAssociation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two checks. Parser-vs-Prism mapping:
//!
//! * `on_send`/`on_csend`: every CallNode (with or without `&.`). Its Parser
//!   arguments are Prism's plus a block-pass (`util::has_parser_args`); the
//!   last one is the block-pass if there is one, else the last Prism
//!   argument. That argument is an `any_block` when it is a CallNode with a
//!   literal BlockNode, a `super`/`zsuper` (SuperNode/ForwardingSuperNode)
//!   with one, or a LambdaNode (`(block (lambda) ...)`). `parenthesized?` is
//!   a `)` closing, `assignment?` (`loc.operator`) an `equal_loc`.
//!   `lambda_or_proc?` is BlockNode#lambda? (a block on a call named `lambda`,
//!   any receiver, or `->`) or `proc?`, whose pattern says `block`: a block
//!   (not a numbered/`it` one) on `proc` without receiver or on
//!   `Proc.new`/`::Proc.new` without `&.` (Prism always makes `_1`/`it`
//!   blocks; Parser only from Ruby 2.7/3.4, so below that they are plain
//!   blocks). The offense is the Parser `send`
//!   (`util::send_range`); the correction mirrors `wrap_in_parentheses`
//!   (selector end to first argument → `(`, `)` after the last argument),
//!   setters included, as upstream does.
//! * `on_block`: a CallNode without `&.` with a `do ... end` BlockNode and
//!   unparenthesized Prism arguments. `each_node(:call)` over the last
//!   argument is a pre-order walk of its CallNodes (Prism's child order is
//!   Parser's); a candidate's Parser range is `util::send_range`.
//!
//! `AllowedMethods` (with `IgnoredMethods`/`ExcludedMethods` unless one holds
//! a regexp) compares method names as strings, so only string entries can
//! match. `AllowedPatterns`/`IgnoredPatterns` (plus the deprecated keys when
//! one holds a regexp) are `Regexp.new`ed: strings and regexps compile with
//! Onigmo semantics (`config::value::Regexp`); anything else, or a pattern
//! that does not compile, raises upstream and goes to the bridge.

use super::util::{BlockKind, has_parser_args, literal_block, offense, send_range};
use crate::config::value::{Regexp, Value};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::Quote;
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/AmbiguousBlockAssociation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousBlockAssociation),
    notes: "0 diffs: spec corpus, corpus (own/default config), AllowedMethods, \
            AllowedPatterns (strings, regexps), deprecated IgnoredMethods/ExcludedMethods/\
            IgnoredPatterns, edge cases (Ruby 2.6/2.7/3.4); autocorrect -a/-A on \
            rails/mastodon/discourse (own/default config) and the spec corpus",
};

const BLOCK_METHODS: &[&[u8]] = &[
    b"map",
    b"collect",
    b"flat_map",
    b"collect_concat",
    b"select",
    b"filter",
    b"find_all",
    b"reject",
    b"find",
    b"detect",
    b"each",
    b"each_with_object",
    b"each_with_index",
    b"reduce",
    b"inject",
    b"sort_by",
    b"min_by",
    b"max_by",
    b"group_by",
    b"filter_map",
];

const OPERATOR_METHODS: &str = "\
    | ^ & <=> == === =~ > >= < <= << >> + - * / % ** ~ +@ -@ !@ ~@ [] []= ! != !~ `";

pub struct AmbiguousBlockAssociation;

pub struct Cfg {
    /// Whether Parser (for the target Ruby) makes `_1`/`it` blocks
    /// `numblock`/`itblock` (below, `_1` and `it` are plain names).
    numblock: bool,
    itblock: bool,
    allowed_methods: Vec<Vec<u8>>,
    patterns: Vec<Regexp>,
}

fn list(cop_config: &CopConfig, key: &str) -> Vec<Value> {
    cop_config.get(key).map(Value::to_array).unwrap_or_default()
}

impl super::NativeCop for AmbiguousBlockAssociation {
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
        let deprecated = [
            list(cop_config, "IgnoredMethods"),
            list(cop_config, "ExcludedMethods"),
        ]
        .concat();
        let deprecated_regexp = deprecated.iter().any(|v| matches!(v, Value::Regexp(_)));
        let mut methods = list(cop_config, "AllowedMethods");
        let mut patterns = [
            list(cop_config, "AllowedPatterns"),
            list(cop_config, "IgnoredPatterns"),
        ]
        .concat();
        if deprecated_regexp {
            patterns.extend(deprecated);
        } else {
            methods.extend(deprecated);
        }
        let allowed_methods = methods
            .iter()
            .filter_map(|v| match v {
                Value::Str(s) => Some(s.as_bytes().to_vec()),
                _ => None,
            })
            .collect();
        let patterns = patterns
            .iter()
            .map(|v| {
                let re = match v {
                    Value::Str(s) => Regexp::new(s.clone(), 0),
                    Value::Regexp(r) => Regexp::new(r.source.clone(), r.options),
                    // `Regexp.new` raises a TypeError upstream.
                    other => return Err(format!("AllowedPatterns: {}", other.inspect())),
                };
                match re.compiled() {
                    Some(_) => Ok(re),
                    None => Err(format!("AllowedPatterns: invalid regexp {}", re.source)),
                }
            })
            .collect::<Result<_, _>>()?;
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            allowed_methods,
            patterns,
        }))
    }
}

impl Cfg {
    fn allowed_method(&self, name: &[u8]) -> bool {
        self.allowed_methods.iter().any(|m| m == name)
    }

    fn matches_allowed_pattern(&self, text: &str) -> bool {
        self.patterns.iter().any(|p| p.is_match(text))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            cfg: self,
            offenses: vec![],
            seen: HashSet::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

/// A Parser `any_block` used as an argument: the block's send part.
struct BlockArg<'pr> {
    /// The send part's method name (`super` for `super`/`zsuper`).
    name: &'pr [u8],
    /// The send part's Parser range.
    send: (usize, usize),
    /// Whether the send part has arguments.
    send_args: bool,
    lambda_or_proc: bool,
}

fn block_arg<'pr>(node: &Node<'pr>, cfg: &Cfg) -> Option<BlockArg<'pr>> {
    if let Some(l) = node.as_lambda_node() {
        let op = l.operator_loc();
        return Some(BlockArg {
            name: b"lambda",
            send: (op.start() as usize, op.end() as usize),
            send_args: false,
            lambda_or_proc: true,
        });
    }
    if let Some(c) = node.as_call_node() {
        let block = literal_block(&c)?;
        let name = c.name().as_slice();
        let plain_block = match super::util::block_kind(&block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !cfg.numblock,
            BlockKind::Itblock => !cfg.itblock,
        };
        let proc = plain_block
            && !c.is_safe_navigation()
            && match c.receiver() {
                None => name == b"proc",
                Some(r) => name == b"new" && super::util::is_global_const(&r, &[b"Proc"]),
            };
        return Some(BlockArg {
            name,
            send: send_range(&c),
            send_args: has_parser_args(&c),
            lambda_or_proc: name == b"lambda" || proc,
        });
    }
    if let Some(s) = node.as_super_node() {
        s.block()?.as_block_node()?;
        let start = s.location().start() as usize;
        let mut end = s.keyword_loc().end() as usize;
        if let Some(a) = s.arguments() {
            end = end.max(a.location().end() as usize);
        }
        if let Some(r) = s.rparen_loc() {
            end = end.max(r.end() as usize);
        }
        return Some(BlockArg {
            name: b"super",
            send: (start, end),
            send_args: s.arguments().is_some(),
            lambda_or_proc: false,
        });
    }
    if let Some(s) = node.as_forwarding_super_node() {
        s.block()?;
        let k = s.keyword_loc();
        return Some(BlockArg {
            name: b"super",
            send: (k.start() as usize, k.end() as usize),
            send_args: false,
            lambda_or_proc: false,
        });
    }
    None
}

/// Parser's last argument: the block-pass, or the last Prism argument.
fn last_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        return Some(b);
    }
    call.arguments()?.arguments().iter().last()
}

fn parenthesized(call: &CallNode<'_>, src: &[u8]) -> bool {
    call.closing_loc()
        .is_some_and(|l| &src[l.start() as usize..l.end() as usize] == b")")
}

/// `find_block_method_arg`: the first call (pre-order) under the last
/// argument that ends where the outer send ends, is a block method and has
/// no arguments.
struct Finder {
    end_pos: usize,
    found: Option<(Vec<u8>, (usize, usize))>,
}

impl<'pr> Visit<'pr> for Finder {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        let range = send_range(node);
        if range.1 == self.end_pos
            && BLOCK_METHODS.contains(&node.name().as_slice())
            && !has_parser_args(node)
        {
            self.found = Some((node.name().as_slice().to_vec(), range));
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }
}

impl Walker<'_, '_> {
    fn text(&self, range: (usize, usize)) -> std::borrow::Cow<'_, str> {
        self.file.source.text(range.0, range.1)
    }

    /// Adds an offense whose message `format` built from `quotes`.
    fn add(
        &mut self,
        range: (usize, usize),
        message: String,
        quotes: &[&Quote],
        corrector: Option<Corrector>,
    ) {
        if self.seen.insert(range) {
            let mut o = offense(COP_NAME, Severity::Warning, message, range.0, range.1, None);
            o.message_state = Quote::state_of(quotes.iter().copied(), State::FORMATTED_BINARY);
            o.correctable = corrector.is_some();
            o.corrector = corrector;
            self.offenses.push(o);
        }
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        let src = &self.file.source.raw;
        let Some(last) = last_argument(call) else {
            return;
        };
        let Some(arg) = block_arg(&last, self.cfg) else {
            return;
        };
        if arg.send_args || parenthesized(call, src) || arg.lambda_or_proc {
            return;
        }
        let name = call.name().as_slice();
        let operator = std::str::from_utf8(name)
            .is_ok_and(|n| OPERATOR_METHODS.split_whitespace().any(|o| o == n));
        if call.equal_loc().is_some()
            || operator
            || name == b"[]"
            || self.cfg.allowed_method(arg.name)
            || self.cfg.matches_allowed_pattern(&self.text(arg.send))
        {
            return;
        }
        let last_loc = last.location();
        let param = (self.file.source).quote(last_loc.start() as usize, last_loc.end() as usize);
        let method = self.file.source.quote(arg.send.0, arg.send.1);
        let message = format!(
            "Parenthesize the param `{}` to make sure that the block will be associated \
             with the `{}` method call.",
            param.text, method.text,
        );
        // `wrap_in_parentheses`: `range` runs from the selector's end to the
        // first argument's begin; `remove(range)`, `insert_before(range, '(')`,
        // `insert_after(last_argument, ')')`, in that order.
        let corrector = call.message_loc().and_then(|sel| {
            let first = call.arguments()?.arguments().iter().next()?;
            let (begin, end) = (sel.end() as usize, first.location().start() as usize);
            let mut c = Corrector::new(src.len());
            c.remove(begin, end).ok()?;
            c.insert_before(begin, end, "(").ok()?;
            c.insert_after(last_loc.start() as usize, last_loc.end() as usize, ")")
                .ok()?;
            Some(c)
        });
        self.add(send_range(call), message, &[&param, &method], corrector);
    }

    fn on_block(&mut self, call: &CallNode<'_>) {
        let src = &self.file.source.raw;
        let Some(block) = literal_block(call) else {
            return;
        };
        let closing = block.closing_loc();
        if &src[closing.start() as usize..closing.end() as usize] == b"}"
            || call.is_safe_navigation()
            || call.arguments().is_none()
            || parenthesized(call, src)
        {
            return;
        }
        let Some(last) = last_argument(call) else {
            return;
        };
        let mut finder = Finder {
            end_pos: send_range(call).1,
            found: None,
        };
        finder.visit(&last);
        let Some((inner, range)) = finder.found else {
            return;
        };
        let inner_name = inner.as_slice();
        if self.cfg.allowed_method(inner_name)
            || self.cfg.matches_allowed_pattern(&self.text(range))
        {
            return;
        }
        let inner = self.file.source.quote_bytes(inner_name);
        let outer = self.file.source.quote_bytes(call.name().as_slice());
        let message = format!(
            "`{}` is called without a block because the `do` block binds to `{}`. \
             Use braces or extract to a variable.",
            inner.text, outer.text,
        );
        self.add(range, message, &[&inner, &outer], None);
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        self.on_block(node);
        ruby_prism::visit_call_node(self, node);
    }
}
