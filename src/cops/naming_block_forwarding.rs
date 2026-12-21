//! `Naming/BlockForwarding`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), on every `def`/`defs` with arguments whose last
//! argument is a `blockarg`: with `EnforcedStyle: anonymous` it skips an
//! anonymous `&`, a method with a `kwarg`/`kwoptarg` anywhere in its
//! arguments, and a body that uses the block's name as an `lvar`/`lvasgn`
//! outside a `block_pass`; with `explicit` it skips a named `&block`. It then
//! walks every `block_pass` descendant of the def (pre-order): if any sits
//! inside a block (any ancestor, even outside the def) and the target Ruby is
//! <= 3.3, the def gets no offense at all; otherwise each non-symbol
//! `block_pass` whose source equals the `blockarg`'s source is flagged,
//! followed by the `blockarg` itself. Parser-vs-Prism mapping:
//!
//! * `def`/`defs` = DefNode; `arguments.empty?` = no ParametersNode;
//!   `last_argument` is a `blockarg` exactly when `ParametersNode#block` is
//!   set (Parser puts the `blockarg` last), and its `name` is
//!   `BlockParameterNode#name`. Both use the node's whole location
//!   (`&` through the name) as the source.
//! * `kwarg`/`kwoptarg` descendants of `args` = RequiredKeyword/
//!   OptionalKeywordParameterNode anywhere under the ParametersNode (default
//!   values included, so a lambda's keyword parameter counts).
//! * `block_pass` = BlockArgumentNode (in a CallNode's or SuperNode's
//!   `block`, or an index write's); its `sym` child is a SymbolNode (an
//!   interpolated symbol is Parser's `dsym`).
//! * `each_ancestor(:any_block)`: Parser's `block`/`numblock`/`itblock` wraps
//!   the call (receiver and arguments included) that Prism gives the
//!   BlockNode to, and a lambda is a `block` too. So a node is inside a block
//!   when it is under a CallNode/SuperNode/ForwardingSuperNode carrying a
//!   BlockNode, or under a LambdaNode.
//! * `lvar` = LocalVariableReadNode (and, from Ruby 3.4, ItLocalVariableReadNode),
//!   except as a BlockArgumentNode's direct expression (`block_pass`
//!   parent). `lvasgn` = the LocalVariable*WriteNodes and the
//!   LocalVariableTargetNodes of multiple assignment, `rescue =>` and `for`;
//!   targets in patterns are Parser's `match_var` and MatchWriteNode targets
//!   belong to `match_with_lvasgn`, so neither counts. The search covers the
//!   def's body only (`node.body.each_node`).
//! * Parentheses (anonymous style): the `block_pass`'s parent is the call
//!   (`parenthesized_call?` = a `(` opening; `index_call?` = a dotless
//!   `[]`/`[]=` send), and `add_parentheses` removes the character after the
//!   selector (or `super` keyword), inserts `(` before it and `)` after the
//!   send. The `blockarg`'s parent is `args` (parenthesized = DefNode's
//!   `lparen_loc`): the space left of the ParametersNode (spaces/tabs, then
//!   newlines) becomes `(` and `)` goes after it.

use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Naming/BlockForwarding";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockForwarding),
    notes: "0 diffs: spec corpus; 5 repos own+default config; default repos at 3.1/3.4 anonymous, \
            3.1 explicit, 3.4 explicit BlockForwardingName blk, 3.3 anonymous and explicit with \
            BlockForwardingName proc; -a/-A on rails/mastodon/discourse and spec corpus -A.",
};

pub struct BlockForwarding;

pub struct Cfg {
    anonymous: bool,
    forwarding_name: Vec<u8>,
    /// `target_ruby_version <= 3.3` (`invalidates_syntax?`).
    block_bug: bool,
    /// `Config#it_block`: `it` in a parameterless block is an lvar.
    it_lvar: bool,
}

impl super::NativeCop for BlockForwarding {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let anonymous = match cop_config.str("EnforcedStyle") {
            Some("anonymous") => true,
            Some("explicit") => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let forwarding_name = match cop_config.get("BlockForwardingName") {
            None => b"block".to_vec(),
            Some(v) => match v.as_str() {
                Some(s) => s.as_bytes().to_vec(),
                None => return Err("non-string BlockForwardingName".to_string()),
            },
        };
        Ok(Box::new(Cfg {
            anonymous,
            forwarding_name,
            block_bug: config.target_ruby_version() <= 3.3,
            it_lvar: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// How `add_parentheses` would wrap an argument's parent, if it must.
#[derive(Clone, Copy)]
enum Parens {
    /// Parenthesized, or an index call.
    None,
    /// A send/super: the character at `args_begin` (right after the selector
    /// or keyword) and the send's end.
    Call { args_begin: usize, send_end: usize },
    /// The def's unparenthesized `args`.
    Args { begin: usize, end: usize },
}

struct Pass {
    begin: usize,
    end: usize,
    in_block: bool,
    sym: bool,
    parens: Parens,
}

struct Def {
    /// The `blockarg`'s range and parentheses, when the def is not already
    /// in the expected style.
    blockarg: Option<(usize, usize, Parens)>,
    /// Explicit style: `BlockForwardingName` is used as a local variable.
    name_in_use: bool,
    passes: std::ops::Range<usize>,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw[..];
        let mut c = Collector {
            cfg: self,
            src,
            passes: vec![],
            defs: vec![],
        };
        c.collect(file.nodes());
        let mut offenses = vec![];
        let mut seen = HashSet::new();
        for def in &c.defs {
            let Some((ab, ae, aparens)) = def.blockarg else {
                continue;
            };
            let passes = &c.passes[def.passes.clone()];
            if self.block_bug && passes.iter().any(|p| p.in_block) {
                continue;
            }
            let arg_src = &src[ab..ae];
            for p in passes {
                if !p.sym && &src[p.begin..p.end] == arg_src {
                    self.register(src, p.begin, p.end, p.parens, def, &mut seen, &mut offenses);
                }
            }
            self.register(src, ab, ae, aparens, def, &mut seen, &mut offenses);
        }
        offenses
    }
}

impl Cfg {
    #[allow(clippy::too_many_arguments)]
    fn register(
        &self,
        src: &[u8],
        begin: usize,
        end: usize,
        parens: Parens,
        def: &Def,
        seen: &mut HashSet<(usize, usize)>,
        offenses: &mut Vec<Offense>,
    ) {
        if !seen.insert((begin, end)) {
            return;
        }
        let style = if self.anonymous {
            "anonymous"
        } else {
            "explicit"
        };
        let mut c = Corrector::new(src.len());
        if self.anonymous {
            let _ = c.replace(begin, end, "&");
            match parens {
                Parens::None => {}
                Parens::Call {
                    args_begin,
                    send_end,
                } => {
                    let e = (args_begin + char_len(src, args_begin)).min(src.len());
                    let _ = c.remove(args_begin, e);
                    let _ = c.insert_before(args_begin, e, "(");
                    let _ = c.insert_after(send_end, send_end, ")");
                }
                Parens::Args { begin, end } => {
                    let mut pos = begin;
                    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
                        pos -= 1;
                    }
                    while pos > 0 && src[pos - 1] == b'\n' {
                        pos -= 1;
                    }
                    let _ = c.replace(pos, begin, "(");
                    let _ = c.insert_after(begin, end, ")");
                }
            }
        } else if !def.name_in_use {
            let mut text = b"&".to_vec();
            text.extend_from_slice(&self.forwarding_name);
            let _ = c.replace(begin, end, text);
        }
        let correctable = !c.is_empty();
        offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use {style} block forwarding."),
            begin,
            end,
            correctable,
            corrector: correctable.then_some(c),
            ..Default::default()
        });
    }
}

fn char_len(src: &[u8], at: usize) -> usize {
    match src.get(at) {
        Some(&b) if b >= 0xF0 => 4,
        Some(&b) if b >= 0xE0 => 3,
        Some(&b) if b >= 0xC0 => 2,
        _ => 1,
    }
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Records, in Parser's pre-order, every `block_pass` and, for every def,
/// the `block_pass`es under it.
struct Collector<'a> {
    cfg: &'a Cfg,
    src: &'a [u8],
    passes: Vec<Pass>,
    defs: Vec<Def>,
}

impl Collector<'_> {
    fn def_info(&self, node: &ruby_prism::DefNode<'_>) -> Def {
        let empty = Def {
            blockarg: None,
            name_in_use: false,
            passes: 0..0,
        };
        let Some(params) = node.parameters() else {
            return empty;
        };
        let Some(blockarg) = params.block().and_then(|b| b.as_block_parameter_node()) else {
            return empty;
        };
        let (ab, ae) = range(&blockarg.location());
        let body = node.body();
        let mut name_in_use = false;
        if self.cfg.anonymous {
            if blockarg.name().is_none() {
                return empty;
            }
            let mut kw = KwFinder { found: false };
            kw.visit_parameters_node(&params);
            if kw.found {
                return empty;
            }
            // `last_argument.source[1..]`.
            if lvar_used(body.as_ref(), &self.src[ab + 1..ae], self.cfg.it_lvar) {
                return empty;
            }
        } else {
            if blockarg.name().is_some() {
                return empty;
            }
            name_in_use = lvar_used(body.as_ref(), &self.cfg.forwarding_name, self.cfg.it_lvar);
        }
        let parens = if node.lparen_loc().is_some() {
            Parens::None
        } else {
            let (b, e) = range(&params.location());
            Parens::Args { begin: b, end: e }
        };
        Def {
            blockarg: Some((ab, ae, parens)),
            name_in_use,
            passes: 0..0,
        }
    }
}

fn call_parens(call: &ruby_prism::CallNode<'_>) -> Parens {
    if call.opening_loc().is_some_and(|o| o.as_slice() == b"(") {
        return Parens::None;
    }
    let name = call.name();
    let name = name.as_slice();
    if (name == b"[]" || name == b"[]=") && call.call_operator_loc().is_none() {
        return Parens::None;
    }
    match call.message_loc() {
        Some(m) => Parens::Call {
            args_begin: m.end() as usize,
            send_end: super::util::send_range(call).1,
        },
        None => Parens::None,
    }
}

impl Collector<'_> {
    fn collect(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        // Defs whose passes are still being recorded: (index, subtree end).
        let mut open: Vec<(usize, u32)> = vec![];
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::BlockArgumentNode]) {
            while let Some(&(idx, end)) = open.last() {
                if id < end {
                    break;
                }
                self.defs[idx].passes.end = self.passes.len();
                open.pop();
            }
            let node = nodes.node(id);
            if let Some(def) = node.as_def_node() {
                let mut info = self.def_info(&def);
                let start = self.passes.len();
                info.passes = start..start;
                open.push((self.defs.len(), nodes.subtree(id).end));
                self.defs.push(info);
            } else if let Some(arg) = node.as_block_argument_node() {
                self.pass(nodes, id, &arg);
            }
        }
        for (idx, _) in open {
            self.defs[idx].passes.end = self.passes.len();
        }
    }

    fn pass(
        &mut self,
        nodes: &super::nodes::NodeIndex<'_>,
        id: super::nodes::Id,
        node: &ruby_prism::BlockArgumentNode<'_>,
    ) {
        let (begin, end) = range(&node.location());
        let parent = nodes.parent_node(id);
        let is_block = |b: Option<Node<'_>>| {
            b.is_some_and(|b| {
                range(&b.location()) == (begin, end) && b.as_block_argument_node().is_some()
            })
        };
        // The parentheses `add_parentheses` would add around the parent's
        // arguments, when this is the parent's block.
        let parens = match parent {
            Some(p) if p.as_call_node().is_some_and(|c| is_block(c.block())) => {
                call_parens(&p.as_call_node().unwrap())
            }
            Some(p) if p.as_super_node().is_some_and(|s| is_block(s.block())) => {
                let s = p.as_super_node().unwrap();
                if s.lparen_loc().is_some() {
                    Parens::None
                } else {
                    Parens::Call {
                        args_begin: s.keyword_loc().end() as usize,
                        send_end: s.location().end() as usize,
                    }
                }
            }
            _ => Parens::None,
        };
        // Parser `any_block` ancestors: calls and `super`s with a literal
        // block (from their receiver and arguments too), `zsuper`s with a
        // block and lambdas.
        let in_block = nodes.ancestors(id).any(|a| {
            let n = nodes.node(a);
            if let Some(c) = n.as_call_node() {
                c.block().is_some_and(|b| b.as_block_node().is_some())
            } else if let Some(s) = n.as_super_node() {
                s.block().is_some_and(|b| b.as_block_node().is_some())
            } else if let Some(f) = n.as_forwarding_super_node() {
                f.block().is_some()
            } else {
                n.as_lambda_node().is_some()
            }
        });
        self.passes.push(Pass {
            begin,
            end,
            in_block,
            sym: node
                .expression()
                .is_some_and(|e| e.as_symbol_node().is_some()),
            parens,
        });
    }
}

/// `kwarg`/`kwoptarg` descendants of the def's `args`.
struct KwFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for KwFinder {
    fn visit_required_keyword_parameter_node(
        &mut self,
        _node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.found = true;
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        _node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.found = true;
    }
}

/// `use_block_argument_as_local_variable?`: an `lvar`/`lvasgn` named `name`
/// in the body, outside a `block_pass`. `it` is an `lvar` only from Ruby 3.4
/// (`ruby34`); before that Parser reads it as a method call.
fn lvar_used(body: Option<&Node<'_>>, name: &[u8], ruby34: bool) -> bool {
    let Some(body) = body else {
        return false;
    };
    let mut f = LvarFinder {
        name,
        ruby34,
        in_pattern: false,
        found: false,
    };
    f.visit(body);
    f.found
}

struct LvarFinder<'a> {
    name: &'a [u8],
    ruby34: bool,
    in_pattern: bool,
    found: bool,
}

impl LvarFinder<'_> {
    fn hit(&mut self, name: &[u8]) {
        if name == self.name {
            self.found = true;
        }
    }

    fn visit_pattern<'pr>(&mut self, pattern: &Node<'pr>) {
        let was = std::mem::replace(&mut self.in_pattern, true);
        self.visit(pattern);
        self.in_pattern = was;
    }

    fn visit_not_pattern<'pr>(&mut self, node: &Node<'pr>) {
        let was = std::mem::replace(&mut self.in_pattern, false);
        self.visit(node);
        self.in_pattern = was;
    }

    /// An `in` clause's pattern, with its guard (an IfNode/UnlessNode around
    /// the pattern) read as an expression.
    fn visit_in_pattern<'pr>(&mut self, pattern: &Node<'pr>) {
        if let Some(i) = pattern.as_if_node() {
            if let Some(s) = i.statements() {
                self.visit_pattern(&s.as_node());
            }
            self.visit_not_pattern(&i.predicate());
        } else if let Some(u) = pattern.as_unless_node() {
            if let Some(s) = u.statements() {
                self.visit_pattern(&s.as_node());
            }
            self.visit_not_pattern(&u.predicate());
        } else {
            self.visit_pattern(pattern);
        }
    }
}

impl<'pr> Visit<'pr> for LvarFinder<'_> {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.hit(node.name().as_slice());
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        _node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        if self.ruby34 {
            self.hit(b"it");
        }
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        if let Some(e) = node.expression()
            && e.as_local_variable_read_node().is_none()
        {
            self.visit(&e);
        }
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.hit(node.name().as_slice());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if !self.in_pattern {
            self.hit(node.name().as_slice());
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.visit_call_node(&node.call());
    }

    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        if let Some(p) = node.predicate() {
            self.visit(&p);
        }
        for c in node.conditions().iter() {
            if let Some(i) = c.as_in_node() {
                self.visit_in_pattern(&i.pattern());
                if let Some(s) = i.statements() {
                    self.visit_statements_node(&s);
                }
            } else {
                self.visit(&c);
            }
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        self.visit_not_pattern(&node.expression());
    }
}
