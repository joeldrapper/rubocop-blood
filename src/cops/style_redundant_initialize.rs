//! `Style/RedundantInitialize`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `def initialize` (not `defs`):
//!
//! * skipped when its parameters hold a `restarg`, `kwrestarg`,
//!   `forward_arg` (`*`, `**`, `...`; not `**nil`, not `&blk`), or when
//!   `AllowComments` is on and `contains_comments?` holds without
//!   `comments_contain_disables?`;
//! * an empty body with no parameters at all: `MSG_EMPTY`;
//! * a body that is one `super`/`zsuper` (no literal block, not a `begin`),
//!   with only required positional parameters, and either `zsuper` or
//!   `args.map(&:name) == super.arguments.map { |a| a.children[0] }`: `MSG`.
//!   That comparison is on `children[0]`, so `super(:a)`, `super(a = 1)` and
//!   `super(def a; end)` all match a parameter `a` ([`first_child_symbol`]).
//!
//! The correction removes the def's whole lines (comments inside it too, as
//! upstream does when `AllowComments` is off).
//!
//! `CommentsHelp#find_end_line` decides which lines count as the def's: from
//! its first line up to (excluding) the line of its right sibling in the
//! Parser AST, or else its parent's `end` line, or else its parent's first
//! line ([`Checker::find_end_line`]). That reproduces upstream's quirks: the
//! last statement of a multi-statement body (a `begin` with no `end`) and a
//! def passed to a call without parentheses (`private def initialize`) get
//! an empty line range, so their comments never count, and comments after
//! the def up to the next statement do count.

use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/RedundantInitialize";
pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantInitialize),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, default/src repos, rubocop spec suite, -a/-A on repos and mini corpus; scratch configs AllowComments true/false/nil, Safe/SafeAutoCorrect/AutoCorrect false, TargetRubyVersion 2.7/3.4, CRLF, Latin-1, Shift_JIS, directives inside/around the def, endless defs, `super` argument shapes (`:a`, `a = 1`, `def a`, `&b`, splats), defs as call/array/hash/ternary/`and` operands; native autocorrect; `find_end_line` quirks reproduced (comments after the last statement of a multi-statement body or in `private def initialize` never count)",
};

const MSG: &str = "Remove unnecessary `initialize` method.";
const MSG_EMPTY: &str = "Remove unnecessary empty `initialize` method.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantInitialize;

impl super::NativeCop for RedundantInitialize {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            // `cop_config['AllowComments']`: nil is false.
            allow_comments: cop_config.get("AllowComments").is_some_and(|v| v.truthy()),
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

struct Configured {
    allow_comments: bool,
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let mut c = Checker {
            file,
            src,
            allow_comments: self.allow_comments,
            comment_lines: file
                .parse
                .comments()
                .map(|c| src.line_index().line_of(c.location().start() as usize))
                .collect(),
            stack: vec![],
            out: vec![],
        };
        c.visit(&file.parse.node());
        for o in &mut c.out {
            o.correction_safe = self.safe;
        }
        c.out
    }
}

struct Checker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    allow_comments: bool,
    /// 0-based first line of every comment (`comment_index`).
    comment_lines: HashSet<usize>,
    /// Ancestors of the node being visited (the node itself on top).
    stack: Vec<Node<'pr>>,
    out: Vec<Offense>,
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn line(&self, byte: usize) -> usize {
        self.src.line_index().line_of(byte)
    }

    fn start_line(&self, n: &Node<'_>) -> usize {
        self.line(n.location().start() as usize)
    }

    fn check(&mut self, def: &DefNode<'pr>) {
        if def.receiver().is_some() || def.name().as_slice() != b"initialize" {
            return;
        }
        let params = def.parameters();
        if let Some(p) = &params {
            let kwrest = p.keyword_rest();
            if p.rest()
                .is_some_and(|r| r.as_rest_parameter_node().is_some())
                || kwrest.is_some_and(|k| {
                    k.as_keyword_rest_parameter_node().is_some()
                        || k.as_forwarding_parameter_node().is_some()
                })
            {
                return;
            }
        }
        if self.allow_comments && self.allowed_by_comments(def) {
            return;
        }
        let msg = match def.body() {
            None => {
                let empty = params.as_ref().is_none_or(|p| {
                    p.requireds().is_empty()
                        && p.optionals().is_empty()
                        && p.rest().is_none()
                        && p.posts().is_empty()
                        && p.keywords().is_empty()
                        && p.keyword_rest().is_none()
                        && p.block().is_none()
                });
                if !empty {
                    return;
                }
                MSG_EMPTY
            }
            Some(body) => {
                // `body.begin_type?` and `initialize_forwards?`.
                if super::util::parser_begin_children(&body).is_some() {
                    return;
                }
                let stmt = match body.as_statements_node() {
                    Some(s) => match s.body().iter().next() {
                        Some(n) => n,
                        None => return,
                    },
                    None => body,
                };
                // `(args $arg*)`: required positional parameters only.
                let mut names: Vec<Vec<u8>> = vec![];
                if let Some(p) = &params {
                    if !(p.optionals().is_empty()
                        && p.rest().is_none()
                        && p.posts().is_empty()
                        && p.keywords().is_empty()
                        && p.keyword_rest().is_none()
                        && p.block().is_none())
                    {
                        return;
                    }
                    for r in p.requireds().iter() {
                        match r.as_required_parameter_node() {
                            Some(r) => names.push(r.name().as_slice().to_vec()),
                            None => return,
                        }
                    }
                }
                if let Some(z) = stmt.as_forwarding_super_node() {
                    if z.block().is_some() {
                        return;
                    }
                } else if let Some(s) = stmt.as_super_node() {
                    let mut args: Vec<Node<'_>> = s
                        .arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default();
                    match s.block() {
                        Some(b) if b.as_block_argument_node().is_some() => args.push(b),
                        Some(_) => return,
                        None => {}
                    }
                    if args.len() != names.len()
                        || !args
                            .iter()
                            .zip(&names)
                            .all(|(a, n)| first_child_symbol(a).as_deref() == Some(n.as_slice()))
                    {
                        return;
                    }
                } else {
                    return;
                }
                MSG
            }
        };
        let loc = def.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let edit = super::util::whole_lines_removal(&self.src.raw, begin, end);
        self.out.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            msg.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// `contains_comments?(node) && !comments_contain_disables?(node, name)`.
    fn allowed_by_comments(&self, def: &DefNode<'pr>) -> bool {
        let start = self.line(def.location().start() as usize);
        let end = self.find_end_line(def);
        if !(start..end).any(|l| self.comment_lines.contains(&l)) {
            return false;
        }
        // Lines 1-based; the node's range is exclusive, a directive's inclusive.
        let (s, e) = (start as i64 + 1, end as i64 + 1);
        let disabled = self
            .file
            .comment_config
            .and_then(|cc| cc.disabled_ranges_for(COP_NAME))
            .is_some_and(|ranges| {
                ranges.iter().any(|r| {
                    let (a, b) = (r.begin, r.end);
                    (s < e && a <= s && b >= e - 1) || (a <= b && s <= a && b < e)
                })
            });
        !disabled
    }

    /// `CommentsHelp#find_end_line` for a def (0-based): the line of its
    /// Parser right sibling, else its Parser parent's `end` line, else the
    /// parent's first line, else (no parent) the def's last line.
    fn find_end_line(&self, def: &DefNode<'pr>) -> usize {
        let dl = def.location();
        let (ds, de) = (dl.start() as usize, dl.end() as usize);
        let last_line = self.line(de.saturating_sub(1).max(ds));
        // Ancestors, nearest first, without `StatementsNode`s.
        let anc: Vec<&Node<'pr>> = self
            .stack
            .iter()
            .rev()
            .skip(1)
            .filter(|n| n.as_statements_node().is_none())
            .collect();
        let Some(p) = anc.first() else {
            return last_line;
        };
        let lin = |b: u32| self.line(b as usize);
        // The statements list of `stmts` holding the def, and its index.
        let find = |stmts: Option<Node<'pr>>| -> Option<(Vec<Node<'pr>>, usize)> {
            let s = stmts?;
            let list: Vec<Node<'pr>> = match s.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![s],
            };
            let k = list.iter().position(|n| {
                let l = n.location();
                l.start() as usize == ds && l.end() as usize == de
            })?;
            Some((list, k))
        };
        // A body inside `p`: one statement is `p`'s child (`single`), more
        // are a `begin` without `end`.
        let body = |stmts: Option<Node<'pr>>, single: &dyn Fn() -> usize| -> Option<usize> {
            let (list, k) = find(stmts)?;
            Some(if list.len() == 1 {
                single()
            } else if k + 1 < list.len() {
                self.start_line(&list[k + 1])
            } else {
                self.start_line(&list[0])
            })
        };
        // Statements that are `p`'s children directly (`kwbegin`, `(...)`).
        let direct = |stmts: Option<Node<'pr>>, close: usize| -> Option<usize> {
            let (list, k) = find(stmts)?;
            Some(if k + 1 < list.len() {
                self.start_line(&list[k + 1])
            } else {
                close
            })
        };
        let p_line = self.start_line(p);
        let first_stmt_line = |s: Option<ruby_prism::StatementsNode<'pr>>| {
            s.and_then(|s| s.body().iter().next())
                .map(|n| self.start_line(&n))
        };
        let if_parent = |n: &ruby_prism::IfNode<'pr>| -> usize {
            let elsif = n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif");
            match n.end_keyword_loc() {
                Some(e) if !elsif => lin(e.start()),
                _ => self.start_line(&n.as_node()),
            }
        };
        let unless_parent = |n: &ruby_prism::UnlessNode<'pr>| -> usize {
            n.end_keyword_loc()
                .map_or(self.start_line(&n.as_node()), |e| lin(e.start()))
        };
        let r = if let Some(prog) = p.as_program_node() {
            // `(begin ...)` with two or more statements; a lone def has no parent.
            body(Some(prog.statements().as_node()), &|| last_line)
        } else if let Some(n) = p.as_parentheses_node() {
            direct(n.body(), lin(n.closing_loc().start()))
        } else if let Some(n) = p.as_begin_node() {
            let stmts = n.statements().map(|s| s.as_node());
            if n.rescue_clause().is_none() && n.ensure_clause().is_none() {
                let close = n.end_keyword_loc().map_or(p_line, |e| lin(e.start()));
                if n.begin_keyword_loc().is_some() {
                    direct(stmts, close)
                } else {
                    body(stmts, &|| close)
                }
            } else if let Some(r) = n.rescue_clause() {
                let l = self.start_line(&r.as_node());
                body(stmts, &|| l)
            } else {
                let e = n.ensure_clause().unwrap();
                // An empty ensure body is nil: the parent `ensure` starts at the def.
                let l = first_stmt_line(e.statements()).unwrap_or(self.line(ds));
                body(stmts, &|| l)
            }
        } else if let Some(n) = p.as_rescue_node() {
            body(n.statements().map(|s| s.as_node()), &|| p_line)
        } else if let Some(n) = p.as_ensure_node() {
            // The `ensure` node starts at its body (the `rescue` node, or
            // the statements), else at the `ensure` keyword.
            let l = match anc.get(1).and_then(|g| g.as_begin_node()) {
                Some(g) => self.rescue_expr_line(&g).unwrap_or(p_line),
                None => p_line,
            };
            body(n.statements().map(|s| s.as_node()), &|| l)
        } else if let Some(n) = p.as_else_node() {
            let stmts = n.statements().map(|s| s.as_node());
            match anc.get(1) {
                Some(g) if g.as_if_node().is_some() => {
                    let g = g.as_if_node().unwrap();
                    body(stmts, &|| if_parent(&g))
                }
                Some(g) if g.as_unless_node().is_some() => {
                    let g = g.as_unless_node().unwrap();
                    body(stmts, &|| {
                        first_stmt_line(g.statements()).unwrap_or_else(|| unless_parent(&g))
                    })
                }
                Some(g) if g.as_case_node().is_some() => {
                    let g = g.as_case_node().unwrap();
                    body(stmts, &|| lin(g.end_keyword_loc().start()))
                }
                Some(g) if g.as_case_match_node().is_some() => {
                    let g = g.as_case_match_node().unwrap();
                    body(stmts, &|| lin(g.end_keyword_loc().start()))
                }
                Some(g) if g.as_begin_node().is_some() => {
                    // The last child of the `rescue` node, which starts at
                    // the body, else at the first `rescue` keyword.
                    let g = g.as_begin_node().unwrap();
                    let l = self.rescue_expr_line(&g).unwrap_or(p_line);
                    body(stmts, &|| l)
                }
                Some(g) => {
                    let l = self.start_line(g);
                    body(stmts, &|| l)
                }
                None => None,
            }
        } else if let Some(n) = p.as_if_node() {
            body(
                n.statements().map(|s| s.as_node()),
                &|| match n.subsequent() {
                    Some(s) => match s.as_else_node() {
                        Some(e) => first_stmt_line(e.statements()).unwrap_or_else(|| if_parent(&n)),
                        None => self.start_line(&s),
                    },
                    None => if_parent(&n),
                },
            )
        } else if let Some(n) = p.as_unless_node() {
            body(n.statements().map(|s| s.as_node()), &|| unless_parent(&n))
        } else if let Some(n) = p.as_while_node() {
            let close = n.end_keyword_loc().map_or(p_line, |c| lin(c.start()));
            body(n.statements().map(|s| s.as_node()), &|| close)
        } else if let Some(n) = p.as_until_node() {
            let close = n.end_keyword_loc().map_or(p_line, |c| lin(c.start()));
            body(n.statements().map(|s| s.as_node()), &|| close)
        } else if let Some(n) = p.as_for_node() {
            let close = lin(n.end_keyword_loc().start());
            body(n.statements().map(|s| s.as_node()), &|| close)
        } else if let Some(n) = p.as_when_node() {
            body(n.statements().map(|s| s.as_node()), &|| p_line)
        } else if let Some(n) = p.as_in_node() {
            body(n.statements().map(|s| s.as_node()), &|| p_line)
        } else if let Some(n) = p.as_class_node() {
            let close = lin(n.end_keyword_loc().start());
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_module_node() {
            let close = lin(n.end_keyword_loc().start());
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_singleton_class_node() {
            let close = lin(n.end_keyword_loc().start());
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_def_node() {
            let close = n.end_keyword_loc().map_or(p_line, |e| lin(e.start()));
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_block_node() {
            let close = lin(n.closing_loc().start());
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_lambda_node() {
            let close = lin(n.closing_loc().start());
            body(n.body(), &|| close)
        } else if let Some(n) = p.as_call_node() {
            let mut args: Vec<Node<'pr>> = n
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            if let Some(b) = n.block().filter(|b| b.as_block_argument_node().is_some()) {
                args.push(b);
            }
            let close = n.closing_loc().map_or(p_line, |c| lin(c.start()));
            Some(self.args_end(&args, ds, de, close))
        } else if let Some(n) = p.as_super_node() {
            let mut args: Vec<Node<'pr>> = n
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            if let Some(b) = n.block().filter(|b| b.as_block_argument_node().is_some()) {
                args.push(b);
            }
            let close = n.rparen_loc().map_or(p_line, |c| lin(c.start()));
            Some(self.args_end(&args, ds, de, close))
        } else if let Some(n) = p.as_array_node() {
            let args: Vec<Node<'pr>> = n.elements().iter().collect();
            let close = n.closing_loc().map_or(p_line, |c| lin(c.start()));
            Some(self.args_end(&args, ds, de, close))
        } else {
            None
        };
        r.unwrap_or(p_line)
    }

    /// Where a `begin`'s `rescue` node starts (its body's first line, else
    /// the first `rescue` keyword's); for a `begin` without `rescue`, its
    /// body's first line.
    fn rescue_expr_line(&self, n: &ruby_prism::BeginNode<'pr>) -> Option<usize> {
        n.statements()
            .and_then(|s| s.body().iter().next())
            .map(|f| self.start_line(&f))
            .or_else(|| n.rescue_clause().map(|r| self.start_line(&r.as_node())))
    }

    /// Pushes `node` unless the generic `visit` already did.
    fn push_once(&mut self, node: Node<'pr>) -> bool {
        let l = node.location();
        let dup = self.stack.last().is_some_and(|t| {
            let tl = t.location();
            tl.start() == l.start()
                && tl.end() == l.end()
                && std::mem::discriminant(t) == std::mem::discriminant(&node)
        });
        if !dup {
            self.stack.push(node);
        }
        !dup
    }

    /// The def among a call's Parser children `args`: the next one's line,
    /// or the parent's (`close`).
    fn args_end(&self, args: &[Node<'pr>], ds: usize, de: usize, close: usize) -> usize {
        let k = args.iter().position(|n| {
            let l = n.location();
            l.start() as usize == ds && l.end() as usize == de
        });
        match k {
            Some(k) if k + 1 < args.len() => self.start_line(&args[k + 1]),
            _ => close,
        }
    }
}

/// `node.children[0]` when it is a Symbol that could name a parameter:
/// `lvar`, `lvasgn`, `sym` and `def` (`super(a)`, `super(a = 1)`,
/// `super(:a)`, `super(def a; end)`).
pub fn first_child_symbol(n: &Node<'_>) -> Option<Vec<u8>> {
    if let Some(l) = n.as_local_variable_read_node() {
        Some(l.name().as_slice().to_vec())
    } else if let Some(l) = n.as_local_variable_write_node() {
        Some(l.name().as_slice().to_vec())
    } else if let Some(s) = n.as_symbol_node() {
        Some(s.unescaped().to_vec())
    } else if let Some(d) = n.as_def_node() {
        d.receiver().is_none().then(|| d.name().as_slice().to_vec())
    } else {
        None
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    // Clauses the default visitor reaches without `visit` (and so without
    // `visit_branch_node_enter`) still belong on the ancestor stack.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.push_once(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.push_once(node.as_node());
        ruby_prism::visit_else_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let pushed = self.push_once(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        let pushed = self.push_once(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.check(node);
        ruby_prism::visit_def_node(self, node);
    }
}
