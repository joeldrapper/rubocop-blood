//! `Style/EmptyElse`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks `if`/`unless` nodes that are neither
//! modifiers nor ternaries (`OnNormalIfUnless`, which includes `elsif`
//! nodes) and `case` nodes (not `case`/`in`):
//!
//! * `empty`/`both`: `node.else? && !node.else_branch`: an `else` keyword
//!   (for an `if` followed by `elsif`, `loc.else` is the `elsif` keyword and
//!   the branch is the `elsif` node, so it never fires there) with an empty
//!   body;
//! * `nil`/`both`: the else branch is a lone `nil` literal (`(nil)` is a
//!   `begin`, not `nil`).
//!
//! `else_branch` is normalized for `unless`: it is the `else` body.
//!
//! The offense is `loc.else`. With `AllowComments`, a node is skipped when
//! `comment_in_else?`: going up from an `elsif` to the chain's root `if`,
//! any comment starting on a line from the root's `loc.else` (its first
//! `elsif` or `else`) through the root's last line
//! (`processed_source.contains_comment?` is line based). The correction
//! removes from the `else` keyword to the `end` of `base_node` (the chain's
//! root `if` for an `elsif`: Parser gives `elsif` and `when` nodes no
//! `loc.end`), unless `comment_in_else?` or `Style/MissingElse` is enabled
//! with `EnforcedStyle` `both` or the node's type (`if` for `unless` and
//! `elsif` too, `case`): the corrector is then empty, so the offense is not
//! correctable.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ElseNode, IfNode, Node, StatementsNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/EmptyElse";

const MSG: &str = "Redundant `else`-clause.";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyElse),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (89), 10 real-world runs (148), default repos x EnforcedStyle empty/nil, AllowComments, nil+AllowComments, Style/MissingElse both/if/case, SafeAutoCorrect false; scratch edge cases (unless/elsif/case-in/ternary/modifier, =begin, comment lines, MissingElse pending/department-disabled), ISO-8859-1/Shift_JIS LF/CRLF; difftest -a/-A rails/mastodon/discourse and spec corpus -A",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyElse;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Empty,
    Nil,
    Both,
}

impl super::NativeCop for EmptyElse {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a style that is not
        // one of `SupportedStyles`: leave that to the bridge.
        let name = match cop_config.get("EnforcedStyle") {
            Some(crate::config::value::Value::Str(s)) => s.clone(),
            v => return Err(format!("unsupported EnforcedStyle {v:?}")),
        };
        let supported = cop_config.strings("SupportedStyles");
        if !supported.contains(&name) {
            return Err(format!("EnforcedStyle {name} is not supported"));
        }
        let style = match name.as_str() {
            "empty" => Style::Empty,
            "nil" => Style::Nil,
            "both" => Style::Both,
            _ => return Err(format!("unsupported EnforcedStyle {name}")),
        };
        let allow_comments = cop_config.get("AllowComments").is_some_and(|v| v.truthy());
        // `missing_else_style`: `config.for_cop('Style/MissingElse')`.
        let missing = config.for_cop_owned("Style/MissingElse");
        let missing_style = if missing.enabled().truthy() {
            match missing.get("EnforcedStyle") {
                None | Some(crate::config::value::Value::Nil) => None,
                Some(crate::config::value::Value::Str(s)) => Some(s.clone()),
                Some(v) => return Err(format!("unsupported MissingElse style {v:?}")),
            }
        } else {
            None
        };
        let forbidden = |ty: &str| {
            missing_style
                .as_deref()
                .is_some_and(|s| s == ty || s == "both")
        };
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            allow_comments,
            forbid_if: forbidden("if"),
            forbid_case: forbidden("case"),
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    style: Style,
    allow_comments: bool,
    /// `autocorrect_forbidden?('if')`.
    forbid_if: bool,
    /// `autocorrect_forbidden?('case')`.
    forbid_case: bool,
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let comment_lines: HashSet<usize> = file
            .parse
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        let mut v = Checker {
            cfg: self,
            index,
            comment_lines,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode, Kind::CaseNode]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_if_node() {
                v.visit_if(&node);
            } else if let Some(node) = n.as_unless_node() {
                v.visit_unless(&node);
            } else if let Some(node) = n.as_case_node() {
                v.visit_case(&node);
            }
        }
        v.offenses
    }
}

/// What Parser's `else_branch` is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Branch {
    Empty,
    Nil,
    Other,
}

fn branch_of(statements: Option<StatementsNode<'_>>) -> Branch {
    let Some(s) = statements else {
        return Branch::Empty;
    };
    let body = s.body();
    match body.len() {
        0 => Branch::Empty,
        1 if body
            .iter()
            .next()
            .is_some_and(|n| n.as_nil_node().is_some()) =>
        {
            Branch::Nil
        }
        _ => Branch::Other,
    }
}

/// One `if`/`unless`/`elsif`/`case` node as the cop sees it.
struct Cond {
    /// `loc.else`.
    else_kw: Option<(usize, usize)>,
    else_branch: Branch,
    /// `node.type == :case`.
    case: bool,
    /// The node `comment_in_else?` looks at (the chain's root for an
    /// `elsif`): its `loc.else` start and its expression's end.
    root_else: Option<usize>,
    root_end: usize,
    /// `base_node(node).loc.end.begin_pos`.
    base_end: usize,
}

fn else_of_subsequent(sub: &Option<Node<'_>>) -> (Option<(usize, usize)>, Branch) {
    match sub {
        None => (None, Branch::Empty),
        Some(n) => {
            if let Some(e) = n.as_else_node() {
                let l = e.else_keyword_loc();
                (
                    Some((l.start() as usize, l.end() as usize)),
                    branch_of(e.statements()),
                )
            } else if let Some(i) = n.as_if_node() {
                let l = i.if_keyword_loc().expect("elsif keyword");
                (Some((l.start() as usize, l.end() as usize)), Branch::Other)
            } else {
                (None, Branch::Empty)
            }
        }
    }
}

fn else_clause(e: Option<ElseNode<'_>>) -> (Option<(usize, usize)>, Branch) {
    match e {
        None => (None, Branch::Empty),
        Some(e) => {
            let l = e.else_keyword_loc();
            (
                Some((l.start() as usize, l.end() as usize)),
                branch_of(e.statements()),
            )
        }
    }
}

struct Checker<'a> {
    cfg: &'a Configured,
    index: &'a crate::source::LineIndex,
    comment_lines: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    /// `comment_in_else?`.
    fn comment_in_else(&self, c: &Cond) -> bool {
        let Some(start) = c.root_else else {
            return false;
        };
        let first = self.index.line_of(start);
        let last = self.index.line_of(c.root_end);
        (first..=last).any(|l| self.comment_lines.contains(&l))
    }

    /// `check`.
    fn check(&mut self, c: Cond) {
        if self.cfg.allow_comments && self.comment_in_else(&c) {
            return;
        }
        let Some((b, e)) = c.else_kw else {
            return;
        };
        let style = self.cfg.style;
        let hit = (matches!(style, Style::Empty | Style::Both) && c.else_branch == Branch::Empty)
            || (matches!(style, Style::Nil | Style::Both) && c.else_branch == Branch::Nil);
        if !hit {
            return;
        }
        let forbidden = if c.case {
            self.cfg.forbid_case
        } else {
            self.cfg.forbid_if
        };
        let edits = if forbidden || self.comment_in_else(&c) {
            None
        } else {
            Some(vec![Edit {
                begin: b,
                end: c.base_end,
                replacement: vec![],
                replacement_json: None,
            }])
        };
        let mut o =
            super::util::offense(COP_NAME, Severity::Convention, MSG.to_string(), b, e, edits);
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }

    /// An `if` that starts a chain (keyword `if`, with an `end`), and every
    /// `elsif` of it.
    fn check_if_chain(&mut self, root: &IfNode<'_>) {
        let Some(end_kw) = root.end_keyword_loc() else {
            return;
        };
        let base_end = end_kw.start() as usize;
        let root_end = root.location().end() as usize;
        let sub = root.subsequent();
        let (else_kw, else_branch) = else_of_subsequent(&sub);
        let root_else = else_kw.map(|(b, _)| b);
        self.check(Cond {
            else_kw,
            else_branch,
            case: false,
            root_else,
            root_end,
            base_end,
        });
        let mut next = sub;
        while let Some(n) = next {
            let Some(elsif) = n.as_if_node() else {
                break;
            };
            let s = elsif.subsequent();
            let (else_kw, else_branch) = else_of_subsequent(&s);
            self.check(Cond {
                else_kw,
                else_branch,
                case: false,
                root_else,
                root_end,
                base_end,
            });
            next = s;
        }
    }
}

impl Checker<'_> {
    fn visit_if(&mut self, node: &IfNode<'_>) {
        // Ternaries have no keyword; `elsif` nodes are checked with their
        // chain's root; modifiers have no `end`.
        if let Some(kw) = node.if_keyword_loc()
            && kw.as_slice() == b"if"
        {
            self.check_if_chain(node);
        }
    }

    fn visit_unless(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        if let Some(end_kw) = node.end_keyword_loc() {
            let (else_kw, else_branch) = else_clause(node.else_clause());
            self.check(Cond {
                else_kw,
                else_branch,
                case: false,
                root_else: else_kw.map(|(b, _)| b),
                root_end: node.location().end() as usize,
                base_end: end_kw.start() as usize,
            });
        }
    }

    fn visit_case(&mut self, node: &ruby_prism::CaseNode<'_>) {
        let (else_kw, else_branch) = else_clause(node.else_clause());
        self.check(Cond {
            else_kw,
            else_branch,
            case: true,
            root_else: else_kw.map(|(b, _)| b),
            root_end: node.location().end() as usize,
            base_end: node.end_keyword_loc().start() as usize,
        });
    }
}
