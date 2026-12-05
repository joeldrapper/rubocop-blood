//! `Style/MultilineTernaryOperator`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` for every Parser `if` node and
//! flags a ternary (Prism: an `IfNode` without `if_keyword_loc`) that spans
//! more than one line and whose source differs from its replacement. The
//! replacement is `cond ? a : b` when the ternary's Parser parent is a
//! `return`/`break`/`next`/`send`/`csend`/`super`/`yield` (a `send` only
//! when it is not an assignment method; a `csend` setter like `a&.b = x ?
//! y : z` still counts, as upstream checks `send_type?`) or an
//! unparenthesized `defined?`; otherwise it is an `if`/`else`/`end`
//! block. The message follows the same choice.
//!
//! The corrector block skips a ternary inside one whose block already ran
//! (`ignore_node`/`part_of_ignored_node?`: range containment; the block
//! runs only on enabled lines), leaving that offense uncorrectable. It
//! replaces the node and, when the node has a Parser parent, inserts before
//! the parent the comments of the lines from the ternary's first line up to
//! (not including) its else branch's line, one per line (`CommentsHelp`).
//!
//! Parser-vs-Prism mapping of the parent ([`Walker::parser_parent`]):
//!
//! * Prism's `StatementsNode`, `ArgumentsNode` and `ElseNode` are not Parser
//!   nodes. Two or more statements make an implicit `begin` (from the first
//!   statement to the last), except in parentheses, interpolation and a
//!   plain `begin ... end`, whose node holds them directly. A single
//!   top-level statement has no parent.
//! * A single statement of a block body has the `block` (the call with its
//!   block) as parent; of a `begin` with `rescue`/`ensure`, or of a rescue
//!   `else`, the `rescue`/`ensure` node, which starts at the protected body
//!   (or at the `rescue`/`ensure` keyword when there is none).
//! * Arguments belong to the call (`CallNode`, whose Parser `send` ends
//!   before a literal block; an index op-assignment's `recv[args]` send),
//!   `super`, `yield`, `return`, `break` and `next`.
//! * `not x` is a `send` of `!` on the ternary; the rescue expression of a
//!   modifier `rescue` belongs to a `resbody` starting at the keyword.

use super::util::{line0, send_range};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, IfNode, Node, Visit};

pub const COP_NAME: &str = "Style/MultilineTernaryOperator";

pub const COP: super::Cop = super::Cop {
    native: Some(&MultilineTernaryOperator),
    status: super::Status::Verified,
    notes: "Verified 0 diffs: copdiff spec corpus + 5 default repos + Ruby 2.7/3.4, parser_prism, Safe/SafeAutoCorrect/AutoCorrect false variants; acdiff -a/-A spec + rails/mastodon/sinatra + variants; edge files (CRLF, BOM, multibyte, tabs, heredocs, comments, &., _1/it blocks, every parent kind, directives)",
};

const MSG_IF: &str = "Avoid multi-line ternary operators, use `if` or `unless` instead.";
const MSG_SINGLE_LINE: &str = "Avoid multi-line ternary operators, use single-line instead.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct MultilineTernaryOperator;

impl super::NativeCop for MultilineTernaryOperator {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner. `Offense#correction_safe` is
        // `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let mut comments: Vec<(usize, String)> = file
            .parse
            .comments()
            .map(|c| {
                let loc = c.location();
                let (b, mut e) = (loc.start() as usize, loc.end() as usize);
                // Prism keeps the CR of a CRLF in a `#` comment; Parser reads
                // the buffer with CRLF turned into LF.
                if e > b && src.raw[e - 1] == b'\r' && src.raw.get(e) == Some(&b'\n') {
                    e -= 1;
                }
                (line0(src, b), src.text(b, e).into_owned())
            })
            .collect();
        // `comment_index`: the last comment of each line wins.
        comments.dedup_by(|later, earlier| {
            if later.0 == earlier.0 {
                std::mem::swap(later, earlier);
                true
            } else {
                false
            }
        });
        let mut w = Walker {
            file,
            stack: vec![],
            ignored: vec![],
            comments,
            out: vec![],
        };
        w.visit(&file.parse.node());
        for o in &mut w.out {
            o.correction_safe = self.safe;
        }
        w.out
    }
}

/// What upstream's `enforce_single_line_ternary_operator?` sees of the
/// Parser parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParentKind {
    /// `return`, `break`, `next`, `super`, `yield`, a `csend`, or a `send`
    /// that is not an assignment method.
    SingleLine,
    /// `defined?`, parenthesized or not.
    Defined { parenthesized: bool },
    /// Anything else.
    Other,
}

/// A Parser parent: its kind and expression range.
#[derive(Debug, Clone, Copy)]
struct Parent {
    kind: ParentKind,
    begin: usize,
    end: usize,
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    /// Prism ancestors of the node being visited, the node included.
    stack: Vec<Node<'pr>>,
    /// Ranges of `ignore_node`d ternaries.
    ignored: Vec<(usize, usize)>,
    /// `(0-based line, source)` of each line's comment.
    comments: Vec<(usize, String)>,
    out: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// `MethodIdentifierPredicates#assignment_method?`.
fn assignment_method(name: &[u8]) -> bool {
    !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<") && name.ends_with(b"=")
}

/// The kind of a call's Parser `send`/`csend`.
fn call_kind(call: &CallNode<'_>) -> ParentKind {
    // `use_assignment_method?` asks `send_type?`: a `csend` setter is not
    // one.
    if !call.is_safe_navigation() && assignment_method(call.name().as_slice()) {
        ParentKind::Other
    } else {
        ParentKind::SingleLine
    }
}

/// End of a Parser `super` (without a literal block, which Parser wraps
/// around it).
fn super_end(s: &ruby_prism::SuperNode<'_>) -> usize {
    if let Some(r) = s.rparen_loc() {
        return r.end() as usize;
    }
    let mut end = s.keyword_loc().end() as usize;
    if let Some(a) = s.arguments() {
        end = end.max(a.location().end() as usize);
    }
    if let Some(b) = s.block()
        && b.as_block_argument_node().is_some()
    {
        end = end.max(b.location().end() as usize);
    }
    end
}

/// End of an `elsif`'s Parser `if` (which has no `end` of its own).
fn elsif_end(node: &IfNode<'_>) -> usize {
    match node.subsequent() {
        Some(sub) => {
            if let Some(e) = sub.as_else_node() {
                match e.statements().and_then(|s| s.body().iter().last()) {
                    Some(last) => range(&last).1,
                    None => e.else_keyword_loc().end() as usize,
                }
            } else if let Some(i) = sub.as_if_node() {
                elsif_end(&i)
            } else {
                range(&sub).1
            }
        }
        None => match node.statements().and_then(|s| s.body().iter().last()) {
            Some(last) => range(&last).1,
            None => match node.then_keyword_loc() {
                Some(t) => t.end() as usize,
                None => range(&node.predicate()).1,
            },
        },
    }
}

/// Start of a `begin`'s Parser `rescue`/`ensure` node: its protected body,
/// else its `rescue`, else its `ensure` keyword.
fn protected_begin(b: &ruby_prism::BeginNode<'_>) -> usize {
    if let Some(first) = b.statements().and_then(|s| s.body().iter().next()) {
        return range(&first).0;
    }
    if let Some(r) = b.rescue_clause() {
        return r.location().start() as usize;
    }
    match b.ensure_clause() {
        Some(e) => e.ensure_keyword_loc().start() as usize,
        None => b.location().start() as usize,
    }
}

/// The range of the Parser node a keyword-led Prism node stands for.
fn owner_range(owner: &Node<'_>) -> (usize, usize) {
    if let Some(i) = owner.as_if_node()
        && i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
    {
        return (range(owner).0, elsif_end(&i));
    }
    range(owner)
}

impl<'pr> Walker<'_, '_, 'pr> {
    /// The Parser parent of the node on top of the stack, `None` at the
    /// root.
    fn parser_parent(&self) -> Option<Parent> {
        let n = self.stack.len();
        let node = self.stack.last()?;
        let (node_begin, node_end) = range(node);
        let p = self.stack.get(n.checked_sub(2)?)?;
        let at = |i: usize| -> Option<&Node<'pr>> { self.stack.get(n.checked_sub(i)?) };
        let other = |(begin, end): (usize, usize)| {
            Some(Parent {
                kind: ParentKind::Other,
                begin,
                end,
            })
        };
        if let Some(s) = p.as_statements_node() {
            let body: Vec<Node<'pr>> = s.body().iter().collect();
            let owner = at(3)?;
            let several = body.len() > 1;
            let implicit = (range(body.first()?).0, range(body.last()?).1);
            if owner.as_program_node().is_some() {
                return if several { other(implicit) } else { None };
            }
            if owner.as_parentheses_node().is_some()
                || owner.as_embedded_statements_node().is_some()
            {
                return other(range(owner));
            }
            if let Some(b) = owner.as_begin_node() {
                if b.rescue_clause().is_none() && b.ensure_clause().is_none() {
                    return other(range(owner));
                }
                return other(implicit);
            }
            if several {
                return other(implicit);
            }
            if owner.as_else_node().is_some() {
                let else_owner = at(4)?;
                if let Some(b) = else_owner.as_begin_node() {
                    // The rescue `else`: the `rescue` node ends with it.
                    return other((protected_begin(&b), node_end));
                }
                return other(owner_range(else_owner));
            }
            if owner.as_ensure_node().is_some() {
                let b = at(4)?.as_begin_node()?;
                return other((protected_begin(&b), node_end));
            }
            if owner.as_block_node().is_some() {
                // Parser's `block` is the call with its block.
                return other(range(at(4)?));
            }
            if owner.as_rescue_node().is_some()
                || owner.as_when_node().is_some()
                || owner.as_in_node().is_some()
            {
                // Clause nodes end with their body.
                return other((range(owner).0, node_end));
            }
            return other(owner_range(owner));
        }
        if p.as_arguments_node().is_some() {
            let owner = at(3)?;
            let single = |begin, end| {
                Some(Parent {
                    kind: ParentKind::SingleLine,
                    begin,
                    end,
                })
            };
            if let Some(c) = owner.as_call_node() {
                let (b, e) = send_range(&c);
                return Some(Parent {
                    kind: call_kind(&c),
                    begin: b,
                    end: e,
                });
            }
            if let Some(s) = owner.as_super_node() {
                return single(range(owner).0, super_end(&s));
            }
            if owner.as_yield_node().is_some()
                || owner.as_return_node().is_some()
                || owner.as_break_node().is_some()
                || owner.as_next_node().is_some()
            {
                let (b, e) = range(owner);
                return single(b, e);
            }
            // `recv[args] op= value`: the `[]` send inside the op-assignment.
            let start = range(owner).0;
            if let Some(i) = owner.as_index_operator_write_node() {
                return single(start, i.closing_loc().end() as usize);
            }
            if let Some(i) = owner.as_index_or_write_node() {
                return single(start, i.closing_loc().end() as usize);
            }
            if let Some(i) = owner.as_index_and_write_node() {
                return single(start, i.closing_loc().end() as usize);
            }
            if let Some(i) = owner.as_index_target_node() {
                // A `[]=` send in a multiple assignment.
                return other((start, i.closing_loc().end() as usize));
            }
            return other(range(owner));
        }
        if let Some(c) = p.as_call_node() {
            // `not x`: a `send` of `!` with the ternary as receiver.
            let (b, e) = send_range(&c);
            return Some(Parent {
                kind: call_kind(&c),
                begin: b,
                end: e,
            });
        }
        if let Some(d) = p.as_defined_node() {
            let (b, e) = range(p);
            return Some(Parent {
                kind: ParentKind::Defined {
                    parenthesized: d.lparen_loc().is_some(),
                },
                begin: b,
                end: e,
            });
        }
        // A pattern guard (`in pat if cond`): Prism's `IfNode`/`UnlessNode`
        // around the pattern is Parser's `if_guard`/`unless_guard`, led by
        // the keyword.
        let guard_kw = p
            .as_if_node()
            .and_then(|i| i.if_keyword_loc())
            .or_else(|| p.as_unless_node().map(|u| u.unless_keyword_loc()));
        if let Some(kw) = guard_kw
            && let Some(i) = at(3).and_then(|o| o.as_in_node())
            && range(&i.pattern()) == range(p)
        {
            return other((kw.start() as usize, node_end));
        }
        if let Some(r) = p.as_rescue_modifier_node()
            && range(&r.rescue_expression()).0 == node_begin
        {
            // The rescue expression sits in a `resbody` led by the keyword.
            return other((r.keyword_loc().start() as usize, node_end));
        }
        other(range(p))
    }

    fn on_if(&mut self, node: &IfNode<'pr>) {
        // `ternary?`
        if node.if_keyword_loc().is_some() {
            return;
        }
        let cond = node.predicate();
        let Some(if_branch) = node.statements().and_then(|s| s.body().iter().next()) else {
            return;
        };
        let Some(else_branch) = node
            .subsequent()
            .and_then(|s| s.as_else_node())
            .and_then(|e| e.statements())
            .and_then(|s| s.body().iter().next())
        else {
            return;
        };
        let src = self.file.source;
        let (begin, end) = range(&node.as_node());
        // `multiline?`
        if line0(src, begin) == line0(src, end) {
            return;
        }
        let text = |n: &Node<'_>| {
            let (b, e) = range(n);
            src.text(b, e).into_owned()
        };
        let parent = self.parser_parent();
        let single_line = match parent.map(|p| p.kind) {
            None => false,
            Some(ParentKind::Defined { parenthesized }) => !parenthesized,
            Some(ParentKind::SingleLine) => true,
            Some(ParentKind::Other) => false,
        };
        let (c, a, b) = (text(&cond), text(&if_branch), text(&else_branch));
        let replacement = if single_line {
            format!("{c} ? {a} : {b}")
        } else {
            format!("if {c}\n  {a}\nelse\n  {b}\nend")
        };
        if src.text(begin, end) == replacement {
            return;
        }
        let message = if single_line { MSG_SINGLE_LINE } else { MSG_IF };
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            ..Default::default()
        };
        // The corrector block runs only on enabled lines.
        if self.file.enabled_lines(COP_NAME, begin, end) && !self.part_of_ignored_node(begin, end) {
            let mut corrector = Corrector::new(src.raw.len());
            let ok = corrector.replace(begin, end, replacement).is_ok();
            if let Some(p) = parent {
                let from = line0(src, begin);
                let to = line0(src, range(&else_branch).0);
                let comments: String = self
                    .comments
                    .iter()
                    .filter(|(l, _)| (from..to).contains(l))
                    .map(|(_, s)| format!("{s}\n"))
                    .collect();
                let _ = corrector.insert_before(p.begin, p.end, comments);
            }
            self.ignored.push((begin, end));
            if ok && !corrector.is_empty() {
                offense.correctable = true;
                offense.corrector = Some(corrector);
            }
        }
        self.out.push(offense);
    }

    /// `IgnoredNode#part_of_ignored_node?`
    fn part_of_ignored_node(&self, begin: usize, end: usize) -> bool {
        self.ignored.iter().any(|&(b, e)| b <= begin && e >= end)
    }

    /// Pushes a node reached through a typed child visit (which skips
    /// `visit_branch_node_enter`); `false` when the generic visit already
    /// pushed it.
    fn enter(&mut self, node: Node<'pr>) -> bool {
        if let Some(top) = self.stack.last()
            && std::mem::discriminant(top) == std::mem::discriminant(&node)
            && range(top) == range(&node)
        {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn leave(&mut self, pushed: bool) {
        if pushed {
            self.stack.pop();
        }
    }
}

macro_rules! typed_visit {
    ($name:ident, $default:ident, $ty:ident) => {
        fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
            let pushed = self.enter(node.as_node());
            ruby_prism::$default(self, node);
            self.leave(pushed);
        }
    };
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_if(node);
        ruby_prism::visit_if_node(self, node);
    }

    typed_visit!(visit_statements_node, visit_statements_node, StatementsNode);
    typed_visit!(visit_arguments_node, visit_arguments_node, ArgumentsNode);
    typed_visit!(visit_else_node, visit_else_node, ElseNode);
    typed_visit!(visit_block_node, visit_block_node, BlockNode);
    typed_visit!(visit_ensure_node, visit_ensure_node, EnsureNode);
    typed_visit!(visit_rescue_node, visit_rescue_node, RescueNode);
    typed_visit!(
        visit_block_argument_node,
        visit_block_argument_node,
        BlockArgumentNode
    );
    typed_visit!(visit_parameters_node, visit_parameters_node, ParametersNode);
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, message, correctable) per offense, and the source
    /// with each offense's correction applied on its own, in order.
    fn run(src: &str) -> (Vec<(String, &'static str, bool)>, Vec<String>) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-multiline-ternary-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = MultilineTernaryOperator
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let _ = std::fs::remove_dir_all(&dir);
        let summary = offenses
            .iter()
            .map(|o| {
                let msg = if o.message == MSG_IF {
                    MSG_IF
                } else {
                    MSG_SINGLE_LINE
                };
                (src[o.begin..o.end].to_string(), msg, o.correctable)
            })
            .collect();
        let corrected = offenses
            .iter()
            .filter_map(|o| o.corrector.as_ref())
            .map(|c| String::from_utf8(c.rewrite(src.as_bytes())).unwrap())
            .collect();
        (summary, corrected)
    }

    #[test]
    fn assignment_becomes_if_and_keeps_comments() {
        let (offs, fixed) = run("a = cond ? # c1\n  b : # c2\n  c # c3\n");
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].1, MSG_IF);
        assert_eq!(
            fixed,
            ["# c1\n# c2\na = if cond\n  b\nelse\n  c\nend # c3\n"]
        );
    }

    #[test]
    fn single_line_parents() {
        for src in [
            "foo(cond ?\n  b : c)\n",
            "return cond ?\n  b : c\n",
            "x&.y = cond ?\n  b : c\n",
            "defined? cond ?\n  b : c\n",
            "not cond ?\n  b : c\n",
            "x[cond ?\n  b : c] += 1\n",
        ] {
            let (offs, _) = run(src);
            assert_eq!(offs.len(), 1, "{src:?}");
            assert_eq!(offs[0].1, MSG_SINGLE_LINE, "{src:?}");
        }
        for src in [
            "x.y = cond ?\n  b : c\n",
            "x[1] = cond ?\n  b : c\n",
            "defined?(cond ?\n  b : c)\n",
            "foo((cond ?\n  b : c))\n",
            "cond ?\n  b : c\n",
        ] {
            let (offs, _) = run(src);
            assert_eq!(offs.len(), 1, "{src:?}");
            assert_eq!(offs[0].1, MSG_IF, "{src:?}");
        }
    }

    #[test]
    fn unchanged_source_is_no_offense() {
        let (offs, _) = run("foo(cond ? bar(\n  1) : 2)\n");
        assert!(offs.is_empty());
    }

    #[test]
    fn nested_ternary_is_left_to_the_next_pass() {
        let (offs, _) = run("z = a ? b ? # n\n  c : d : e\n");
        assert_eq!(offs.len(), 2);
        assert!(offs[0].2);
        assert!(!offs[1].2);
    }

    #[test]
    fn comments_go_before_the_block_call() {
        let (_, fixed) = run("foo cond ? # x\n  b : c do\n  1\nend\n");
        assert_eq!(fixed, ["# x\nfoo cond ? b : c do\n  1\nend\n"]);
    }
}
