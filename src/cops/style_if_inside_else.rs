//! `Style/IfInsideElse`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_if` on every Parser `if` node that is
//! neither a ternary nor an `unless`, and flags the `if` keyword of an
//! `else` branch that is a lone `if` (keyword `if`, modifier form
//! included). In Prism terms:
//!
//! * A Parser `if` is an `IfNode` with an `if`/`elsif` keyword (an `elsif`
//!   is an `if` node of its own, so its `else` counts too); `unless` is an
//!   `UnlessNode` and is skipped. The `else` branch is the `ElseNode`'s
//!   single statement (two or more are a `begin`, parentheses a `begin`).
//! * `comments_between_else_and_if?` compares comment starts strictly, so a
//!   comment touching `else` (`else# x`) does not count.
//! * The corrector block runs only when `enabled_lines?` holds, and it skips
//!   (leaving the offense uncorrectable) when the outer `if` lies inside an
//!   ignored node or the nested `if` shares lines with other code; otherwise
//!   it corrects and calls `ignore_node` on the outer `if`.
//! * `range_with_comments(if_branch)` is the branch plus the comments
//!   Parser's `Comment::Associator#associate_by_identity` gives it. Without a
//!   full Parser tree this file reproduces just that question: the branch
//!   (unless it is a `begin`) takes every comment after the condition's last
//!   line and before itself, and a comment on its own last line when no
//!   Parser descendant also ends on that line (a descendant takes it first,
//!   so `foo(1) # c` loses the comment in the correction and `foo do .. end
//!   # c` keeps it). The associator's leading-directive skip (shebang, magic
//!   comment, encoding) is reproduced.
//! * The `then` form is corrected with `IfThenCorrector` (indentation 0).
//! * Sources copied into corrections are the CRLF-normalized buffer text.

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use regex::bytes::Regex;
use ruby_prism::{IfNode, Node, Visit};
use std::sync::LazyLock;

pub const COP_NAME: &str = "Style/IfInsideElse";

const MSG: &str = "Convert `if` nested inside `else` to `elsif`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IfInsideElse),
    notes: "0 diffs: spec corpus, corpus (src/default), autocorrect -a/-A; `range_with_comments` association rebuilt for the nested `if` branch only; upstream quirks kept: a trailing comment a descendant takes is dropped (`foo(1) # c`), `else# c` is not a comment between. Verified: native path for AllowIfModifier true/false; copdiff spec+default+src 225/225; difftest spec, repos and -a/-A 0 diffs; edges (CRLF, binary/Latin-1/Shift_JIS incl. then/modifier forms, multibyte, shebang+magic, heredocs, comments, numblock/itblock/csend bodies, nested/then/modifier/unless/ternary/parenthesized shapes, disable directive) 0 diffs at TargetRubyVersion 2.7/3.3/3.4 for both option values, offenses and -a/-A; fixed corrections copying source via lossy UTF-8 (binary bytes became U+FFFD), now `buffer_bytes`",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct IfInsideElse;

impl super::NativeCop for IfInsideElse {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            allow_if_modifier: cop_config
                .get("AllowIfModifier")
                .is_some_and(crate::config::Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    allow_if_modifier: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments = comments(file);
        let mut v = Checker {
            file,
            source: file.source,
            src: &file.source.raw,
            cfg: self,
            comments,
            ignored: vec![],
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A comment as Parser's lexer gives it (`\r` of CRLF dropped).
struct Comment {
    start: usize,
    end: usize,
    /// Skipped by the associator's `advance_through_directives`.
    skipped: bool,
}

/// `Comment::Associator::MAGIC_COMMENT_RE`.
static MAGIC_RE: LazyLock<Regex> = LazyLock::new(|| {
    let ws = r"[ \t\n\x0B\x0C\r]";
    let names = "(?:frozen_string_literal|warn_indent|warn_past_scope)";
    Regex::new(&format!(
        r"(?m-u)^#{ws}*(?:-\*-{ws}*{names}:.*-\*-|{ws}*{names}:.*)$"
    ))
    .unwrap()
});

/// `Parser::Source::Buffer::ENCODING_RE`.
static ENCODING_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u)[ \t\n\x0B\x0C\r#](?:en)?coding[ \t\n\x0B\x0C\r]*[:=][ \t\n\x0B\x0C\r]*[A-Za-z0-9_-]")
        .unwrap()
});

fn comments(file: &super::FileContext<'_>) -> Vec<Comment> {
    let raw = &file.source.raw;
    let mut out: Vec<Comment> = file
        .parse
        .comments()
        .map(|c| {
            let l = c.location();
            let start = l.start() as usize;
            let mut end = l.end() as usize;
            if end > start && raw[end - 1] == b'\r' && raw.get(end) == Some(&b'\n') {
                end -= 1;
            }
            Comment {
                start,
                end,
                skipped: false,
            }
        })
        .collect();
    // `advance_through_directives`.
    let text = |c: &Comment| -> Vec<u8> {
        let mut t = Vec::new();
        file.source.buffer_bytes(c.start, c.end, &mut t);
        t
    };
    let mut i = 0;
    if i < out.len() && text(&out[i]).starts_with(b"#!") {
        out[i].skipped = true;
        i += 1;
    }
    if i < out.len() && MAGIC_RE.is_match(&text(&out[i])) {
        out[i].skipped = true;
        i += 1;
    }
    if i < out.len() && ENCODING_RE.is_match(&text(&out[i])) {
        out[i].skipped = true;
    }
    out
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    source: &'a SourceFile,
    src: &'a [u8],
    cfg: &'a Configured,
    comments: Vec<Comment>,
    /// `ignore_node`: the ranges of the corrected outer `if`s.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_if(node);
        ruby_prism::visit_if_node(self, node);
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// Parser's view of a branch body: nothing, one node, or a `begin`.
enum Branch<'pr> {
    One(Node<'pr>),
    Begin(usize, usize),
}

fn branch<'pr>(stmts: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Branch<'pr>> {
    let body: Vec<Node<'pr>> = stmts?.body().iter().collect();
    match body.len() {
        0 => None,
        1 => Some(Branch::One(body.into_iter().next().unwrap())),
        _ => Some(Branch::Begin(
            range(&body[0]).0,
            range(body.last().unwrap()).1,
        )),
    }
}

impl Branch<'_> {
    fn range(&self) -> (usize, usize) {
        match self {
            Branch::One(n) => range(n),
            Branch::Begin(b, e) => (*b, *e),
        }
    }
}

/// The nested `if` of `else`, if the branch is one (keyword `if`).
fn nested_if<'pr>(node: &IfNode<'pr>) -> Option<(ruby_prism::ElseNode<'pr>, IfNode<'pr>)> {
    let else_node = node.subsequent()?.as_else_node()?;
    let Branch::One(n) = branch(else_node.statements())? else {
        return None;
    };
    let inner = n.as_if_node()?;
    if inner.if_keyword_loc()?.as_slice() != b"if" {
        return None;
    }
    Some((else_node, inner))
}

fn is_then(node: &IfNode<'_>) -> bool {
    node.then_keyword_loc()
        .is_some_and(|l| l.as_slice() == b"then")
}

fn is_modifier(node: &IfNode<'_>) -> bool {
    node.end_keyword_loc().is_none()
}

impl Checker<'_, '_> {
    fn line(&self, byte: usize) -> usize {
        super::util::line0(self.source, byte)
    }

    /// `Range#source` as bytes (`Buffer#source`: re-encoded to UTF-8 from
    /// a single/multi-byte magic encoding, binary bytes kept, CRLF as LF).
    fn text(&self, b: usize, e: usize) -> Vec<u8> {
        let mut out = Vec::new();
        self.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn on_if(&mut self, node: &IfNode<'_>) {
        // `node.ternary?`; `unless` is an `UnlessNode`.
        let Some(_) = node.if_keyword_loc() else {
            return;
        };
        let Some((else_node, inner)) = nested_if(node) else {
            return;
        };
        let modifier = is_modifier(&inner);
        if self.cfg.allow_if_modifier && modifier {
            return;
        }
        let kw = loc(&inner.if_keyword_loc().unwrap());
        if !modifier {
            let else_end = else_node.else_keyword_loc().end() as usize;
            if self
                .comments
                .iter()
                .any(|c| c.start > else_end && c.start < kw.0)
            {
                return;
            }
        }
        let nr = range(&node.as_node());
        let corrector = if !self.file.enabled_lines(COP_NAME, kw.0, kw.1)
            || self.ignored.iter().any(|&(b, e)| b <= nr.0 && e >= nr.1)
            || self.shares_lines_with_other_code(&inner)
        {
            None
        } else {
            let c = self.autocorrect(&else_node, &inner);
            self.ignored.push(nr);
            c
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: kw.0,
            end: kw.1,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    fn begins_its_line(&self, byte: usize) -> bool {
        super::util::begins_its_line(self.source, byte)
    }

    /// `ends_its_line?`: the rest of the line matches `/\A\s*(#|\z)/`.
    fn ends_its_line(&self, byte: usize) -> bool {
        let stop = self.src[byte..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(self.src.len(), |p| byte + p);
        let rest = &self.src[byte..stop];
        match rest.iter().position(|&b| !super::util::is_space(b)) {
            None => true,
            Some(i) => rest[i] == b'#',
        }
    }

    fn shares_lines_with_other_code(&self, inner: &IfNode<'_>) -> bool {
        if is_then(inner) {
            return false;
        }
        if is_modifier(inner) {
            return !self.begins_its_line(range(&inner.as_node()).0);
        }
        self.moved_ranges(inner)
            .iter()
            .any(|&(b, e)| !self.begins_its_line(b) || !self.ends_its_line(e))
    }

    fn if_condition_range(inner: &IfNode<'_>) -> (usize, usize) {
        (
            inner.if_keyword_loc().unwrap().start() as usize,
            range(&inner.predicate()).1,
        )
    }

    fn end_range(inner: &IfNode<'_>) -> (usize, usize) {
        loc(&inner.end_keyword_loc().unwrap())
    }

    fn moved_ranges(&self, inner: &IfNode<'_>) -> Vec<(usize, usize)> {
        let mut ranges = vec![Self::if_condition_range(inner), Self::end_range(inner)];
        if let Some(b) = branch(inner.statements()) {
            ranges.push(self.range_with_comments(inner, &b));
        }
        ranges
    }

    /// `range_with_comments(if_branch)` for the nested `if`'s branch.
    fn range_with_comments(&self, inner: &IfNode<'_>, b: &Branch<'_>) -> (usize, usize) {
        let Branch::One(n) = b else {
            // A `begin` never takes leading comments, and its last child
            // takes a decorating one first.
            return b.range();
        };
        let (mut start, mut end) = range(n);
        let live = || self.comments.iter().filter(|c| !c.skipped);
        if n.as_parentheses_node().is_none() {
            let cond_end = range(&inner.predicate()).1;
            let cond_line = self.line(cond_end);
            if let Some(c) = live()
                .find(|c| c.start >= cond_end && self.line(c.start) > cond_line && c.end <= start)
            {
                start = c.start;
            }
        }
        let last_line = self.line(end);
        if let Some(c) = live().find(|c| c.start >= end)
            && self.line(c.start) == last_line
            && !self.descendant_ends_on(n, last_line)
        {
            end = c.end;
        }
        (start, end)
    }

    /// Whether a Parser descendant of `root` ends on `line` (or, for a
    /// heredoc, starts after it), so that it, not `root`, takes a comment
    /// decorating that line.
    fn descendant_ends_on(&self, root: &Node<'_>, line: usize) -> bool {
        let mut ends: Vec<usize> = vec![];
        if root_has_late_child(root) {
            return true;
        }
        extra_ends(root, &mut ends);
        let mut w = Ends {
            ends: &mut ends,
            skip_first: false,
        };
        root_children(root, &mut w);
        ends.iter().any(|&e| self.line(e) == line)
    }

    fn autocorrect(
        &self,
        else_node: &ruby_prism::ElseNode<'_>,
        inner: &IfNode<'_>,
    ) -> Option<Corrector> {
        let mut c = Corrector::new(self.src.len());
        let else_kw = loc(&else_node.else_keyword_loc());
        if is_then(inner) {
            let (b, e) = range(&inner.as_node());
            c.replace(b, e, self.then_replacement(inner, None)).ok()?;
            return Some(c);
        }
        let cond = range(&inner.predicate());
        let mut elsif = b"elsif ".to_vec();
        elsif.extend(self.text(cond.0, cond.1));
        if is_modifier(inner) {
            c.replace(else_kw.0, else_kw.1, elsif).ok()?;
            let body_end = branch(inner.statements())?.range().1;
            c.remove(body_end, cond.1).ok()?;
            return Some(c);
        }
        c.replace(else_kw.0, else_kw.1, elsif).ok()?;
        let icr = Self::if_condition_range(inner);
        if let Some(b) = branch(inner.statements()) {
            let rwc = self.range_with_comments(inner, &b);
            c.replace(icr.0, icr.1, self.text(rwc.0, rwc.1)).ok()?;
            let e = super::util::whole_lines_removal(self.src, rwc.0, rwc.1);
            c.remove(e.begin, e.end).ok()?;
        } else {
            let e = super::util::whole_lines_removal(self.src, icr.0, icr.1);
            c.remove(e.begin, e.end).ok()?;
        }
        c.remove(cond.0, cond.1).ok()?;
        let er = Self::end_range(inner);
        let e = super::util::whole_lines_removal(self.src, er.0, er.1);
        c.remove(e.begin, e.end).ok()?;
        Some(c)
    }

    /// `IfThenCorrector#replacement` with `indentation: 0`.
    fn then_replacement(&self, node: &IfNode<'_>, indentation: Option<&str>) -> Vec<u8> {
        let start = range(&node.as_node()).0;
        let own;
        let ind = match indentation {
            Some(i) => i,
            None => {
                own = " ".repeat(super::util::column(self.source, start));
                &own
            }
        };
        let kw = node.if_keyword_loc().unwrap();
        let elsif = kw.as_slice() == b"elsif";
        let if_src = match branch(node.statements()) {
            Some(b) => {
                let (s, e) = b.range();
                self.text(s, e)
            }
            None => b"nil".to_vec(),
        };
        let cond = range(&node.predicate());
        let mut out = Vec::new();
        if elsif {
            out.extend_from_slice(ind.as_bytes());
        }
        out.extend_from_slice(kw.as_slice());
        out.push(b' ');
        out.extend(self.text(cond.0, cond.1));
        out.push(b'\n');
        out.extend_from_slice(ind.as_bytes());
        out.extend(if_src);
        out.push(b'\n');
        match node.subsequent() {
            None => out.extend_from_slice(b"end"),
            Some(s) => {
                if let Some(elsif_node) = s.as_if_node() {
                    out.extend(self.then_replacement(&elsif_node, Some(ind)));
                } else if let Some(e) = s.as_else_node() {
                    match branch(e.statements()) {
                        None => out.extend_from_slice(b"end"),
                        Some(b) => {
                            let (s, e) = b.range();
                            out.extend_from_slice(format!("{ind}else\n{ind}").as_bytes());
                            out.extend(self.text(s, e));
                            out.extend_from_slice(format!("\n{ind}end").as_bytes());
                        }
                    }
                }
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------
// Parser descendants' ends, from Prism.

/// Children a Parser node has that start after a comment on the root's
/// line, or end on its last line, when Prism has no node for them: the
/// per-line `str` parts of a multi-line string or heredoc, the `str` of an
/// `xstr`, the `regopt` of a regexp.
fn root_has_late_child(root: &Node<'_>) -> bool {
    if root.as_regular_expression_node().is_some()
        || root.as_interpolated_regular_expression_node().is_some()
        || root.as_match_last_line_node().is_some()
        || root.as_interpolated_match_last_line_node().is_some()
    {
        return true;
    }
    // An interpolated heredoc's parts follow the comment on its opener's
    // line, so the first one takes it as a leading comment.
    if let Some(s) = root.as_interpolated_string_node()
        && s.opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"))
    {
        return s.parts().iter().next().is_some();
    }
    if let Some(s) = root.as_interpolated_x_string_node()
        && s.opening_loc().as_slice().starts_with(b"<<")
    {
        return s.parts().iter().next().is_some();
    }
    if let Some(x) = root.as_x_string_node() {
        return !x.content_loc().as_slice().is_empty();
    }
    if let Some(s) = root.as_string_node() {
        return pieces(s.content_loc().as_slice()) >= 2;
    }
    if let Some(s) = root.as_symbol_node() {
        return pieces(s.content_loc().as_slice()) >= 2;
    }
    false
}

/// The number of per-line parts Parser's lexer makes of a string's content.
fn pieces(content: &[u8]) -> usize {
    let newlines = content.iter().filter(|&&b| b == b'\n').count();
    newlines + usize::from(!content.is_empty() && !content.ends_with(b"\n"))
}

/// Ends of Parser nodes inside `node` that Prism folds into it: the `send`
/// under a `block`, the `lambda` of `->`.
fn extra_ends(node: &Node<'_>, ends: &mut Vec<usize>) {
    if let Some(call) = node.as_call_node()
        && call.block().is_some_and(|b| b.as_block_node().is_some())
    {
        ends.push(super::util::send_range(&call).1);
    } else if let Some(l) = node.as_lambda_node() {
        ends.push(l.operator_loc().end() as usize);
    } else if let Some(s) = node.as_super_node()
        && s.block().is_some_and(|b| b.as_block_node().is_some())
    {
        let mut e = s.keyword_loc().end() as usize;
        if let Some(a) = s.arguments() {
            e = e.max(a.location().end() as usize);
        }
        if let Some(r) = s.rparen_loc() {
            e = e.max(r.end() as usize);
        }
        ends.push(e);
    } else if let Some(s) = node.as_forwarding_super_node()
        && s.block().is_some()
    {
        ends.push(s.location().start() as usize + 5);
    }
}

/// Visits the children of the root (not the root itself).
fn root_children(root: &Node<'_>, w: &mut Ends<'_>) {
    w.skip_first = true;
    w.visit(root);
}

struct Ends<'e> {
    ends: &'e mut Vec<usize>,
    /// The next node entered is the root, which is not counted.
    skip_first: bool,
}

/// Prism nodes that are not Parser nodes (or whose range is not their
/// Parser node's): their children are counted, they are not.
fn transparent(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::ElseNode { .. }
            | Node::EnsureNode { .. }
            | Node::RescueNode { .. }
            | Node::NumberedParametersNode { .. }
            | Node::ItParametersNode { .. }
    ) || node
        .as_begin_node()
        .is_some_and(|b| b.begin_keyword_loc().is_none())
}

/// Parser's range end of an `elsif` node (`condition_map` without `end`).
fn elsif_end(node: &IfNode<'_>) -> usize {
    if let Some(s) = node.subsequent() {
        if let Some(y) = s.as_if_node() {
            return elsif_end(&y);
        }
        if let Some(e) = s.as_else_node() {
            return match branch(e.statements()) {
                Some(b) => b.range().1,
                None => e.else_keyword_loc().end() as usize,
            };
        }
    }
    if let Some(b) = branch(node.statements()) {
        return b.range().1;
    }
    if let Some(t) = node.then_keyword_loc() {
        return t.end() as usize;
    }
    range(&node.predicate()).1
}

impl Ends<'_> {
    fn count(&mut self, node: &Node<'_>) {
        if std::mem::take(&mut self.skip_first) || transparent(node) {
            return;
        }
        if let Some(i) = node.as_if_node()
            && i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
        {
            self.ends.push(elsif_end(&i));
        } else {
            self.ends.push(range(node).1);
        }
        extra_ends(node, self.ends);
    }
}

impl<'pr> Visit<'pr> for Ends<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.count(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.count(&node);
    }
}
