//! `Style/SoleNestedConditional`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports an `if`/`unless` whose body is a sole
//! `if`/`unless` (no `else`, not a ternary) at the inner keyword, but only
//! when its own correction, applied to the file, still parses
//! (`ReparsedEquivalence#correction_parses?`; a `Parser::ClobberingError`
//! also suppresses the offense). So the port builds the exact correction
//! with [`Corrector`] (the same tree and clobbering as upstream's) and
//! reparses the result with Prism.
//!
//! The corrector block has a side effect: it `ignore_node`s the inner `if`,
//! so an offense whose outer `if` was ignored gets no correction. Upstream
//! does not run the block for an offense a directive disables, so such an
//! offense ignores nothing ([`super::FileContext::enabled_lines`]).
//!
//! Parser node shapes this relies on:
//!
//! * `if`, `unless`, modifiers, ternaries and `elsif` are all `if` nodes;
//!   Prism's `IfNode` (ternary: no keyword; `elsif`: keyword `elsif`) and
//!   `UnlessNode`. A body of several statements is a `begin`, so only a
//!   one-statement `StatementsNode` can be an `if`.
//! * `call_type?` is `send`/`csend`: a Prism `CallNode` without a literal
//!   block (with one it is a `block`, whose `send_node` is the call). A
//!   `&blk` argument (`BlockArgumentNode`) is one of the call's arguments.
//!   `parenthesized?` means the call's closing token is `)` (`foo[1]` is
//!   not parenthesized).
//! * `assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn op_asgn
//!   or_asgn and_asgn`, i.e. Prism's `*WriteNode`s, `*OperatorWriteNode`s,
//!   `*OrWriteNode`s, `*AndWriteNode`s, `MultiWriteNode`, and (as
//!   descendants) the variable and constant `*TargetNode`s of multiple
//!   assignment, `rescue => e` and `for`. Pattern captures (`match_var`)
//!   and named regexp captures (`match_with_lvasgn`) are not assignments.
//! * `assigned_variables` stringifies each assignment's first child: a
//!   variable name, `""` for a constant without scope, or the S-expression
//!   of a node (`(lvasgn :x)` for `x += 1`).
//! * Comments moved by the correction are the ones Parser's
//!   `Comment::Associator` gives the inner `if` as leading comments: those
//!   between the outer condition and the inner `if`, except one on the
//!   condition's last line (which decorates the condition) and the leading
//!   shebang/magic/encoding comments the associator skips.

use super::nodes::{Kind, NodeIndex};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/SoleNestedConditional";

#[allow(clippy::needless_update)]
pub const COP: super::Cop = super::Cop {
    native: Some(&SoleNestedConditional),
    status: super::Status::Verified,
    notes: "0 diffs (offenses, -a, -A), 2026-12-05: copdiff spec corpus + 10 repo variants (577), repo + spec-suite difftests, -a/-A on repos + mini corpus; AllowModifier true/false/truthy, Ruby 2.7/3.4, both parser engines; edge files (comments, and/or/not, assignments in conditions, unless, &., numbered/it blocks, heredocs, line continuations, CRLF, Shift_JIS/ISO-8859-1/EUC-JP/Windows-31J/CP1252/binary). Fixed: transcoded files (reparse of the UTF-8 correction; UTF-8 replacement text)",
    ..super::Cop::BRIDGE
};

pub struct SoleNestedConditional;

#[derive(Clone, Copy, Default)]
pub struct Options {
    pub allow_modifier: bool,
    /// The file is parsed with the Parser gem (`ParserEngine:
    /// parser_whitequark`, the default below Ruby 3.3), whose lexer
    /// accepts an indented `=begin`.
    pub parser_gem: bool,
}

impl super::NativeCop for SoleNestedConditional {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['AllowModifier']` is tested for truthiness.
        let allow_modifier = cop_config.get("AllowModifier").is_some_and(|v| v.truthy());
        Ok(Box::new(Options {
            allow_modifier,
            parser_gem: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Options {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enabled = |b, e| file.enabled_lines(COP_NAME, b, e);
        let enc = file.source.encoding();
        // Upstream's corrector works on the buffer's UTF-8 text, which still
        // carries the magic comment, so the reparse re-decodes it. Only for
        // encodings we transcode exactly: others (Big5, ...) keep their raw
        // bytes rather than a lossy decoding.
        let reencode = (enc.transcodes() && !file.source.raw.is_ascii()).then_some(file.source);
        check(
            &file.source.raw,
            file.parse,
            file.nodes(),
            *self,
            &enabled,
            reencode,
        )
    }
}

/// The offenses of one file; `enabled` is `Base#enabled_lines?` for an
/// offense range (whether upstream runs its corrector block). `reencode` is
/// the file when its magic comment names an encoding Parser transcodes
/// (`None` for UTF-8, binary and ASCII-only files).
pub fn check(
    src: &[u8],
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &NodeIndex<'_>,
    opts: Options,
    enabled: &dyn Fn(usize, usize) -> bool,
    reencode: Option<&crate::source::SourceFile>,
) -> Vec<Offense> {
    let mut v = Checker {
        src,
        reencode,
        enabled,
        line_starts: line_starts(src),
        comments: comments(src, parse),
        opts,
        ignored: HashSet::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::IfNode, Kind::UnlessNode]) {
        // The old walk looked at nodes in `visit_branch_node_enter`.
        if nodes.entered(id)
            && let Some(c) = Cond::of(nodes.node(id))
        {
            v.on_if(&c);
        }
    }
    v.offenses
}

type Range = (usize, usize);

fn loc(l: &ruby_prism::Location<'_>) -> Range {
    (l.start() as usize, l.end() as usize)
}

fn nloc(n: &Node<'_>) -> Range {
    loc(&n.location())
}

fn line_starts(src: &[u8]) -> Vec<usize> {
    let mut v = vec![0];
    v.extend(
        src.iter()
            .enumerate()
            .filter(|(_, b)| **b == b'\n')
            .map(|(i, _)| i + 1),
    );
    v
}

/// The comments the associator can hand out, as Parser lists them
/// (`#` comments without a CRLF's CR), minus the leading shebang, magic
/// and encoding comments `advance_through_directives` skips.
fn comments(src: &[u8], parse: &ruby_prism::ParseResult<'_>) -> Vec<Range> {
    let mut list: Vec<Range> = parse
        .comments()
        .map(|c| {
            let (b, mut e) = loc(&c.location());
            if c.type_() == ruby_prism::CommentType::InlineComment
                && e > b
                && src[e - 1] == b'\r'
                && src.get(e) == Some(&b'\n')
            {
                e -= 1;
            }
            (b, e)
        })
        .collect();
    static MAGIC: crate::config::regex::Lazy = crate::config::regex::Lazy::new(
        r"^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$",
    );
    static ENCODING: crate::config::regex::Lazy =
        crate::config::regex::Lazy::new(r"[\s#](en)?coding\s*[:=]\s*[A-Za-z0-9_-]+");
    let text = |r: &Range| String::from_utf8_lossy(&normalize(&src[r.0..r.1])).into_owned();
    let mut skip = 0;
    if list.get(skip).is_some_and(|c| text(c).starts_with("#!")) {
        skip += 1;
    }
    if list.get(skip).is_some_and(|c| MAGIC.is_match(&text(c))) {
        skip += 1;
    }
    if list.get(skip).is_some_and(|c| ENCODING.is_match(&text(c))) {
        skip += 1;
    }
    list.drain(..skip);
    list
}

/// `Range#source` bytes: Parser's buffer turns CRLF into LF.
fn normalize(b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

/// One Parser `if` node.
struct Cond<'pr> {
    loc: Range,
    /// `keyword`: `if`, `unless` or `elsif`; `None` for a ternary.
    kw: Option<Range>,
    unless: bool,
    elsif: bool,
    has_else: bool,
    end_kw: Option<Range>,
    predicate: Node<'pr>,
    statements: Option<StatementsNode<'pr>>,
}

impl<'pr> Cond<'pr> {
    fn of(node: &Node<'pr>) -> Option<Cond<'pr>> {
        if let Some(n) = node.as_if_node() {
            let kw = n.if_keyword_loc();
            let elsif = kw.as_ref().is_some_and(|k| k.as_slice() == b"elsif");
            Some(Cond {
                loc: nloc(node),
                kw: kw.as_ref().map(loc),
                unless: false,
                elsif,
                has_else: n.subsequent().is_some(),
                end_kw: n.end_keyword_loc().as_ref().map(loc),
                predicate: n.predicate(),
                statements: n.statements(),
            })
        } else {
            node.as_unless_node().map(|n| Cond {
                loc: nloc(node),
                kw: Some(loc(&n.unless_keyword_loc())),
                unless: true,
                elsif: false,
                has_else: n.else_clause().is_some(),
                end_kw: n.end_keyword_loc().as_ref().map(loc),
                predicate: n.predicate(),
                statements: n.statements(),
            })
        }
    }

    fn ternary(&self) -> bool {
        self.kw.is_none()
    }

    /// `modifier_form?`: `(if? || unless?) && loc.end.nil?`.
    fn modifier(&self) -> bool {
        !self.ternary() && !self.elsif && self.end_kw.is_none()
    }

    /// `if_branch`, when it is a single statement (several are a `begin`).
    fn if_branch(&self) -> Option<Node<'pr>> {
        let body = self.statements.as_ref()?.body();
        if body.len() != 1 {
            return None;
        }
        body.iter().next()
    }
}

struct Checker<'a> {
    src: &'a [u8],
    reencode: Option<&'a crate::source::SourceFile>,
    line_starts: Vec<usize>,
    comments: Vec<Range>,
    opts: Options,
    enabled: &'a dyn Fn(usize, usize) -> bool,
    /// `ignore_node`d `if` nodes, by location.
    ignored: HashSet<Range>,
    seen: HashSet<Range>,
    offenses: Vec<Offense>,
}

type R<T> = Result<T, CorrectorError>;

impl Checker<'_> {
    fn line(&self, pos: usize) -> usize {
        self.line_starts.partition_point(|&s| s <= pos)
    }

    /// Source text for a correction: UTF-8, as upstream's buffer has it.
    fn text(&self, r: Range) -> Vec<u8> {
        let raw = normalize(&self.src[r.0..r.1]);
        match self.reencode {
            Some(file) => file.decode_bytes(&raw).into_owned().into_bytes(),
            None => raw,
        }
    }

    fn on_if(&mut self, node: &Cond<'_>) {
        if node.ternary() || node.has_else || node.elsif {
            return;
        }
        let Some(branch) = node.if_branch() else {
            return;
        };
        let Some(inner) = Cond::of(&branch) else {
            return;
        };
        // use_variable_assignment_in_condition?
        let names = assigned_variables(&node.predicate);
        // Both sides in the source encoding, as Prism has the names.
        let (b, e) = nloc(&inner.predicate);
        if names.contains(&normalize(&self.src[b..e])) {
            return;
        }
        // offending_branch?
        if inner.has_else
            || inner.ternary()
            || ((node.modifier() || inner.modifier()) && self.opts.allow_modifier)
        {
            return;
        }
        // correction_parses?
        let Ok(rw) = self.autocorrect(node, &inner, false) else {
            return;
        };
        if !self.parses(&rw) {
            // The Parser gem reads the moved comments' leading `=begin` as
            // a comment even when indented; Prism (and Ruby) do not.
            let lenient = self.opts.parser_gem
                && self.autocorrect(node, &inner, true).is_ok_and(|alt| {
                    alt.as_replacements().len() > rw.as_replacements().len() && self.parses(&alt)
                });
            if !lenient {
                return;
            }
        }
        let Some(range) = inner.kw else {
            return;
        };
        if !self.seen.insert(range) {
            return;
        }
        let keyword = if node.unless { "unless" } else { "if" };
        // The corrector block: not run for a disabled offense (whose
        // correction the runner drops); empty when the outer `if` is ignored.
        let corrector = if !(self.enabled)(range.0, range.1) {
            Some(rw)
        } else if self.ignored.contains(&node.loc) {
            None
        } else {
            self.ignored.insert(inner.loc);
            Some(rw)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Consider merging nested conditions into outer `{keyword}` conditions."
            ),
            begin: range.0,
            end: range.1,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    /// `correction_parses?`: the corrected file parses.
    ///
    /// In a transcoded file (Shift_JIS, ISO-8859-1, ...) upstream's
    /// corrected source is UTF-8 text that still has the magic comment, so
    /// `Buffer#source=` reads its UTF-8 bytes in the declared encoding: when
    /// that conversion fails (`EncodingError`) the correction does not parse,
    /// otherwise the mojibake is parsed (Prism reads the same bytes in the
    /// same declared encoding). Replacement texts are UTF-8 already
    /// ([`Self::text`]); unchanged runs are decoded here.
    fn parses(&self, rw: &Corrector) -> bool {
        let Some(file) = self.reencode else {
            return ruby_prism::parse(&rw.rewrite(self.src)).is_success();
        };
        let utf8 = rw.rewrite_with(self.src.len(), |b, e, out| {
            out.extend_from_slice(file.decode_bytes(&self.src[b..e]).as_bytes())
        });
        let reread = crate::source::SourceFile::from_bytes(std::path::PathBuf::new(), utf8);
        reread.encoding_error().is_none() && ruby_prism::parse(&reread.raw).is_success()
    }

    /// The correction. `parser_gem` also drops the indentation in front of
    /// moved comments that start with `=begin`, so that Prism judges the
    /// result the way the Parser gem's lexer reads it.
    fn autocorrect(&self, node: &Cond<'_>, inner: &Cond<'_>, parser_gem: bool) -> R<Corrector> {
        let mut rw = Corrector::new(self.src.len());
        if node.modifier() {
            self.outer_modify_form(&mut rw, node, inner)?;
        } else {
            self.outer_basic(&mut rw, node, inner, parser_gem)?;
        }
        Ok(rw)
    }

    fn outer_basic(
        &self,
        rw: &mut Corrector,
        node: &Cond<'_>,
        inner: &Cond<'_>,
        parser_gem: bool,
    ) -> R<()> {
        self.correct_node(rw, node)?;
        let cond = nloc(&node.predicate);
        let inner_cond = nloc(&inner.predicate);
        if inner.modifier() {
            // correct_for_guard_condition_style
            let mut s = b" && ".to_vec();
            s.extend(self.chainable_condition(inner));
            rw.insert_after(cond.0, cond.1, s)?;
            let kw = inner.kw.ok_or(CorrectorError::Clobbering)?;
            let (b, e) = self.surrounding_blanks((kw.0, inner_cond.1));
            rw.remove(b, e)?;
        } else {
            // correct_for_basic_condition_style
            rw.replace(cond.1, inner_cond.0, b" && ")?;
            rw.replace(inner_cond.0, inner_cond.1, self.chainable_condition(inner))?;
            let end = node.end_kw.ok_or(CorrectorError::Clobbering)?;
            let inner_end = inner.end_kw.ok_or(CorrectorError::Clobbering)?;
            let end_range = if self.line(end.0) == self.line(inner_end.0) {
                end
            } else {
                self.whole_lines(end)
            };
            rw.remove(end_range.0, end_range.1)?;
            // correct_for_comment
            let mut text: Vec<u8> = vec![];
            let mut any = false;
            for c in self.leading_comments(cond, inner) {
                if any {
                    text.push(b'\n');
                }
                text.extend(self.text(c));
                any = true;
            }
            if any {
                text.push(b'\n');
                let kw = node.kw.ok_or(CorrectorError::Clobbering)?;
                let line_start = self.line_starts[self.line(kw.0) - 1];
                if parser_gem
                    && text.starts_with(b"=begin")
                    && line_start < kw.0
                    && self.src[line_start..kw.0]
                        .iter()
                        .all(|c| matches!(c, b' ' | b'\t'))
                {
                    rw.remove(line_start, kw.0)?;
                }
                rw.insert_before(kw.0, kw.1, text)?;
            }
        }
        Ok(())
    }

    fn outer_modify_form(&self, rw: &mut Corrector, node: &Cond<'_>, inner: &Cond<'_>) -> R<()> {
        self.correct_node(rw, inner)?;
        let inner_cond = nloc(&inner.predicate);
        let mut s = self.chainable_condition(node);
        s.extend_from_slice(b" && ");
        rw.insert_before(inner_cond.0, inner_cond.1, s)?;
        let kw = node.kw.ok_or(CorrectorError::Clobbering)?;
        let (b, e) = self.surrounding_blanks((kw.0, nloc(&node.predicate).1));
        rw.remove(b, e)
    }

    fn correct_node(&self, rw: &mut Corrector, node: &Cond<'_>) -> R<()> {
        if node.unless {
            let kw = node.kw.ok_or(CorrectorError::Clobbering)?;
            rw.replace(kw.0, kw.1, b"if")?;
        }
        let cond = nloc(&node.predicate);
        rw.replace(cond.0, cond.1, self.chainable_condition(node))
    }

    /// The comments `ast_with_comments[if_branch]` holds that precede the
    /// inner condition's line: the inner `if`'s leading comments.
    fn leading_comments(&self, cond: Range, inner: &Cond<'_>) -> Vec<Range> {
        let mut out: Vec<Range> = self
            .comments
            .iter()
            .copied()
            .filter(|c| c.0 >= cond.1 && c.1 <= inner.loc.0)
            .collect();
        // A comment on the condition's last line decorates the condition.
        if out
            .first()
            .is_some_and(|c| self.line(c.0) == self.line(cond.1))
        {
            out.remove(0);
        }
        let first_line = self.line(nloc(&inner.predicate).0);
        out.retain(|c| self.line(c.0) < first_line);
        out
    }

    fn chainable_condition(&self, node: &Cond<'_>) -> Vec<u8> {
        let wrapped = self.add_parentheses_if_needed(&node.predicate);
        if !node.unless {
            return wrapped;
        }
        let mut out = b"!".to_vec();
        if node.predicate.as_and_node().is_some() {
            out.push(b'(');
            out.extend(wrapped);
            out.push(b')');
        } else {
            out.extend(wrapped);
        }
        out
    }

    fn add_parentheses_if_needed(&self, cond: &Node<'_>) -> Vec<u8> {
        if !add_parentheses(cond) {
            return self.text(nloc(cond));
        }
        if let Some(call) = cond.as_call_node().filter(parenthesize_method) {
            self.parenthesized_method_arguments(&call)
        } else if let Some(and) = cond.as_and_node() {
            self.parenthesized_and(&and)
        } else {
            self.wrap(nloc(cond))
        }
    }

    fn wrap(&self, r: Range) -> Vec<u8> {
        let mut out = b"(".to_vec();
        out.extend(self.text(r));
        out.push(b')');
        out
    }

    fn parenthesized_method_arguments(&self, call: &CallNode<'_>) -> Vec<u8> {
        let r = loc(&call.location());
        let selector_end = call.message_loc().map_or(r.1, |l| l.end() as usize);
        let first = first_argument(call).map_or(r.1, |n| nloc(&n).0);
        let mut out = self.text((r.0, selector_end));
        out.push(b'(');
        out.extend(self.text((first, r.1)));
        out.push(b')');
        out
    }

    fn parenthesized_and(&self, and: &ruby_prism::AndNode<'_>) -> Vec<u8> {
        let mut out = self.text(nloc(&and.left()));
        out.extend(self.text(self.surrounding_space(loc(&and.operator_loc()))));
        out.extend(self.parenthesized_and_clause(&and.right()));
        out
    }

    fn parenthesized_and_clause(&self, node: &Node<'_>) -> Vec<u8> {
        if let Some(and) = node.as_and_node() {
            self.parenthesized_and(&and)
        } else if assignment(node) {
            self.wrap(nloc(node))
        } else {
            self.text(nloc(node))
        }
    }

    // -- RangeHelp, on the raw bytes (a CRLF is Parser's one `\n`) ----------

    /// `range_with_surrounding_space(range, newlines: false)`.
    fn surrounding_blanks(&self, r: Range) -> Range {
        let (mut b, mut e) = r;
        while b > 0 && matches!(self.src[b - 1], b' ' | b'\t') {
            b -= 1;
        }
        while e < self.src.len() && matches!(self.src[e], b' ' | b'\t') {
            e += 1;
        }
        (b, e)
    }

    /// `range_with_surrounding_space(range, whitespace: true)`.
    fn surrounding_space(&self, r: Range) -> Range {
        let s = self.src;
        let blank = |c: u8| matches!(c, b' ' | b'\t');
        let space = |c: u8| matches!(c, b' ' | b'\t' | b'\n' | b'\r' | b'\x0B' | b'\x0C');
        let (mut b, mut e) = r;
        while b > 0 && blank(s[b - 1]) {
            b -= 1;
        }
        while b > 0 && s[b - 1] == b'\n' {
            b -= 1;
            if b > 0 && s[b - 1] == b'\r' {
                b -= 1;
            }
        }
        while b > 0 && space(s[b - 1]) {
            b -= 1;
        }
        while e < s.len() && blank(s[e]) {
            e += 1;
        }
        loop {
            if s.get(e) == Some(&b'\n') {
                e += 1;
            } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
                e += 2;
            } else {
                break;
            }
        }
        while e < s.len() && space(s[e]) {
            e += 1;
        }
        (b, e)
    }

    /// `range_by_whole_lines(range, include_final_newline: true)`.
    fn whole_lines(&self, r: Range) -> Range {
        let line = self.line(r.0);
        let begin = self.line_starts[line - 1];
        let end = match self.src[r.1..].iter().position(|&c| c == b'\n') {
            Some(p) => r.1 + p + 1,
            None => self.src.len(),
        };
        (begin, end)
    }
}

// -- Parser node predicates ---------------------------------------------------

/// `add_parentheses?` on `condition`, or on its `send_node` when it is a
/// block.
fn add_parentheses(cond: &Node<'_>) -> bool {
    if let Some(call) = cond.as_call_node() {
        // A call with a literal block is a `block`: check its send node,
        // i.e. the call itself (the block is not one of its arguments).
        return (has_arguments(&call) && !parenthesized(&call)) || prefix_not(&call);
    }
    if assignment(cond) || cond.as_or_node().is_some() {
        return true;
    }
    if cond.as_and_node().is_some() {
        return has_assignment_descendant(cond);
    }
    false
}

/// `parenthesize_method?`: a `send`/`csend` (not a `block`).
fn parenthesize_method(call: &CallNode<'_>) -> bool {
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return false;
    }
    let name = call.name();
    let name = name.as_slice();
    has_arguments(call) && !parenthesized(call) && !comparison(name) && !operator(name)
}

fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(a) = call.arguments().and_then(|a| a.arguments().iter().next()) {
        return Some(a);
    }
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
}

fn has_arguments(call: &CallNode<'_>) -> bool {
    first_argument(call).is_some()
}

fn parenthesized(call: &CallNode<'_>) -> bool {
    call.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

/// `prefix_not?`: `not x`.
fn prefix_not(call: &CallNode<'_>) -> bool {
    call.receiver().is_some()
        && call.name().as_slice() == b"!"
        && call.message_loc().is_some_and(|l| l.as_slice() == b"not")
}

fn comparison(name: &[u8]) -> bool {
    matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<")
}

fn operator(name: &[u8]) -> bool {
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

/// `assignment?` of an expression node.
fn assignment(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// `assignment_in_and?`: `each_descendant.any?(&:assignment?)`.
fn has_assignment_descendant(n: &Node<'_>) -> bool {
    let mut v = Assignments::default();
    v.visit(n);
    // The node itself (an `and`) is not an assignment.
    v.any
}

/// `assigned_variables(condition)`: the condition and its descendants'
/// assignments, each as `children.first.to_s`.
fn assigned_variables(n: &Node<'_>) -> Vec<Vec<u8>> {
    let mut v = Assignments::default();
    v.visit(n);
    v.names
}

/// Collects the Parser assignment nodes of a subtree.
#[derive(Default)]
struct Assignments {
    any: bool,
    names: Vec<Vec<u8>>,
    /// Inside a pattern, where a local target is a `match_var`.
    pattern: usize,
}

fn sym(name: &[u8]) -> Vec<u8> {
    let mut out = b":".to_vec();
    out.extend_from_slice(name);
    out
}

/// `Node#to_s` (`to_sexp`) of a constant scope, for the one-line shapes
/// a condition's source could ever equal.
fn sexp(scope: Option<Node<'_>>) -> Option<Vec<u8>> {
    let Some(n) = scope else {
        return Some(b"(cbase)".to_vec());
    };
    let named = |t: &[u8], name: &[u8]| {
        let mut out = b"(".to_vec();
        out.extend_from_slice(t);
        out.push(b' ');
        out.extend(sym(name));
        out.push(b')');
        out
    };
    Some(match n {
        Node::LocalVariableReadNode { .. } => {
            named(b"lvar", n.as_local_variable_read_node()?.name().as_slice())
        }
        Node::InstanceVariableReadNode { .. } => named(
            b"ivar",
            n.as_instance_variable_read_node()?.name().as_slice(),
        ),
        Node::ClassVariableReadNode { .. } => {
            named(b"cvar", n.as_class_variable_read_node()?.name().as_slice())
        }
        Node::GlobalVariableReadNode { .. } => {
            named(b"gvar", n.as_global_variable_read_node()?.name().as_slice())
        }
        Node::ConstantReadNode { .. } => {
            named(b"const nil", n.as_constant_read_node()?.name().as_slice())
        }
        Node::SelfNode { .. } => b"(self)".to_vec(),
        Node::NilNode { .. } => b"(nil)".to_vec(),
        Node::TrueNode { .. } => b"(true)".to_vec(),
        Node::FalseNode { .. } => b"(false)".to_vec(),
        _ => return None,
    })
}

impl Assignments {
    fn add(&mut self, name: Option<Vec<u8>>) {
        self.any = true;
        if let Some(n) = name {
            self.names.push(n);
        }
    }

    /// `x += 1` is `(op_asgn (lvasgn :x) ...)`: both nodes are assignments.
    fn var_op(&mut self, t: &[u8], name: &[u8]) {
        let mut s = b"(".to_vec();
        s.extend_from_slice(t);
        s.push(b' ');
        s.extend(sym(name));
        s.push(b')');
        self.add(Some(s));
        self.add(Some(name.to_vec()));
    }

    fn check(&mut self, n: &Node<'_>) {
        macro_rules! name {
            ($as:ident) => {
                n.$as().map(|x| x.name().as_slice().to_vec())
            };
        }
        match n {
            Node::LocalVariableWriteNode { .. } => self.add(name!(as_local_variable_write_node)),
            Node::InstanceVariableWriteNode { .. } => {
                self.add(name!(as_instance_variable_write_node))
            }
            Node::ClassVariableWriteNode { .. } => self.add(name!(as_class_variable_write_node)),
            Node::GlobalVariableWriteNode { .. } => self.add(name!(as_global_variable_write_node)),
            Node::LocalVariableTargetNode { .. } => {
                if self.pattern == 0 {
                    self.add(name!(as_local_variable_target_node));
                }
            }
            Node::InstanceVariableTargetNode { .. } => {
                self.add(name!(as_instance_variable_target_node))
            }
            Node::ClassVariableTargetNode { .. } => self.add(name!(as_class_variable_target_node)),
            Node::GlobalVariableTargetNode { .. } => {
                self.add(name!(as_global_variable_target_node))
            }
            Node::ConstantWriteNode { .. } | Node::ConstantTargetNode { .. } => {
                self.add(Some(vec![]))
            }
            Node::ConstantPathWriteNode { .. } => {
                let scope = n
                    .as_constant_path_write_node()
                    .and_then(|w| sexp(w.target().parent()));
                self.add(scope);
            }
            Node::ConstantPathTargetNode { .. } => {
                let scope = n
                    .as_constant_path_target_node()
                    .and_then(|w| sexp(w.parent()));
                self.add(scope);
            }
            Node::LocalVariableOperatorWriteNode { .. } => {
                if let Some(w) = n.as_local_variable_operator_write_node() {
                    self.var_op(b"lvasgn", w.name().as_slice());
                }
            }
            Node::LocalVariableOrWriteNode { .. } => {
                if let Some(w) = n.as_local_variable_or_write_node() {
                    self.var_op(b"lvasgn", w.name().as_slice());
                }
            }
            Node::LocalVariableAndWriteNode { .. } => {
                if let Some(w) = n.as_local_variable_and_write_node() {
                    self.var_op(b"lvasgn", w.name().as_slice());
                }
            }
            Node::InstanceVariableOperatorWriteNode { .. } => {
                if let Some(w) = n.as_instance_variable_operator_write_node() {
                    self.var_op(b"ivasgn", w.name().as_slice());
                }
            }
            Node::InstanceVariableOrWriteNode { .. } => {
                if let Some(w) = n.as_instance_variable_or_write_node() {
                    self.var_op(b"ivasgn", w.name().as_slice());
                }
            }
            Node::InstanceVariableAndWriteNode { .. } => {
                if let Some(w) = n.as_instance_variable_and_write_node() {
                    self.var_op(b"ivasgn", w.name().as_slice());
                }
            }
            Node::ClassVariableOperatorWriteNode { .. } => {
                if let Some(w) = n.as_class_variable_operator_write_node() {
                    self.var_op(b"cvasgn", w.name().as_slice());
                }
            }
            Node::ClassVariableOrWriteNode { .. } => {
                if let Some(w) = n.as_class_variable_or_write_node() {
                    self.var_op(b"cvasgn", w.name().as_slice());
                }
            }
            Node::ClassVariableAndWriteNode { .. } => {
                if let Some(w) = n.as_class_variable_and_write_node() {
                    self.var_op(b"cvasgn", w.name().as_slice());
                }
            }
            Node::GlobalVariableOperatorWriteNode { .. } => {
                if let Some(w) = n.as_global_variable_operator_write_node() {
                    self.var_op(b"gvasgn", w.name().as_slice());
                }
            }
            Node::GlobalVariableOrWriteNode { .. } => {
                if let Some(w) = n.as_global_variable_or_write_node() {
                    self.var_op(b"gvasgn", w.name().as_slice());
                }
            }
            Node::GlobalVariableAndWriteNode { .. } => {
                if let Some(w) = n.as_global_variable_and_write_node() {
                    self.var_op(b"gvasgn", w.name().as_slice());
                }
            }
            Node::ConstantOperatorWriteNode { .. } => {
                if let Some(w) = n.as_constant_operator_write_node() {
                    self.const_op(w.name().as_slice());
                }
            }
            Node::ConstantOrWriteNode { .. } => {
                if let Some(w) = n.as_constant_or_write_node() {
                    self.const_op(w.name().as_slice());
                }
            }
            Node::ConstantAndWriteNode { .. } => {
                if let Some(w) = n.as_constant_and_write_node() {
                    self.const_op(w.name().as_slice());
                }
            }
            // `(op_asgn (casgn SCOPE :X) ...)`: the op_asgn's first child
            // prints on several lines; the casgn's is the scope.
            Node::ConstantPathOperatorWriteNode { .. } => {
                let scope = n
                    .as_constant_path_operator_write_node()
                    .and_then(|w| sexp(w.target().parent()));
                self.add(None);
                self.add(scope);
            }
            Node::ConstantPathOrWriteNode { .. } => {
                let scope = n
                    .as_constant_path_or_write_node()
                    .and_then(|w| sexp(w.target().parent()));
                self.add(None);
                self.add(scope);
            }
            Node::ConstantPathAndWriteNode { .. } => {
                let scope = n
                    .as_constant_path_and_write_node()
                    .and_then(|w| sexp(w.target().parent()));
                self.add(None);
                self.add(scope);
            }
            // The first child is an `mlhs` or a `send`: several lines.
            Node::MultiWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. } => self.add(None),
            _ => {}
        }
    }

    /// `X += 1` is `(op_asgn (casgn nil :X) ...)`.
    fn const_op(&mut self, name: &[u8]) {
        let mut s = b"(casgn nil ".to_vec();
        s.extend(sym(name));
        s.push(b')');
        self.add(Some(s));
        self.add(Some(vec![]));
    }

    fn in_pattern<'pr>(&mut self, pattern: &Node<'pr>) {
        self.pattern += 1;
        self.visit(pattern);
        self.pattern -= 1;
    }
}

impl<'pr> Visit<'pr> for Assignments {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.in_pattern(&node.pattern());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.in_pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.in_pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let saved = std::mem::take(&mut self.pattern);
        self.visit(&node.expression());
        self.pattern = saved;
    }

    /// `match_with_lvasgn` has no `lvasgn` children.
    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.visit_call_node(&node.call());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Found = Vec<(String, Vec<(usize, usize, Vec<u8>)>)>;

    fn run_with(src: &str, allow_modifier: bool, enabled: &dyn Fn(usize, usize) -> bool) -> Found {
        let parse = ruby_prism::parse(src.as_bytes());
        let opts = Options {
            allow_modifier,
            parser_gem: false,
        };
        let root = parse.node();
        let nodes = crate::cops::nodes::NodeIndex::build(&root);
        check(src.as_bytes(), &parse, &nodes, opts, enabled, None)
            .into_iter()
            .map(|o| {
                let edits = o.corrector.map(|c| c.as_replacements()).unwrap_or_default();
                assert_eq!(o.correctable, !edits.is_empty());
                (src[o.begin..o.end].to_string(), edits)
            })
            .collect()
    }

    fn run(src: &str, allow_modifier: bool) -> Found {
        run_with(src, allow_modifier, &|_, _| true)
    }

    fn corrected(src: &str) -> String {
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let nodes = crate::cops::nodes::NodeIndex::build(&root);
        let offenses = check(
            src.as_bytes(),
            &parse,
            &nodes,
            Options::default(),
            &|_, _| true,
            None,
        );
        let mut c = Corrector::new(src.len());
        for o in offenses {
            if let Some(oc) = o.corrector {
                c.merge(&oc).unwrap();
            }
        }
        String::from_utf8(c.rewrite(src.as_bytes())).unwrap()
    }

    #[test]
    fn basic_merge() {
        assert_eq!(
            corrected("if a\n  if b\n    x\n  end\nend\n"),
            "if a && b\n    x\n  end\n"
        );
    }

    #[test]
    fn unless_and_method_arguments() {
        assert_eq!(
            corrected("unless a && b\n  if foo 1\n    x\n  end\nend\n"),
            "if !(a && b) && foo(1)\n    x\n  end\n"
        );
    }

    #[test]
    fn modifier_forms() {
        assert_eq!(corrected("if a\n  x if b\nend\n"), "if a && b\n  x\nend\n");
        assert_eq!(corrected("if b\n  x\nend if a\n"), "if a && b\n  x\nend\n");
        assert!(run("if a\n  x if b\nend\n", true).is_empty());
    }

    #[test]
    fn assignment_in_condition() {
        assert!(run("if x = y\n  if x\n    z\n  end\nend\n", false).is_empty());
        assert!(run("if (x += 1)\n  if (lvasgn :x)\n    z\n  end\nend\n", false).is_empty());
        assert!(run("if a in x\n  if x\n    z\n  end\nend\n", false).is_empty());
    }

    #[test]
    fn chained_conditionals_correct_alternately() {
        let src = "if a\n  if b\n    if c\n      x\n    end\n  end\nend\n";
        let offenses = run(src, false);
        assert_eq!(offenses.len(), 2);
        assert!(offenses.iter().any(|o| o.1.is_empty()));
        assert!(offenses.iter().any(|o| !o.1.is_empty()));
    }

    #[test]
    fn disabled_outer_offense_ignores_nothing() {
        let src = "if a\n  if b\n    if c\n      x\n    end\n  end\nend\n";
        let line2 = src.find("if b").unwrap();
        let offenses = run_with(src, false, &|b, _| b != line2);
        assert_eq!(offenses.len(), 2);
        assert!(offenses.iter().all(|o| !o.1.is_empty()));
    }

    #[test]
    fn leading_comments_move() {
        assert_eq!(
            corrected("if a # deco\n  # lead\n  if b\n    x\n  end\nend\n"),
            "# lead\nif a && b\n    x\n  end\n"
        );
    }
}
