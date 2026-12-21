//! `Style/Next`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the body of every block on an
//! enumerator method (`send_node.call_type? && enumerator_method?`, so not
//! lambdas or `super` blocks), and of every `while`/`until` (not
//! `while_post`: Prism's `begin ... end while` has the begin-modifier flag)
//! and `for`. The body is Parser's: a single statement, or an implicit
//! `begin` for several; a parenthesised statement is a `begin` too. It ends
//! with a condition when the body, or the last child of a `begin` body, is a
//! keyword or modifier `if`/`unless` without `else`, with no direct child
//! `if` that has one, whose branch is not a `break`/`return`, and that is
//! not allowed (modifier forms under `skip_modifier_ifs`; keyword forms of
//! at most `MinBodyLength` lines).
//!
//! Quirks reproduced:
//!
//! * `offense_node` takes the body's last Parser child. For an `unless`
//!   body that is its branch (`(if c nil body)`), so when that branch is a
//!   single `if`/`unless` (modifier and ternary included), the offense and
//!   the correction are about that inner node. A ternary there makes the
//!   corrector call `loc.begin` on a ternary map: `NoMethodError`, reported
//!   as a cop error, and no offense.
//! * The `then` location of `if a; b` is the `;` (Parser's `then: term`),
//!   so the removed condition range ends after it.
//! * The reindentation state (`@reindented_lines`) carries over between the
//!   offenses of a file, in traversal order; it changes only when the
//!   corrector block runs (the offense's lines are enabled).

use super::nodes::Kind;
use crate::config::{Config, CopConfig, Value};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Location, Node, StatementsNode, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/Next";
pub const COP: super::Cop = super::Cop {
    native: Some(&Next),
    status: super::Status::Verified,
    notes: "0 diffs: copdiff spec+repos (502), difftest repos and full spec suite, autocorrect -a/-A (repos, spec mini corpus); scratch configs MinBodyLength 1/2/5 (and nil/false/invalid) x EnforcedStyle both x AllowConsecutiveConditionals both, at Ruby 2.7 and 3.4 whitequark/prism, on repos and edge files (&., numblock/itblock, CRLF, multibyte, tabs, heredocs, nested reindent, disable directives); `unless` whose branch is a ternary raises NoMethodError upstream: reproduced as a cop error",
};

const MSG: &str = "Use `next` to skip iteration.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct Next;

impl super::NativeCop for Next {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let skip_modifier_ifs = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "skip_modifier_ifs" => true,
            Some(Value::Str(s)) if s == "always" => false,
            other => return Err(format!("EnforcedStyle {other:?}")),
        };
        // `cop_config['MinBodyLength'] || 1`, a positive Integer or a raise.
        let min_body_length = match cop_config.get("MinBodyLength") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 1,
            Some(Value::Int(i)) if *i > 0 => *i,
            other => return Err(format!("MinBodyLength {other:?}")),
        };
        let allow_consecutive = cop_config
            .get("AllowConsecutiveConditionals")
            .is_some_and(Value::truthy);
        Ok(Box::new(Settings {
            skip_modifier_ifs,
            min_body_length,
            allow_consecutive,
        }))
    }
}

struct Settings {
    skip_modifier_ifs: bool,
    min_body_length: i64,
    allow_consecutive: bool,
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            file,
            settings: self,
            offenses: vec![],
            seen: HashSet::new(),
            reindented: HashMap::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::WhileNode,
            Kind::UntilNode,
            Kind::ForNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                c.visit_call_node(&n);
            } else if let Some(n) = node.as_while_node() {
                c.visit_while_node(&n);
            } else if let Some(n) = node.as_until_node() {
                c.visit_until_node(&n);
            } else if let Some(n) = node.as_for_node() {
                c.visit_for_node(&n);
            }
        }
        c.offenses
    }
}

/// An `if`/`unless`/ternary as rubocop-ast's `IfNode` sees it. Ranges are
/// byte offsets.
struct IfLike<'pr> {
    loc: (usize, usize),
    unless: bool,
    ternary: bool,
    elsif: bool,
    /// `else?` (an `else` or `elsif`; never for a ternary).
    has_else: bool,
    keyword: Option<(usize, usize)>,
    predicate: Node<'pr>,
    then_end: Option<usize>,
    statements: Option<StatementsNode<'pr>>,
    end_loc: Option<(usize, usize)>,
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

impl<'pr> IfLike<'pr> {
    fn of(node: &Node<'pr>) -> Option<IfLike<'pr>> {
        if let Some(n) = node.as_if_node() {
            let ternary = n.if_keyword_loc().is_none();
            Some(IfLike {
                loc: range(&n.location()),
                unless: false,
                ternary,
                elsif: n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif"),
                has_else: !ternary && n.subsequent().is_some(),
                keyword: n.if_keyword_loc().map(|l| range(&l)),
                predicate: n.predicate(),
                then_end: n.then_keyword_loc().map(|l| l.end() as usize),
                statements: n.statements(),
                end_loc: n.end_keyword_loc().map(|l| range(&l)),
            })
        } else {
            node.as_unless_node().map(|n| IfLike {
                loc: range(&n.location()),
                unless: true,
                ternary: false,
                elsif: false,
                has_else: n.else_clause().is_some(),
                keyword: Some(range(&n.unless_keyword_loc())),
                predicate: n.predicate(),
                then_end: n.then_keyword_loc().map(|l| l.end() as usize),
                statements: n.statements(),
                end_loc: n.end_keyword_loc().map(|l| range(&l)),
            })
        }
    }

    fn pred(&self) -> (usize, usize) {
        range(&self.predicate.location())
    }

    /// `modifier_form?`: `if`/`unless` (not ternary, not `elsif`) without
    /// `end`.
    fn modifier(&self) -> bool {
        !self.ternary && self.end_loc.is_none() && !self.elsif
    }

    /// `inverse_keyword`.
    fn inverse_keyword(&self) -> &'static str {
        if self.ternary || self.elsif {
            ""
        } else if self.unless {
            "if"
        } else {
            "unless"
        }
    }

    /// The branch as one Parser node, when it is a single statement.
    fn single_branch(&self) -> Option<Node<'pr>> {
        let body = self.statements.as_ref()?.body();
        if body.len() == 1 {
            body.iter().next()
        } else {
            None
        }
    }
}

fn is_if_like(node: &Node<'_>) -> bool {
    node.as_if_node().is_some() || node.as_unless_node().is_some()
}

/// The children of a Parser `begin` that `node` is (a parenthesised
/// expression), if it is one.
fn paren_children<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let p = node.as_parentheses_node()?;
    Some(match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    })
}

const ENUMERATOR_METHODS: &[&[u8]] = &[
    b"collect",
    b"collect_concat",
    b"detect",
    b"downto",
    b"each",
    b"find",
    b"find_all",
    b"find_index",
    b"inject",
    b"loop",
    b"map!",
    b"map",
    b"reduce",
    b"reject",
    b"reject!",
    b"reverse_each",
    b"select",
    b"select!",
    b"times",
    b"upto",
];

fn enumerator_method(name: &[u8]) -> bool {
    ENUMERATOR_METHODS.contains(&name) || name.starts_with(b"each_")
}

/// Ruby's `\s` (ASCII only).
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `source_line =~ /\S/`, or `None` for a blank line.
fn indent_of(line: &str) -> Option<usize> {
    line.bytes().position(|b| !is_space(b))
}

/// An exception upstream's corrector block raises.
enum Raise {
    Corrector(CorrectorError),
    TernaryBegin,
}

impl From<CorrectorError> for Raise {
    fn from(e: CorrectorError) -> Self {
        Raise::Corrector(e)
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    settings: &'a Settings,
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// `@reindented_lines`, by 0-based line.
    reindented: HashMap<usize, i64>,
}

impl<'pr> Checker<'_, '_> {
    fn src(&self) -> &[u8] {
        &self.file.source.raw
    }

    fn line_of(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    fn line_start(&self, line0: usize) -> usize {
        self.file.source.line_index().line_start(line0)
    }

    /// `simple_if_without_break?`.
    fn simple_if_without_break(&self, node: &Node<'pr>) -> bool {
        let Some(i) = IfLike::of(node) else {
            return false;
        };
        // `if_without_else?`
        if i.ternary || i.has_else {
            return false;
        }
        // `if_else_children?`: a direct child `if` with `else`.
        let has_else = |n: &Node<'pr>| IfLike::of(n).is_some_and(|c| c.has_else);
        if has_else(&i.predicate) || i.single_branch().is_some_and(|b| has_else(&b)) {
            return false;
        }
        // `allowed_modifier_if?`
        let allowed = if i.modifier() {
            self.settings.skip_modifier_ifs
        } else {
            // `min_body_length?`
            let (Some(end), Some(kw)) = (&i.end_loc, &i.keyword) else {
                return false;
            };
            let lines = self.line_of(end.0) as i64 - self.line_of(kw.0) as i64;
            lines <= self.settings.min_body_length
        };
        if allowed {
            return false;
        }
        // `exit_body_type?`
        !i.single_branch()
            .is_some_and(|b| b.as_break_node().is_some() || b.as_return_node().is_some())
    }

    /// `check`: `body` is the loop's statements; `at` is where the loop
    /// node starts (for an error's position).
    fn check(&mut self, body: Option<StatementsNode<'pr>>, at: usize) {
        let Some(body) = body else {
            return;
        };
        let mut stmts: Vec<Node<'pr>> = body.body().iter().collect();
        // The offending node, and whether its left sibling in a `begin`
        // parent is an `if`.
        let (offending, left_if): (Node<'pr>, bool) = match stmts.len() {
            0 => return,
            1 => {
                let n = stmts.pop().expect("one statement");
                if self.simple_if_without_break(&n) {
                    // `*_, condition = *body`: an `unless`'s last child is
                    // its branch.
                    let i = IfLike::of(&n).expect("an if");
                    let inner = if i.unless {
                        i.single_branch().filter(is_if_like)
                    } else {
                        None
                    };
                    (inner.unwrap_or(n), false)
                } else if let Some(mut kids) = paren_children(&n) {
                    let left_if = kids.len() >= 2 && is_if_like(&kids[kids.len() - 2]);
                    match kids.pop() {
                        Some(last) if self.simple_if_without_break(&last) => (last, left_if),
                        _ => return,
                    }
                } else {
                    return;
                }
            }
            k => {
                if !self.simple_if_without_break(&stmts[k - 1]) {
                    return;
                }
                let left_if = is_if_like(&stmts[k - 2]);
                (stmts.pop().expect("last statement"), left_if)
            }
        };
        if self.settings.allow_consecutive && left_if {
            return;
        }
        let node = IfLike::of(&offending).expect("an if");
        let (begin, end) = (node.loc.0, node.pred().1);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut corrector = None;
        if self.file.enabled_lines(COP_NAME, begin, end) {
            match self.correct(&offending, &node) {
                Ok(c) => corrector = Some(c),
                Err(e) => {
                    self.error(at, e);
                    return;
                }
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            corrector,
            ..Default::default()
        });
    }

    fn error(&self, at: usize, e: Raise) {
        let (line, column) = self.file.source.line_index().line_col(at);
        let (class, message) = match e {
            Raise::TernaryBegin => (
                "NoMethodError",
                "undefined method `begin' for an instance of Parser::Source::Map::Ternary"
                    .to_string(),
            ),
            Raise::Corrector(CorrectorError::Clobbering) => (
                "Parser::ClobberingError",
                "Parser::Source::TreeRewriter detected clobbering".to_string(),
            ),
            Raise::Corrector(CorrectorError::OutOfBounds) => (
                "IndexError",
                "The range is outside the bounds of the source".to_string(),
            ),
        };
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: class.into(),
            message,
        });
    }

    /// The corrector block.
    fn correct(&mut self, offending: &Node<'pr>, node: &IfLike<'pr>) -> Result<Corrector, Raise> {
        let mut c = Corrector::new(self.src().len());
        let (nb, ne) = node.loc;
        let cond = node.pred();
        let cond_src = self.file.source.text(cond.0, cond.1).into_owned();
        if node.modifier() {
            // `autocorrect_modifier`
            let column = self.file.source.line_index().line_col(nb).1;
            let next_code = format!(
                "next {} {}\n{}",
                node.inverse_keyword(),
                cond_src,
                " ".repeat(column)
            );
            let body_end = node
                .statements
                .as_ref()
                .and_then(|s| s.body().iter().last())
                .map_or(ne, |b| b.location().end() as usize);
            c.insert_before(nb, ne, next_code)?;
            c.remove(body_end, ne)?;
            return Ok(c);
        }
        // `autocorrect_block`
        let next_code = format!("next {} {}", node.inverse_keyword(), cond_src);
        c.insert_before(nb, ne, next_code)?;
        if node.ternary {
            return Err(Raise::TernaryBegin);
        }
        c.remove(nb, self.cond_range_end(node))?;
        let end_loc = node.end_loc.expect("keyword if has end");
        let (eb, ee) = self.end_range(end_loc);
        c.remove(eb, ee)?;
        let lines = self.reindentable_lines(offending, node, end_loc);
        if lines.is_empty() {
            return Ok(c);
        }
        self.reindent(&mut c, &lines, cond.0)?;
        Ok(c)
    }

    /// `cond_range`'s end: after `loc.begin` (`then`, or the `;` of
    /// `if a; b`), else after the condition.
    fn cond_range_end(&self, node: &IfLike<'pr>) -> usize {
        if let Some(t) = node.then_end {
            return t;
        }
        let src = self.src();
        let mut i = node.pred().1;
        while i < src.len() {
            match src[i] {
                b' ' | b'\t' => i += 1,
                b'\\' if src.get(i + 1) == Some(&b'\n') => i += 2,
                b'\\' if src.get(i + 1..i + 3) == Some(b"\r\n") => i += 3,
                b';' => return i + 1,
                _ => break,
            }
        }
        node.pred().1
    }

    /// `end_range`: from the start of `end`'s line (or the line break
    /// before it, when only whitespace follows `end` on its line) to the
    /// end of `end`.
    fn end_range(&self, end_loc: (usize, usize)) -> (usize, usize) {
        let src = self.src();
        let end_pos = end_loc.1;
        let mut begin = self.line_start(self.line_of(end_loc.0));
        // `/\A\s*$/`: whitespace up to a line break or the end.
        let mut i = end_pos;
        while i < src.len() && matches!(src[i], b' ' | b'\t' | b'\r' | 0x0b | 0x0c) {
            i += 1;
        }
        if (i >= src.len() || src[i] == b'\n') && begin > 0 {
            // One character back: the `\n`, or a whole `\r\n`.
            begin -= if begin >= 2 && &src[begin - 2..begin] == b"\r\n" {
                2
            } else {
                1
            };
        }
        (begin, end_pos)
    }

    /// `reindentable_lines`, 0-based.
    fn reindentable_lines(
        &self,
        offending: &Node<'pr>,
        node: &IfLike<'pr>,
        end_loc: (usize, usize),
    ) -> Vec<usize> {
        let first = self.line_of(node.loc.0) + 1;
        let last = self.line_of(end_loc.0);
        if first >= last {
            return vec![];
        }
        let strings = self.string_content_lines(offending);
        (first..last)
            .filter(|l| !strings.contains(l))
            .filter(|&l| indent_of(&self.file.source.line_text(l)).is_some())
            .collect()
    }

    /// `string_content_lines`: lines starting inside a string literal's
    /// content or a heredoc body.
    fn string_content_lines(&self, node: &Node<'pr>) -> HashSet<usize> {
        let mut v = StringRanges { ranges: vec![] };
        v.visit(node);
        let mut lines = HashSet::new();
        for (b, e) in v.ranges {
            if b >= e {
                continue;
            }
            let (lb, le) = (self.line_of(b), self.line_of(e));
            for l in lb..=le {
                let s = self.line_start(l);
                if b <= s && s < e {
                    lines.insert(l);
                }
            }
        }
        lines
    }

    /// `reindent`: `cond_at` is where the condition starts.
    fn reindent(
        &mut self,
        c: &mut Corrector,
        lines: &[usize],
        cond_at: usize,
    ) -> Result<(), CorrectorError> {
        let source = self.file.source;
        let target = indent_of(&source.line_text(self.line_of(cond_at))).unwrap_or(0) as i64;
        let actual = lines
            .iter()
            .filter_map(|&l| indent_of(&source.line_text(l)))
            .min()
            .unwrap_or(0) as i64;
        let delta = actual - target;
        for &l in lines {
            let slot = self.reindented.entry(l).or_insert(0);
            let adjustment = delta + *slot;
            *slot = adjustment;
            if adjustment > 0 {
                let start = self.line_start(l);
                let stop = advance_chars(&source.raw, start, adjustment as usize);
                c.remove(start, stop)?;
            }
        }
        Ok(())
    }
}

/// The byte offset `n` characters (as Parser's buffer counts them: UTF-8,
/// CRLF as one) after `at`.
fn advance_chars(src: &[u8], mut at: usize, n: usize) -> usize {
    for _ in 0..n {
        if at >= src.len() {
            return at + 1;
        }
        at += if src[at] == b'\r' && src.get(at + 1) == Some(&b'\n') {
            2
        } else if src[at] < 0x80 {
            1
        } else {
            1 + src[at + 1..]
                .iter()
                .take_while(|&&b| (b & 0xC0) == 0x80)
                .count()
        };
    }
    at
}

/// Collects the content ranges of Parser `str`/`dstr`/`xstr` nodes
/// (`string_content_range`).
struct StringRanges {
    ranges: Vec<(usize, usize)>,
}

fn is_heredoc(opening: &Location<'_>) -> bool {
    opening.as_slice().starts_with(b"<<")
}

impl<'pr> Visit<'pr> for StringRanges {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        if let (Some(o), Some(c)) = (node.opening_loc(), node.closing_loc()) {
            if is_heredoc(&o) {
                self.ranges
                    .push((node.content_loc().start() as usize, c.start() as usize));
            } else {
                self.ranges.push((o.end() as usize, c.start() as usize));
            }
        }
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if let (Some(o), Some(c)) = (node.opening_loc(), node.closing_loc()) {
            if is_heredoc(&o) {
                let b = node
                    .parts()
                    .iter()
                    .next()
                    .map_or(c.start() as usize, |p| p.location().start() as usize);
                self.ranges.push((b, c.start() as usize));
            } else {
                self.ranges.push((o.end() as usize, c.start() as usize));
            }
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        let (o, c) = (node.opening_loc(), node.closing_loc());
        if is_heredoc(&o) {
            self.ranges
                .push((node.content_loc().start() as usize, c.start() as usize));
        } else {
            self.ranges.push((o.end() as usize, c.start() as usize));
        }
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let (o, c) = (node.opening_loc(), node.closing_loc());
        if is_heredoc(&o) {
            let b = node
                .parts()
                .iter()
                .next()
                .map_or(c.start() as usize, |p| p.location().start() as usize);
            self.ranges.push((b, c.start() as usize));
        } else {
            self.ranges.push((o.end() as usize, c.start() as usize));
        }
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl<'pr> Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(block) = node
            .block()
            .and_then(|b| b.as_block_node())
            .filter(|_| enumerator_method(node.name().as_slice()))
        {
            let body = block.body().and_then(|b| b.as_statements_node());
            self.check(body, node.location().start() as usize);
        }
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check(node.statements(), node.location().start() as usize);
        }
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.check(node.statements(), node.location().start() as usize);
        }
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.check(node.statements(), node.location().start() as usize);
    }
}
