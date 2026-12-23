//! `Layout/IndentationWidth`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs one check per body: a base position (a
//! keyword, an `end`, a modifier) against the body's first line. The work
//! here is rebuilding the Parser node a body is:
//!
//! * no statements: `nil`; one: that statement; several: a `begin` whose
//!   first child is reported;
//! * a body with `rescue`/`ensure` (Prism's `BeginNode` without `begin`):
//!   Parser's `rescue`/`ensure` node, which starts at the body (or the first
//!   keyword) and ends at the last clause's last component;
//! * a parenthesised statement is a `begin` too, but is reported whole.
//!
//! Callbacks fire in Parser's pre-order, which matters for `ignore_node`
//! (assigned `if`/`while`, modifier-wrapped `def`) and for dropping a
//! second offense at the same range.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, byte_at_char, column, line_start_of, line0};
use crate::config::value::Regexp;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::collections::HashSet;
use std::sync::Arc;

pub const COP_NAME: &str = "Layout/IndentationWidth";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AlignWith {
    StartOfLine,
    RelativeToReceiver,
}

#[derive(Debug)]
pub struct Config {
    align_with: AlignWith,
    width: i64,
    patterns: Vec<Arc<Regexp>>,
    using_tabs: bool,
    /// `Layout/IndentationConsistency: EnforcedStyle: indented_internal_methods`.
    indented_internal_methods: bool,
    /// `Layout/AccessModifierIndentation: EnforcedStyle: outdent`.
    outdent_access_modifiers: bool,
    /// `Layout/EndAlignment: EnforcedStyleAlignWith` is not `keyword`.
    end_align_variable: bool,
    /// `Layout/DefEndAlignment: EnforcedStyleAlignWith: def`.
    def_end_align_def: bool,
    indentation: Indentation,
}

pub struct IndentationWidth;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IndentationWidth),
    notes: "0 diffs: full harness (10 repo variants, 4 spec suites) and 4 repos x 4 option sets (relative_to_receiver, Width, AllowedPatterns, tabs, indented_internal_methods, outdent modifiers, EndAlignment/DefEndAlignment styles). Under -a, nested offenses lose their correction (autocorrect flag in FileContext): check once milestone 2 lands",
};

fn other_str(config: &crate::config::Config, cop: &str, key: &str) -> Option<String> {
    let v = config.for_cop(cop)?.get(key)?;
    if v.is_nil() || v.as_bool() == Some(false) {
        return None;
    }
    Some(v.to_s())
}

impl super::NativeCop for IndentationWidth {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let align_with = match cop_config
            .get("EnforcedStyleAlignWith")
            .map(|v| v.to_s())
            .as_deref()
        {
            Some("start_of_line") => AlignWith::StartOfLine,
            Some("relative_to_receiver") => AlignWith::RelativeToReceiver,
            other => return Err(format!("unsupported EnforcedStyleAlignWith {other:?}")),
        };
        // `Alignment#configured_indentation_width`.
        let width_value = [
            cop_config.get("IndentationWidth"),
            config.for_cop(COP_NAME).and_then(|c| c.get("Width")),
        ]
        .into_iter()
        .flatten()
        .find(|v| v.truthy());
        let width = match width_value {
            None => 2,
            Some(crate::config::Value::Int(i)) => *i,
            Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
        };
        if width == 0 {
            // Upstream divides by it for tab messages.
            return Err("indentation width 0".into());
        }
        let indentation = super::layout_indentation_consistency::indentation(config)?;
        Ok(Box::new(Config {
            align_with,
            width,
            patterns: super::util::allowed_patterns(cop_config)?,
            using_tabs: other_str(config, "Layout/IndentationStyle", "EnforcedStyle").as_deref()
                == Some("tabs"),
            indented_internal_methods: other_str(
                config,
                "Layout/IndentationConsistency",
                "EnforcedStyle",
            )
            .as_deref()
                == Some("indented_internal_methods"),
            outdent_access_modifiers: other_str(
                config,
                "Layout/AccessModifierIndentation",
                "EnforcedStyle",
            )
            .as_deref()
                == Some("outdent"),
            end_align_variable: other_str(config, "Layout/EndAlignment", "EnforcedStyleAlignWith")
                .is_some_and(|s| s != "keyword"),
            def_end_align_def: other_str(
                config,
                "Layout/DefEndAlignment",
                "EnforcedStyleAlignWith",
            )
            .as_deref()
                == Some("def"),
            indentation,
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let bom_line1 = src.raw.starts_with(b"\xEF\xBB\xBF");
        let mut v = Checker {
            cfg: self,
            file,
            autocorrect: file.autocorrect,
            strings: StringRanges::new(&src.raw, file.parse),
            bom_line1,
            stack: vec![],
            heres: vec![],
            scopes: vec![],
            scope: true,
            here: true,
            ignored: HashSet::new(),
            offense_ranges: vec![],
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

// ---------------------------------------------------------------------------
// Parser bodies

#[derive(Clone)]
enum Kind {
    /// Any single node.
    Node {
        /// A parenthesised `begin`'s children.
        paren_children: Option<Vec<Child>>,
        /// `private do ... end`: where the block's bare-modifier send ends.
        modifier_send_end: Option<usize>,
    },
    /// An implicit `begin` of two or more statements.
    Begin { children: Vec<Child> },
    /// `rescue`; whether its main body is present.
    Rescue { has_body: bool },
    /// `ensure` and its first child (`rescue` or the main body).
    Ensure { block_body: Option<Box<Body>> },
}

/// A child of a Parser `begin`: the body it is as a node of its own.
#[derive(Clone)]
struct Child {
    body: Body,
    /// `send_type? && bare_access_modifier?`.
    bare_access_modifier: bool,
    /// `special_modifier?`: a bare `private`/`protected` (source exactly).
    special_modifier: bool,
}

#[derive(Clone)]
struct Body {
    kind: Kind,
    begin: usize,
    end: usize,
}

impl Body {
    /// `begin_type?` children (implicit or parenthesised).
    fn begin_children(&self) -> Option<&[Child]> {
        match &self.kind {
            Kind::Begin { children } => Some(children),
            Kind::Node {
                paren_children: Some(c),
                ..
            } => Some(c),
            _ => None,
        }
    }
}

fn loc_range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn range(n: &Node<'_>) -> (usize, usize) {
    loc_range(&n.location())
}

const ACCESS_MODIFIERS: [&[u8]; 4] = [b"public", b"protected", b"private", b"module_function"];

/// `bare_access_modifier_declaration?` (a plain send, no receiver or
/// arguments) of a node; `macro?` is the caller's `scope`.
fn bare_access_modifier_call(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    call.receiver().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && ACCESS_MODIFIERS.contains(&call.name().as_slice())
}

fn child(src: &[u8], node: &Node<'_>, scope: bool) -> Child {
    let body = single(src, node, scope);
    let bare = scope && bare_access_modifier_call(node);
    Child {
        bare_access_modifier: bare,
        special_modifier: bare && matches!(&src[body.begin..body.end], b"private" | b"protected"),
        body,
    }
}

fn single(src: &[u8], node: &Node<'_>, scope: bool) -> Body {
    let (begin, end) = range(node);
    let paren_children = node.as_parentheses_node().map(|p| {
        // The parentheses' children are in the parentheses' own scope,
        // which is that of the parentheses node.
        paren_body(p.body())
            .iter()
            .map(|n| child(src, n, scope))
            .collect()
    });
    // `private do ... end`, in a macro scope: the block's send.
    let modifier_send_end = node
        .as_call_node()
        .filter(|call| {
            scope
                && call.block().is_some_and(|b| b.as_block_node().is_some())
                && call.receiver().is_none()
                && call.arguments().is_none()
                && ACCESS_MODIFIERS.contains(&call.name().as_slice())
        })
        .map(|call| {
            call.closing_loc()
                .or(call.message_loc())
                .map_or(end, |l| l.end() as usize)
        });
    Body {
        kind: Kind::Node {
            paren_children,
            modifier_send_end,
        },
        begin,
        end,
    }
}

fn paren_body<'pr>(body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    match body {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

/// The Parser node for a list of statements.
fn stmts_body<'pr>(
    src: &[u8],
    stmts: Option<ruby_prism::StatementsNode<'pr>>,
    scope: bool,
) -> Option<Body> {
    let s = stmts?;
    let nodes: Vec<Node<'pr>> = s.body().iter().collect();
    match nodes.len() {
        0 => None,
        1 => Some(single(src, &nodes[0], scope)),
        _ => {
            let begin = range(&nodes[0]).0;
            let end = range(nodes.last().unwrap()).1;
            Some(Body {
                kind: Kind::Begin {
                    children: nodes.iter().map(|n| child(src, n, scope)).collect(),
                },
                begin,
                end,
            })
        }
    }
}

/// The Parser node for a body field (`StatementsNode`, a `BeginNode`
/// without `begin` holding `rescue`/`ensure`, or any node).
fn node_body<'pr>(src: &[u8], node: Option<Node<'pr>>, scope: bool) -> Option<Body> {
    let node = node?;
    if let Some(s) = node.as_statements_node() {
        return stmts_body(src, Some(s), scope);
    }
    if let Some(b) = node.as_begin_node()
        && b.begin_keyword_loc().is_none()
    {
        return rescue_ensure(src, &b);
    }
    Some(single(src, &node, scope))
}

/// Parser's `rescue`/`ensure` node for a `BeginNode`'s clauses (`None`
/// when it has neither: then its statements are the body).
fn rescue_ensure<'pr>(src: &[u8], b: &ruby_prism::BeginNode<'pr>) -> Option<Body> {
    let main = stmts_body(src, b.statements(), false);
    let rescue = b.rescue_clause().map(|rc| {
        let begin = main
            .as_ref()
            .map_or(rc.keyword_loc().start() as usize, |m| m.begin);
        let end = match b.else_clause() {
            Some(e) => match e.statements().filter(|s| !s.body().is_empty()) {
                Some(s) => loc_range(&s.location()).1,
                None => e.else_keyword_loc().end() as usize,
            },
            None => {
                let mut last = rc;
                while let Some(next) = last.subsequent() {
                    last = next;
                }
                resbody_end(&last)
            }
        };
        Body {
            kind: Kind::Rescue {
                has_body: main.is_some(),
            },
            begin,
            end,
        }
    });
    match b.ensure_clause() {
        Some(ens) => {
            let inner = rescue.or(main);
            let kw = ens.ensure_keyword_loc();
            let begin = inner.as_ref().map_or(kw.start() as usize, |i| i.begin);
            let end = match ens.statements().filter(|s| !s.body().is_empty()) {
                Some(s) => loc_range(&s.location()).1,
                None => kw.end() as usize,
            };
            Some(Body {
                kind: Kind::Ensure {
                    block_body: inner.map(Box::new),
                },
                begin,
                end,
            })
        }
        None => rescue,
    }
}

/// End of a Parser `resbody`: its body, `then`, variable, exception list
/// or keyword, whichever comes last.
fn resbody_end(rc: &ruby_prism::RescueNode<'_>) -> usize {
    if let Some(s) = rc.statements().filter(|s| !s.body().is_empty()) {
        return loc_range(&s.location()).1;
    }
    if let Some(t) = rc.then_keyword_loc() {
        return t.end() as usize;
    }
    if let Some(r) = rc.reference() {
        return range(&r).1;
    }
    if let Some(e) = rc.exceptions().iter().last() {
        return range(&e).1;
    }
    rc.keyword_loc().end() as usize
}

/// The Parser body of an `else` clause.
fn else_body<'pr>(src: &[u8], e: Option<ruby_prism::ElseNode<'pr>>, scope: bool) -> Option<Body> {
    stmts_body(src, e?.statements(), scope)
}

// ---------------------------------------------------------------------------
// The checker

struct Checker<'a, 'f, 'pr> {
    cfg: &'a Config,
    file: &'a super::FileContext<'f>,
    autocorrect: bool,
    strings: StringRanges,
    bom_line1: bool,
    stack: Vec<Node<'pr>>,
    heres: Vec<bool>,
    scopes: Vec<bool>,
    scope: bool,
    here: bool,
    /// `ignore_node`d nodes, by range.
    ignored: HashSet<(usize, usize)>,
    /// `@offense_ranges` (autocorrect only).
    offense_ranges: Vec<(usize, usize)>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'a, 'f, 'pr> Checker<'a, 'f, 'pr> {
    fn src(&self) -> &'a [u8] {
        &self.file.source.raw
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `RangeHelp#effective_column`.
    fn effective_column(&self, byte: usize) -> i64 {
        let c = column(self.file.source, byte) as i64;
        if self.bom_line1 && self.line(byte) == 0 {
            c - 1
        } else {
            c
        }
    }

    /// The text before `byte` on its line (`line_indentation`).
    fn line_indentation(&self, byte: usize) -> std::borrow::Cow<'a, str> {
        self.file
            .source
            .text(line_start_of(self.file.source, byte), byte)
    }

    fn visual_column(&self, byte: usize) -> i64 {
        let ind = self.line_indentation(byte);
        let tabs = ind.chars().filter(|&c| c == '\t').count() as i64;
        let spaces = ind.chars().filter(|&c| c == ' ').count() as i64;
        tabs * self.cfg.width + spaces
    }

    /// `column_offset_between(body.loc, base)`.
    fn column_offset_between(&self, body: usize, base: usize) -> i64 {
        if self.cfg.using_tabs
            && (self.line_indentation(body).contains('\t')
                || self.line_indentation(base).contains('\t'))
        {
            return self.visual_column(body) - self.visual_column(base);
        }
        self.effective_column(body) - self.effective_column(base)
    }

    fn allowed_line(&self, base: usize) -> bool {
        if self.cfg.patterns.is_empty() {
            return false;
        }
        let line = self.file.source.line_text(self.line(base));
        self.cfg.patterns.iter().any(|p| p.is_match(&line))
    }

    fn skip_check(&self, base: usize, body: &Body) -> bool {
        if self.allowed_line(base) {
            return true;
        }
        if self.line(body.begin) == self.line(base) {
            return true;
        }
        // `starts_with_access_modifier?`.
        if let Some(children) = body.begin_children()
            && children.first().is_some_and(|c| c.bare_access_modifier)
        {
            return true;
        }
        !begins_its_line(self.file.source, body.begin)
    }

    fn indentation_to_check(&self, base: usize, body: &Body) -> bool {
        if self.skip_check(base, body) {
            return false;
        }
        match &body.kind {
            Kind::Rescue { has_body } => *has_body,
            Kind::Ensure { block_body } => match block_body.as_deref() {
                Some(Body {
                    kind: Kind::Rescue { has_body },
                    ..
                }) => *has_body,
                other => other.is_some(),
            },
            _ => true,
        }
    }

    fn check_indentation(&mut self, base: Option<usize>, body: Option<Body>, iim: bool) {
        let (Some(base), Some(body)) = (base, body) else {
            // A missing base only comes with a missing body upstream.
            return;
        };
        if !self.indentation_to_check(base, &body) {
            return;
        }
        let indentation = self.column_offset_between(body.begin, base);
        let delta = self.cfg.width - indentation;
        if delta == 0 {
            return;
        }
        self.offense(&body, indentation, delta, iim);
    }

    fn offense(&mut self, body: &Body, indentation: i64, delta: i64, iim: bool) {
        // Only the first statement of an implicit `begin` is reported.
        let (begin, end) = match &body.kind {
            Kind::Begin { children } => (children[0].body.begin, children[0].body.end),
            _ => (body.begin, body.end),
        };
        let correct = !(self.autocorrect && self.other_offense_in_same_range(begin, end));
        let name = if iim {
            " indented_internal_methods"
        } else {
            ""
        };
        let message = if self.cfg.using_tabs {
            format!(
                "Use 1 (not {}) tabs for{name} indentation.",
                floor_div(indentation, self.cfg.width)
            )
        } else {
            format!(
                "Use {} (not {indentation}) spaces for{name} indentation.",
                self.cfg.width
            )
        };
        let (ob, oe) = self.offending_range(begin, indentation);
        if !self.seen.insert((ob, oe)) {
            return;
        }
        let (edits, corrector) = if correct {
            let edits = alignment_corrector::correct(
                self.src(),
                &self.strings,
                begin,
                end,
                delta,
                true,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(self.src(), |c| {
                alignment_corrector::correct_into(
                    c,
                    self.src(),
                    &self.strings,
                    begin,
                    end,
                    delta,
                    true,
                    self.cfg.indentation,
                )
            });
            (edits, corrector)
        } else {
            (vec![], None)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: ob,
            end: oe,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }

    fn other_offense_in_same_range(&mut self, begin: usize, end: usize) -> bool {
        if self
            .offense_ranges
            .iter()
            .any(|&(b, e)| begin >= b && end <= e)
        {
            return true;
        }
        self.offense_ranges.push((begin, end));
        false
    }

    fn offending_range(&self, begin: usize, indentation: i64) -> (usize, usize) {
        let src = self.file.source;
        let ind = if self.cfg.using_tabs {
            line_start_of(src, begin)
        } else {
            let c = src.line_index().char_offset(begin) as i64 - indentation;
            byte_at_char(src, c.max(0) as usize)
        };
        if ind <= begin {
            (ind, begin)
        } else {
            (begin, ind)
        }
    }

    // --- callbacks ---------------------------------------------------------

    fn on_block(
        &mut self,
        send: Option<&ruby_prism::CallNode<'pr>>,
        closing: Location<'pr>,
        body: Option<Node<'pr>>,
        scope: bool,
    ) {
        let end_loc = closing.start() as usize;
        if !begins_its_line(self.file.source, end_loc) {
            return;
        }
        let base = self.block_body_indentation_base(send, end_loc);
        let body = node_body(self.src(), body, scope);
        self.check_indentation(Some(base), body.clone(), false);
        if !self.cfg.indented_internal_methods {
            return;
        }
        let Some(b) = body else { return };
        if b.begin_children()
            .is_some_and(|c| c.iter().any(|c| c.bare_access_modifier))
        {
            self.check_members(end_loc, Some(b));
        }
    }

    fn block_body_indentation_base(
        &self,
        send: Option<&ruby_prism::CallNode<'pr>>,
        end_loc: usize,
    ) -> usize {
        if self.cfg.align_with != AlignWith::RelativeToReceiver {
            return end_loc;
        }
        let Some(send) = send else { return end_loc };
        let (Some(dot), Some(recv)) = (send.call_operator_loc(), send.receiver()) else {
            return end_loc;
        };
        let recv_last = self.line(range(&recv).1);
        if recv_last < self.line(dot.start() as usize) {
            return dot.start() as usize;
        }
        if let Some(sel) = send.message_loc()
            && recv_last < self.line(sel.start() as usize)
        {
            return sel.start() as usize;
        }
        end_loc
    }

    fn check_members(&mut self, base: usize, body: Option<Body>) {
        let first = self.select_check_member(body.clone());
        self.check_indentation(Some(base), first, false);
        let Some(body) = body else { return };
        let Some(children) = body.begin_children().map(|c| c.to_vec()) else {
            return;
        };
        if self.cfg.indented_internal_methods {
            let mut previous: Option<usize> = None;
            for c in &children {
                if c.special_modifier {
                    previous = Some(c.body.begin);
                } else if let Some(p) = previous.take() {
                    let b = self.child_body(c);
                    self.check_indentation(Some(p), b, true);
                }
            }
        } else {
            for c in &children {
                if c.bare_access_modifier {
                    continue;
                }
                let b = self.child_body(c);
                self.check_indentation(Some(base), b, false);
            }
        }
    }

    /// The Parser node of a `begin` child.
    fn child_body(&self, c: &Child) -> Option<Body> {
        Some(c.body.clone())
    }

    fn select_check_member(&self, member: Option<Body>) -> Option<Body> {
        let member = member?;
        let modifier = match &member.kind {
            _ if member.begin_children().is_some() => member
                .begin_children()
                .unwrap()
                .first()
                .filter(|c| c.bare_access_modifier)
                .map(|c| c.body.clone()),
            Kind::Node {
                modifier_send_end: Some(e),
                ..
            } => Some(Body {
                kind: Kind::Node {
                    paren_children: None,
                    modifier_send_end: None,
                },
                begin: member.begin,
                end: *e,
            }),
            _ => None,
        };
        let Some(modifier) = modifier else {
            return Some(member);
        };
        if self.cfg.outdent_access_modifiers {
            return None;
        }
        Some(modifier)
    }

    fn on_if(&mut self, node: &Node<'pr>, base: usize, scope: bool) {
        if self.ignored.contains(&range(node)) {
            return;
        }
        let src = self.src();
        if let Some(i) = node.as_if_node() {
            let Some(kw) = i.if_keyword_loc() else {
                return; // ternary
            };
            if kw.as_slice() == b"if" && i.end_keyword_loc().is_none() {
                return; // modifier
            }
            self.check_indentation(Some(base), stmts_body(src, i.statements(), scope), false);
            match i.subsequent() {
                None => {}
                Some(s) if s.as_if_node().is_some() => {} // elsif: its own on_if
                Some(s) => {
                    let e = s.as_else_node().unwrap();
                    let kw = e.else_keyword_loc().start() as usize;
                    self.check_indentation(Some(kw), else_body(src, Some(e), scope), false);
                }
            }
        } else if let Some(u) = node.as_unless_node() {
            if u.end_keyword_loc().is_none() {
                return; // modifier
            }
            self.check_indentation(Some(base), stmts_body(src, u.statements(), scope), false);
            if let Some(e) = u.else_clause() {
                let kw = e.else_keyword_loc().start() as usize;
                self.check_indentation(Some(kw), else_body(src, Some(e), scope), false);
            }
        }
    }

    fn on_while(&mut self, node: &Node<'pr>, base: usize) {
        if self.ignored.contains(&range(node)) {
            return;
        }
        let (kw, pred, stmts) = if let Some(w) = node.as_while_node() {
            (w.while_keyword_loc(), w.predicate(), w.statements())
        } else if let Some(w) = node.as_until_node() {
            (w.until_keyword_loc(), w.predicate(), w.statements())
        } else {
            return;
        };
        // `single_line_condition?`.
        if self.line(kw.start() as usize) != self.line(range(&pred).0) {
            return;
        }
        let body = stmts_body(self.src(), stmts, false);
        self.check_indentation(Some(base), body, false);
    }

    /// `CheckAssignment`: `node` assigns (or passes as last argument)
    /// `rhs`.
    fn check_assignment(&mut self, node_start: usize, rhs: Option<Node<'pr>>) {
        // `first_part_of_call_chain`.
        let Some(mut rhs) = rhs else { return };
        while let Some(c) = rhs.as_call_node() {
            match c.receiver() {
                Some(r) => rhs = r,
                None => return,
            }
        }
        let is_if = rhs.as_if_node().is_some() || rhs.as_unless_node().is_some();
        let is_while = rhs.as_while_node().is_some_and(|w| !w.is_begin_modifier())
            || rhs.as_until_node().is_some_and(|w| !w.is_begin_modifier());
        if !is_if && !is_while {
            return;
        }
        let rhs_start = range(&rhs).0;
        let variable_alignment =
            self.cfg.end_align_variable && self.line(rhs_start) <= self.line(node_start);
        let base = if variable_alignment {
            node_start
        } else {
            rhs_start
        };
        if is_if {
            self.on_if(&rhs, base, false);
        } else {
            self.on_while(&rhs, base);
        }
        self.ignored.insert(range(&rhs));
    }

    fn on_send(&mut self, call: &ruby_prism::CallNode<'pr>) {
        // `CheckAssignment#on_send`: the last argument (a block pass is
        // one).
        let block_pass = call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some());
        if !block_pass {
            let last = call.arguments().and_then(|a| a.arguments().iter().last());
            if last.is_some() {
                self.check_assignment(range(&call.as_node()).0, last);
            }
        }
        // `adjacent_def_modifier?`: (send nil? _ (any_def ...)).
        if call.receiver().is_some() || call.is_safe_navigation() || block_pass {
            return;
        }
        let Some(args) = call.arguments() else { return };
        let args: Vec<Node<'pr>> = args.arguments().iter().collect();
        if args.len() != 1 {
            return;
        }
        let Some(def) = args[0].as_def_node() else {
            return;
        };
        let base = if self.cfg.def_end_align_def {
            range(&args[0]).0
        } else {
            self.leftmost_modifier_start(range(&call.as_node()).0)
        };
        let body = node_body(self.src(), def.body(), false);
        self.check_indentation(Some(base), body, false);
        self.ignored.insert(range(&args[0]));
    }

    /// `leftmost_modifier_of(node)` for the send at the top of the stack:
    /// the outermost send it is (transitively) an argument of.
    fn leftmost_modifier_start(&self, start: usize) -> usize {
        let mut start = start;
        let mut i = self.stack.len().checked_sub(1);
        // stack[i] is the send itself.
        while let Some(k) = i {
            let Some(p) = k.checked_sub(1) else { break };
            match self.stack[p].as_call_node() {
                Some(c) if !c.is_safe_navigation() => {
                    start = range(&self.stack[p]).0;
                    i = Some(p);
                }
                _ => break,
            }
        }
        start
    }

    fn on_kwbegin(&mut self, b: &ruby_prism::BeginNode<'pr>, scope: bool) {
        let Some(end) = b.end_keyword_loc() else {
            return;
        };
        let end = end.start() as usize;
        if !begins_its_line(self.file.source, end) {
            return;
        }
        let src = self.src();
        let first = match rescue_ensure(src, b) {
            Some(re) => Some(re),
            None => b
                .statements()
                .and_then(|s| s.body().iter().next())
                .map(|n| single(src, &n, scope)),
        };
        self.check_indentation(Some(end), first, false);
    }

    fn on_rescue_ensure(&mut self, b: &ruby_prism::BeginNode<'pr>) {
        let src = self.src();
        // Parser: (ensure (rescue ...)): `on_ensure`, then `on_rescue`.
        if let Some(ens) = b.ensure_clause() {
            let kw = ens.ensure_keyword_loc().start() as usize;
            let body = stmts_body(src, ens.statements(), false);
            self.check_indentation(Some(kw), body, false);
        }
        if b.rescue_clause().is_some()
            && let Some(e) = b.else_clause()
        {
            let kw = e.else_keyword_loc().start() as usize;
            let body = else_body(src, Some(e), false);
            self.check_indentation(Some(kw), body, false);
        }
    }

    fn self_index(&self, node: &Node<'pr>) -> Option<usize> {
        let t = self.stack.len().checked_sub(1)?;
        let n = &self.stack[t];
        (std::mem::discriminant(n) == std::mem::discriminant(node) && range(n) == range(node))
            .then_some(t)
    }

    /// `in_macro_scope?` at `node`.
    fn here_of(&self, node: &Node<'pr>) -> bool {
        match self.self_index(node) {
            Some(i) => self.heres[i],
            None => self.scope,
        }
    }

    fn assignment(&mut self, node: &Node<'pr>) {
        if let Some(v) = assignment_value(node) {
            self.check_assignment(range(node).0, Some(v));
        }
    }
}

/// The value of a Parser assignment node (`lvasgn` ... `and_asgn`).
fn assignment_value<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! values {
        ($($m:ident),* $(,)?) => {
            $(if let Some(n) = node.$m() { return Some(n.value()); })*
        };
    }
    values!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_multi_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_call_operator_write_node,
        as_call_or_write_node,
        as_call_and_write_node,
        as_index_operator_write_node,
        as_index_or_write_node,
        as_index_and_write_node,
    );
    None
}

/// Ruby's `Integer#/` (floor division).
fn floor_div(a: i64, b: i64) -> i64 {
    let q = a / b;
    if a % b != 0 && ((a < 0) != (b < 0)) {
        q - 1
    } else {
        q
    }
}

/// rubocop-ast's `class_constructor?` for a block's call.
fn class_constructor(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    let Some(recv) = call.receiver() else {
        return false;
    };
    let name = if let Some(c) = recv.as_constant_read_node() {
        c.name().as_slice().to_vec()
    } else if let Some(p) = recv.as_constant_path_node() {
        if p.parent().is_some() {
            return false;
        }
        match p.name() {
            Some(n) => n.as_slice().to_vec(),
            None => return false,
        }
    } else {
        return false;
    };
    let method = call.name().as_slice();
    match name.as_slice() {
        b"Class" | b"Module" | b"Struct" => method == b"new",
        b"Data" => method == b"define",
        _ => false,
    }
}

impl<'a, 'f, 'pr> Visit<'pr> for Checker<'a, 'f, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.here = self.scope;
        self.scopes.push(self.scope);
        self.heres.push(self.here);
        if node.as_statements_node().is_none() {
            self.scope = false;
        }
        self.assignment(&node);
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
        self.heres.pop();
        self.scope = self.scopes.pop().unwrap_or(false);
    }

    fn visit_program_node(&mut self, node: &ruby_prism::ProgramNode<'pr>) {
        self.scope = true;
        ruby_prism::visit_program_node(self, node);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        let base = node.class_keyword_loc().start() as usize;
        let body = node_body(self.src(), node.body(), true);
        if body
            .as_ref()
            .is_none_or(|b| self.line(b.begin) != self.line(base))
        {
            self.check_members(base, body);
        }
        self.scope = true;
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        let base = node.module_keyword_loc().start() as usize;
        let body = node_body(self.src(), node.body(), true);
        if body
            .as_ref()
            .is_none_or(|b| self.line(b.begin) != self.line(base))
        {
            self.check_members(base, body);
        }
        self.scope = true;
        ruby_prism::visit_module_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        let base = node.class_keyword_loc().start() as usize;
        let body = node_body(self.src(), node.body(), true);
        if body
            .as_ref()
            .is_none_or(|b| self.line(b.begin) != self.line(base))
        {
            self.check_members(base, body);
        }
        self.scope = true;
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let here = self.here_of(&node.as_node());
        let mut block_scope = false;
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            block_scope = here || class_constructor(&node.as_node());
            self.on_block(Some(node), b.closing_loc(), b.body(), block_scope);
        }
        self.on_send(node);
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.scope = block_scope;
            self.visit(&b);
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        // The scope was set by the owner (call or super); keep it for the
        // body.
        let n = self.heres.len();
        let s = if n >= 1 { self.heres[n - 1] } else { false };
        self.scope = s;
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        let here = self.here_of(&node.as_node());
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            self.on_block(None, b.closing_loc(), b.body(), here);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.scope = here;
            self.visit(&b);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let here = self.here_of(&node.as_node());
        if let Some(b) = node.block() {
            self.on_block(None, b.closing_loc(), b.body(), here);
            self.scope = here;
            self.visit_block_node(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let here = self.here_of(&node.as_node());
        self.on_block(None, node.closing_loc(), node.body(), here);
        self.scope = here;
        ruby_prism::visit_lambda_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if !self.ignored.contains(&range(&node.as_node())) {
            let base = node.def_keyword_loc().start() as usize;
            let body = node_body(self.src(), node.body(), false);
            self.check_indentation(Some(base), body, false);
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &ruby_prism::BeginNode<'pr>) {
        let here = self.here_of(&node.as_node());
        let kw = node.begin_keyword_loc().is_some();
        if kw {
            self.on_kwbegin(node, here);
        }
        self.on_rescue_ensure(node);
        let plain = node.rescue_clause().is_none() && node.ensure_clause().is_none();
        self.scope = kw && plain && here;
        ruby_prism::visit_begin_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let kw = node.keyword_loc().start() as usize;
        let body = stmts_body(self.src(), node.statements(), false);
        self.check_indentation(Some(kw), body, false);
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        let kw = node.keyword_loc().start() as usize;
        let body = Some(single(self.src(), &node.rescue_expression(), false));
        self.check_indentation(Some(kw), body, false);
        ruby_prism::visit_rescue_modifier_node(self, node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        let here = self.here_of(&node.as_node());
        let close = node.closing_loc().start() as usize;
        if begins_its_line(self.file.source, close) {
            let open = node.opening_loc().start() as usize;
            let ls = line_start_of(self.file.source, open);
            let first_non_space = self.src()[ls..]
                .iter()
                .position(|&b| !super::util::is_space(b))
                .map_or(open, |p| ls + p);
            let first = paren_body(node.body())
                .into_iter()
                .next()
                .map(|n| single(self.src(), &n, here));
            self.check_indentation(Some(first_non_space), first, false);
        }
        self.scope = here;
        ruby_prism::visit_parentheses_node(self, node);
    }

    /// `^(expr)`: Parser's `pin(begin(expr))`, a parenthesized `begin`.
    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        let here = self.here_of(&node.as_node());
        let close = node.rparen_loc().start() as usize;
        if begins_its_line(self.file.source, close) {
            let open = node.lparen_loc().start() as usize;
            let ls = line_start_of(self.file.source, open);
            let first_non_space = self.src()[ls..]
                .iter()
                .position(|&b| !super::util::is_space(b))
                .map_or(open, |p| ls + p);
            let first = Some(single(self.src(), &node.expression(), here));
            self.check_indentation(Some(first_non_space), first, false);
        }
        self.scope = here;
        ruby_prism::visit_pinned_expression_node(self, node);
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        let kw = node.for_keyword_loc().start() as usize;
        let body = stmts_body(self.src(), node.statements(), false);
        self.check_indentation(Some(kw), body, false);
        ruby_prism::visit_for_node(self, node);
    }

    fn visit_while_node(&mut self, node: &ruby_prism::WhileNode<'pr>) {
        if !node.is_begin_modifier() {
            self.on_while(&node.as_node(), range(&node.as_node()).0);
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &ruby_prism::UntilNode<'pr>) {
        if !node.is_begin_modifier() {
            self.on_while(&node.as_node(), range(&node.as_node()).0);
        }
        ruby_prism::visit_until_node(self, node);
    }

    fn visit_case_node(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        let src = self.src();
        let mut last_kw = None;
        for c in node.conditions().iter() {
            if let Some(w) = c.as_when_node() {
                let kw = w.when_keyword_loc().start() as usize;
                last_kw = Some(kw);
                self.check_indentation(Some(kw), stmts_body(src, w.statements(), false), false);
            }
        }
        self.check_indentation(last_kw, else_body(src, node.else_clause(), false), false);
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_case_match_node(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        let src = self.src();
        let mut last_kw = None;
        for c in node.conditions().iter() {
            if let Some(w) = c.as_in_node() {
                let kw = w.in_keyword_loc().start() as usize;
                last_kw = Some(kw);
                self.check_indentation(Some(kw), stmts_body(src, w.statements(), false), false);
            }
        }
        self.check_indentation(last_kw, else_body(src, node.else_clause(), false), false);
        ruby_prism::visit_case_match_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let here = self.here_of(&node.as_node());
        self.on_if(&node.as_node(), range(&node.as_node()).0, here);
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        let here = self.here_of(&node.as_node());
        self.on_if(&node.as_node(), range(&node.as_node()).0, here);
        self.scope =
            here && super::util::ParserEq::for_file(self.file).condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = here;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.else_clause() {
            self.visit(&s.as_node());
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let owner = match self.self_index(&node.as_node()) {
            Some(i) => i.checked_sub(1),
            None => self.stack.len().checked_sub(1),
        };
        self.scope = owner.is_some_and(|i| {
            let o = &self.stack[i];
            (o.as_if_node().is_some() || o.as_unless_node().is_some()) && self.heres[i]
        });
        ruby_prism::visit_else_node(self, node);
    }
}
