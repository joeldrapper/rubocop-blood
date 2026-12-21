//! `Lint/OutOfRangeRegexpRef`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) walks the file in Parser's order, keeping
//! `@valid_ref`, the capture count of the last regexp literal that took
//! part in a match (0 at the start; `nil` once a match it can't see may
//! have happened, which silences it), and flags every `$N` (`nth_ref`)
//! with `N` above it. Parser-vs-Prism mapping:
//!
//! * `match_with_lvasgn` (`on_match_with_lvasgn`, before its children):
//!   Parser builds it for every binary `=~` whose receiver is a *static*
//!   regexp (`Builder#static_regexp_node`: every part a `str`; below Ruby
//!   3.3 also a `begin` holding only static strings, so `/a#{}/` and
//!   `/a#{"b"}/` count there) =
//!   a Prism CallNode `=~` with no call operator and such a receiver
//!   (with named captures Prism wraps it in a MatchWriteNode). It runs
//!   `check_regexp` on the receiver and no `after_send`.
//! * `after_send`/`after_csend` (restricted to `REGEXP_CAPTURE_METHODS`, after
//!   the send's own children) = a Prism CallNode, run after its receiver
//!   and arguments (a block-pass is an argument) and before a literal
//!   block, which Parser's `block` node visits after the send. The sends
//!   Parser nests in operator assignments (`a[i] ||= v` is `(or_asgn (send
//!   a :[] i) v)`, `a.m += v`) = Prism's Index*/Call*WriteNodes, run before
//!   their value.
//! * `first_argument` = Prism's first argument, or the block-pass
//!   (BlockArgumentNode) when there is none. `basic_literal?` = `str`
//!   (StringNode, `__FILE__`), `int` (IntegerNode, `__LINE__`), `float`,
//!   `rational`, `complex`, `sym` (SymbolNode), `true`, `false`, `nil`;
//!   `str_type?` = StringNode or `__FILE__` (a multi-line string is a
//!   `dstr`, which ends the same way).
//! * `regexp_type?` = RegularExpressionNode / InterpolatedRegularExpressionNode
//!   (plus Match(Last)Line nodes inside a pattern, whose Parser
//!   `match_current_line` holds a `regexp` `each_descendant` finds);
//!   `interpolation?` = a `#{}` part (EmbeddedStatementsNode); a `#@ivar` part
//!   (EmbeddedVariableNode) is not one, and its Parser child's source is the
//!   variable without the `#`.
//! * `on_when` = WhenNode, before its conditions. `on_in_pattern` = InNode,
//!   whose `pattern` Prism wraps in an IfNode/UnlessNode for a guard; Parser
//!   visits pattern, guard, body in that order.
//! * Parser's `unless` is `(if cond else_body body)`, so its else branch is
//!   visited before its body (Prism's UnlessNode has them in source order).
//! * `on_nth_ref` = NumberedReferenceReadNode.
//!
//! `check_regexp` counts capture groups with regexp_parser on the regexp's
//! source (interpolations blanked, `x` from the regopt): named groups if
//! any, else plain ones, and 0 when regexp_parser raises. [`capture_counts`]
//! reproduces its scanner and the tree its parser builds for that, quirks
//! included (see there); it was fuzzed against regexp_parser 2.13.4 on
//! ~560k generated regexps, Ruby-valid and not, with 0 differences on the
//! Ruby-valid ones (see there for the two checks not reproduced).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Lint/OutOfRangeRegexpRef";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OutOfRangeRegexpRef),
    notes: "0 diffs: spec corpus (52 offenses), 5 real repos own + default config (2), Parser-order stress files at Ruby 3.2 and 3.3 (98). No options, no autocorrect. regexp_parser 2.13.4's capture counting reproduced natively (scanner + parser tree, its quirks included), fuzzed on ~560k regexps.",
};

const REGEXP_RECEIVER_METHODS: &[&[u8]] = &[b"=~", b"===", b"match"];
const REGEXP_ARGUMENT_METHODS: &[&[u8]] = &[
    b"=~",
    b"match",
    b"grep",
    b"gsub",
    b"gsub!",
    b"sub",
    b"sub!",
    b"[]",
    b"slice",
    b"slice!",
    b"index",
    b"rindex",
    b"scan",
    b"partition",
    b"rpartition",
    b"start_with?",
    b"end_with?",
];

fn restricted(name: &[u8]) -> bool {
    REGEXP_RECEIVER_METHODS.contains(&name) || REGEXP_ARGUMENT_METHODS.contains(&name)
}

pub struct OutOfRangeRegexpRef;

pub struct Cfg {
    /// Parser below Ruby 3.3 also takes a `begin` of static strings as static.
    static_begin: bool,
}

impl super::NativeCop for OutOfRangeRegexpRef {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            static_begin: config.target_ruby_version() < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Only an `nth_ref` is ever flagged, and the walk has no other
        // output: without one there is nothing to walk for.
        if file
            .nodes()
            .ids_of(super::nodes::Kind::NumberedReferenceReadNode)
            .is_empty()
        {
            return vec![];
        }
        let mut w = Walker {
            source: file.source,
            static_begin: self.static_begin,
            valid_ref: Some(0),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A Parser `regexp` node as `check_regexp` reads it.
struct RegexpLit<'pr> {
    /// The parts between the delimiters (Parser's children but the regopt).
    parts: Vec<Node<'pr>>,
    /// The single content range of a non-interpolated literal.
    content: Option<(usize, usize)>,
    extended: bool,
}

fn regexp_lit<'pr>(node: &Node<'pr>) -> Option<RegexpLit<'pr>> {
    if let Some(r) = node.as_regular_expression_node() {
        let l = r.content_loc();
        return Some(RegexpLit {
            parts: vec![],
            content: Some((l.start() as usize, l.end() as usize)),
            extended: r.is_extended(),
        });
    }
    if let Some(r) = node.as_interpolated_regular_expression_node() {
        return Some(RegexpLit {
            parts: r.parts().iter().collect(),
            content: None,
            extended: r.is_extended(),
        });
    }
    None
}

/// `regexp_lit`, also for the regexps of Parser's `match_current_line`.
fn pattern_regexp_lit<'pr>(node: &Node<'pr>) -> Option<RegexpLit<'pr>> {
    if let Some(r) = node.as_match_last_line_node() {
        let l = r.content_loc();
        return Some(RegexpLit {
            parts: vec![],
            content: Some((l.start() as usize, l.end() as usize)),
            extended: r.is_extended(),
        });
    }
    if let Some(r) = node.as_interpolated_match_last_line_node() {
        return Some(RegexpLit {
            parts: r.parts().iter().collect(),
            content: None,
            extended: r.is_extended(),
        });
    }
    regexp_lit(node)
}

fn is_regexp(node: &Node<'_>) -> bool {
    node.as_regular_expression_node().is_some()
        || node.as_interpolated_regular_expression_node().is_some()
}

/// `Builder#static_string` on a `begin`'s children.
fn static_statements(body: Option<Node<'_>>, src: &[u8]) -> bool {
    match body {
        None => true,
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().all(|n| static_string(&n, src)),
            None => static_string(&b, src),
        },
    }
}

fn static_string(node: &Node<'_>, src: &[u8]) -> bool {
    if let Some(s) = node.as_string_node() {
        // A string spanning lines is a `dstr` in Parser.
        let l = s.location();
        return !src[l.start() as usize..l.end() as usize].contains(&b'\n');
    }
    if let Some(p) = node.as_parentheses_node() {
        return static_statements(p.body(), src);
    }
    false
}

/// `Builder#static_regexp_node`: whether `a =~ b` is a `match_with_lvasgn`.
/// From Ruby 3.3 on (`@parser.version >= 33`, and Prism's translation) every
/// part must be a `str`.
fn static_regexp(node: &Node<'_>, src: &[u8], static_begin: bool) -> bool {
    if node.as_regular_expression_node().is_some() {
        return true;
    }
    let Some(r) = node.as_interpolated_regular_expression_node() else {
        return false;
    };
    r.parts().iter().all(|p| {
        if p.as_string_node().is_some() {
            true
        } else if let Some(e) = p.as_embedded_statements_node().filter(|_| static_begin) {
            static_statements(e.statements().map(|s| s.as_node()), src)
        } else {
            false
        }
    })
}

fn is_basic_literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::SourceFileNode { .. }
            | Node::IntegerNode { .. }
            | Node::SourceLineNode { .. }
            | Node::FloatNode { .. }
            | Node::RationalNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::SymbolNode { .. }
            | Node::TrueNode { .. }
            | Node::FalseNode { .. }
            | Node::NilNode { .. }
    )
}

fn is_str(node: &Node<'_>) -> bool {
    node.as_string_node().is_some() || node.as_source_file_node().is_some()
}

struct Walker<'s> {
    /// Regexp text is taken as Parser's buffer holds it (re-encoded to UTF-8).
    source: &'s crate::source::SourceFile,
    static_begin: bool,
    valid_ref: Option<u32>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn buffer(&self, b: usize, e: usize) -> String {
        let mut out = Vec::new();
        self.source.buffer_bytes(b, e, &mut out);
        String::from_utf8_lossy(&out).into_owned()
    }

    /// `check_regexp`: the count it assigns, or `None` for interpolation.
    fn check_regexp(&mut self, lit: &RegexpLit<'_>) -> Option<u32> {
        let source = match lit.content {
            Some((b, e)) => self.buffer(b, e),
            None => {
                let mut s = String::new();
                for p in &lit.parts {
                    if p.as_embedded_statements_node().is_some() {
                        return None;
                    }
                    let l = match p.as_embedded_variable_node() {
                        Some(v) => v.variable().location(),
                        None => p.location(),
                    };
                    s.push_str(&self.buffer(l.start() as usize, l.end() as usize));
                }
                s
            }
        };
        let count = match capture_counts(&source, lit.extended) {
            Some((named, _)) if named > 0 => named,
            Some((_, numbered)) => numbered,
            None => 0,
        } as u32;
        self.valid_ref = Some(count);
        Some(count)
    }

    fn check_node(&mut self, node: &Node<'_>) -> Option<u32> {
        let lit = regexp_lit(node)?;
        self.check_regexp(&lit)
    }

    /// `after_send` for a send named `name`.
    fn after_send(&mut self, name: &[u8], receiver: Option<Node<'_>>, first: Option<Node<'_>>) {
        let regexp_receiver = receiver.as_ref().is_some_and(is_regexp);
        if first
            .as_ref()
            .is_some_and(|f| is_basic_literal(f) && !is_str(f) && !regexp_receiver)
        {
            return;
        }
        self.valid_ref = None;
        match first {
            Some(f) if is_regexp(&f) && REGEXP_ARGUMENT_METHODS.contains(&name) => {
                self.check_node(&f);
            }
            _ => {
                if regexp_receiver {
                    self.check_node(&receiver.unwrap());
                }
            }
        }
    }

    fn set_max(&mut self, regexps: Vec<RegexpLit<'_>>) {
        let mut max = None;
        for r in &regexps {
            if let Some(c) = self.check_regexp(r) {
                max = max.max(Some(c));
            }
        }
        self.valid_ref = max;
    }
}

fn first_argument<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Option<Node<'pr>> {
    args.and_then(|a| a.arguments().iter().next())
        .or_else(|| block.filter(|b| b.as_block_argument_node().is_some()))
}

/// Collects `each_descendant(:regexp)` of a pattern.
struct RegexpCollector<'pr> {
    found: Vec<RegexpLit<'pr>>,
}

impl<'pr> Visit<'pr> for RegexpCollector<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if let Some(r) = pattern_regexp_lit(&node) {
            self.found.push(r);
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if let Some(r) = pattern_regexp_lit(&node) {
            self.found.push(r);
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        if name == b"=~"
            && node.call_operator_loc().is_none()
            && node
                .receiver()
                .is_some_and(|r| static_regexp(&r, &self.source.raw, self.static_begin))
        {
            // match_with_lvasgn
            self.check_node(&node.receiver().unwrap());
            ruby_prism::visit_call_node(self, node);
            return;
        }
        if !restricted(name) {
            ruby_prism::visit_call_node(self, node);
            return;
        }
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        let block = node.block();
        if let Some(b) = block
            .as_ref()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            self.visit(b);
        }
        self.after_send(
            name,
            node.receiver(),
            first_argument(node.arguments(), node.block()),
        );
        if let Some(b) = block.filter(|b| b.as_block_argument_node().is_none()) {
            self.visit(&b);
        }
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.visit_block_argument_node(&b);
        }
        self.after_send(
            b"[]",
            node.receiver(),
            first_argument(node.arguments(), node.block().map(|b| b.as_node())),
        );
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.visit_block_argument_node(&b);
        }
        self.after_send(
            b"[]",
            node.receiver(),
            first_argument(node.arguments(), node.block().map(|b| b.as_node())),
        );
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            self.visit_block_argument_node(&b);
        }
        self.after_send(
            b"[]",
            node.receiver(),
            first_argument(node.arguments(), node.block().map(|b| b.as_node())),
        );
        self.visit(&node.value());
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if restricted(node.read_name().as_slice()) {
            self.after_send(node.read_name().as_slice(), node.receiver(), None);
        }
        self.visit(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if restricted(node.read_name().as_slice()) {
            self.after_send(node.read_name().as_slice(), node.receiver(), None);
        }
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if restricted(node.read_name().as_slice()) {
            self.after_send(node.read_name().as_slice(), node.receiver(), None);
        }
        self.visit(&node.value());
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        let regexps = node
            .conditions()
            .iter()
            .filter_map(|c| regexp_lit(&c))
            .collect();
        self.set_max(regexps);
        ruby_prism::visit_when_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        let mut pattern = node.pattern();
        let mut guard = None;
        if let Some(i) = pattern.as_if_node() {
            guard = Some(i.predicate());
            if let Some(p) = i.statements().and_then(|s| s.body().iter().next()) {
                pattern = p;
            }
        } else if let Some(u) = pattern.as_unless_node() {
            guard = Some(u.predicate());
            if let Some(p) = u.statements().and_then(|s| s.body().iter().next()) {
                pattern = p;
            }
        }
        let regexps = if let Some(r) = regexp_lit(&pattern) {
            vec![r]
        } else {
            let mut c = RegexpCollector { found: vec![] };
            ruby_prism::Visit::visit(&mut c, &pattern);
            // `each_descendant` excludes the pattern itself.
            if pattern_regexp_lit(&pattern).is_some() {
                c.found.remove(0);
            }
            c.found
        };
        self.set_max(regexps);
        self.visit(&pattern);
        if let Some(g) = guard {
            self.visit(&g);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_numbered_reference_read_node(
        &mut self,
        node: &ruby_prism::NumberedReferenceReadNode<'pr>,
    ) {
        let backref = node.number();
        let Some(valid) = self.valid_ref else {
            return;
        };
        if backref <= valid {
            return;
        }
        let count = if valid == 0 {
            "no".to_string()
        } else {
            valid.to_string()
        };
        let group = if valid == 1 { "group" } else { "groups" };
        let message =
            format!("${backref} is out of range ({count} regexp capture {group} detected).");
        let l = node.location();
        let (b, e) = (l.start() as usize, l.end() as usize);
        if !self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            self.offenses
                .push(offense(COP_NAME, Severity::Warning, message, b, e, None));
        }
    }
}

/// regexp_parser's (2.13) capture groups in `source` (the
/// `Regexp::Parser.parse(source, options:)` tree's `capturing?`
/// expressions, as `RegexpNode#each_capture` counts them): `(named,
/// numbered)`, or `None` where it raises. `extended` is the `x` option.
///
/// The scanning follows regexp_parser's scanner, not Onigmo: `(?#...)` ends
/// at the first `)`; `[]` is an empty set; `\c`, `\C-` and `\M-` take the next
/// character (or escape) with them; free-spacing is one flag that
/// `(?x)`/`(?-x)` set at the nearest `(?opts:...)` level (only `-...` after
/// the last `-` can clear it) and a `(?opts:...)` group restores when it
/// closes. Its tokens then build the tree as `Regexp::Parser` does
/// ([`Tree`]), with the errors it raises: a quantifier without a target or
/// on an options switch, a third conditional branch, and its handling of a
/// conditional closed inside a group inside another conditional (the outer
/// conditional becomes the current node, until a group or set closes).
/// Scanner errors reproduced: an
/// unclosed group, set or comment, an unmatched `)`, an invalid group
/// option or condition (after a conditional's condition, it reads any
/// further `1)`, `<name>)` as more of it), an empty group name, an unknown POSIX class, a
/// `\x` without a hex digit, a trailing `\`, and any control or meta escape
/// when the source's last byte is not ASCII (a regexp_parser bug).
/// Not reproduced (Ruby rejects these too): its check of `\p{...}` names
/// against its own property list, and of a relative backreference
/// (`\k<-1>`) to a group that doesn't exist.
pub(crate) fn capture_counts(source: &str, extended: bool) -> Option<(usize, usize)> {
    let c: Vec<char> = source.chars().collect();
    // The scanner's check on a control or meta escape reads the last byte of
    // the whole source (`data.last`, signed): it raises when that is not ASCII.
    let high = source.as_bytes().last().is_some_and(|&b| b >= 0x80);
    let n = c.len();
    let mut i = 0;
    let mut free_spacing = extended;
    // (free_spacing, depth) of each open `(?opts:` group, over the root.
    let mut spacing: Vec<(bool, i64)> = vec![(extended, 0)];
    let mut depth: i64 = 0;
    let mut conditionals: Vec<i64> = vec![];
    let mut t = Tree::new();
    while i < n {
        match c[i] {
            '\\' => {
                i = skip_escape(&c, i + 1, high)?;
                t.leaf(false)?;
            }
            '[' => {
                i = skip_set(&c, i + 1, high)?;
                // `open_set` nests the set and `close_set` is
                // `decrease_nesting`, which makes `nesting.last` the node.
                t.open(Kind::Set)?;
                t.decrease_nesting()?;
            }
            '#' if free_spacing => {
                while i < n && c[i] != '\n' {
                    i += 1;
                }
                i += 1;
                t.leaf(true)?;
            }
            ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c' if free_spacing => {
                while i < n && matches!(c[i], ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c') {
                    i += 1;
                }
                t.leaf(true)?;
            }
            '|' => {
                if conditionals.last() == Some(&depth) {
                    t.separator()?;
                } else {
                    t.alternation()?;
                }
                i += 1;
            }
            '*' | '+' | '?' => {
                t.quantify()?;
                i += 1;
            }
            '{' if interval_end(&c, i + 1).is_some() => {
                t.quantify()?;
                i = interval_end(&c, i + 1).unwrap();
            }
            '(' => {
                if c.get(i + 1) != Some(&'?') {
                    depth += 1;
                    t.open(Kind::Group(Some(false)))?;
                    i += 1;
                    continue;
                }
                let at = |k: usize| c.get(i + k).copied();
                match at(2) {
                    Some('#') => {
                        let close = (i + 3..n).find(|&k| c[k] == ')')?;
                        t.leaf(true)?;
                        i = close + 1;
                    }
                    Some('(') => {
                        depth += 1;
                        conditionals.push(depth);
                        t.conditional_open()?;
                        // The scanner's condition machine keeps taking
                        // conditions until something else follows, and the
                        // lexer merges them all into one condition token.
                        let mut close = condition_end(&c, i + 3)?;
                        let mut start = i + 3;
                        loop {
                            if c[start..close].iter().all(|&ch| ch == '0') {
                                return None;
                            }
                            start = close + 1;
                            match condition_end(&c, start) {
                                Some(next) => close = next,
                                None => break,
                            }
                        }
                        t.condition()?;
                        i = start;
                    }
                    Some('=' | '!' | ':' | '>' | '~') => {
                        depth += 1;
                        t.open(Kind::Group(None))?;
                        i += 3;
                    }
                    Some('<') if matches!(at(3), Some('=' | '!')) => {
                        depth += 1;
                        t.open(Kind::Group(None))?;
                        i += 4;
                    }
                    Some(q @ ('<' | '\'')) => {
                        let close_ch = if q == '<' { '>' } else { '\'' };
                        let first = at(3)?;
                        // An empty name, or one starting with a digit or `-`.
                        if first == close_ch || first.is_ascii_digit() || first == '-' {
                            return None;
                        }
                        let close = (i + 3..n).find(|&k| c[k] == close_ch)?;
                        depth += 1;
                        t.open(Kind::Group(Some(true)))?;
                        i = close + 1;
                    }
                    _ => {
                        // group options: `(?` [^!#'():<=>~]+ `:`?
                        let start = i + 2;
                        let mut k = start;
                        while k < n && !"!#'():<=>~".contains(c[k]) {
                            k += 1;
                        }
                        let local = c.get(k) == Some(&':');
                        let body: String = c[start..k].iter().collect();
                        if !valid_options(&body) {
                            return None;
                        }
                        depth += 1;
                        let (positive, negative) = split_options(&body);
                        if positive.contains('x') {
                            free_spacing = true;
                        }
                        if negative.is_some_and(|neg| neg.contains('x')) {
                            free_spacing = false;
                        }
                        if local {
                            spacing.push((free_spacing, depth));
                            t.open(Kind::Group(None))?;
                            i = k + 1;
                        } else {
                            spacing.last_mut()?.0 = free_spacing;
                            t.open(Kind::Switch)?;
                            i = k;
                        }
                    }
                }
            }
            ')' => {
                depth -= 1;
                if conditionals.last() == Some(&(depth + 1)) {
                    conditionals.pop();
                    t.conditional_close()?;
                } else if depth >= 0 {
                    if spacing.len() > 1 && spacing.last()?.1 == depth + 1 {
                        spacing.pop();
                        free_spacing = spacing.last()?.0;
                    }
                    t.decrease_nesting()?;
                } else {
                    return None;
                }
                i += 1;
            }
            _ => {
                t.leaf(false)?;
                i += 1;
            }
        }
    }
    if depth > 0 {
        return None;
    }
    Some(t.captures())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Root,
    /// A group; `Some(named)` when it captures.
    Group(Option<bool>),
    /// An options switch `(?i)`: "Can not quantify an option switch".
    Switch,
    /// A character set (its members don't matter here).
    Set,
    Alternation,
    /// An alternative or a conditional branch (a `Sequence`).
    Seq,
    Conditional,
    Condition,
    /// Any other expression; `true` for free space and `(?#...)` comments
    /// (`decorative?`).
    Leaf(bool),
}

/// The expression tree `Regexp::Parser` builds, as far as counting
/// captures and its errors need: `node`, `nesting` and
/// `conditional_nesting` as the parser keeps them.
struct Tree {
    kinds: Vec<Kind>,
    children: Vec<Vec<usize>>,
    node: Option<usize>,
    nesting: Vec<usize>,
    conditional_nesting: Vec<usize>,
}

impl Tree {
    fn new() -> Tree {
        Tree {
            kinds: vec![Kind::Root],
            children: vec![vec![]],
            node: Some(0),
            nesting: vec![0],
            conditional_nesting: vec![],
        }
    }

    fn add(&mut self, kind: Kind) -> usize {
        self.kinds.push(kind);
        self.children.push(vec![]);
        self.kinds.len() - 1
    }

    /// `to << exp`: a SequenceOperation or conditional appends to its last
    /// expression; `nil << exp` and a leaf's `<<` raise NoMethodError.
    fn append(&mut self, to: Option<usize>, exp: usize) -> Option<()> {
        let to = to?;
        match self.kinds[to] {
            Kind::Alternation | Kind::Conditional => {
                let last = *self.children[to].last()?;
                self.append(Some(last), exp)
            }
            Kind::Leaf(_) | Kind::Condition => None,
            _ => {
                self.children[to].push(exp);
                Some(())
            }
        }
    }

    fn leaf(&mut self, decorative: bool) -> Option<()> {
        let e = self.add(Kind::Leaf(decorative));
        self.append(self.node, e)
    }

    fn nest(&mut self, e: usize) -> Option<()> {
        self.nesting.push(e);
        self.append(self.node, e)?;
        self.node = Some(e);
        Some(())
    }

    fn open(&mut self, kind: Kind) -> Option<()> {
        let e = self.add(kind);
        self.nest(e)
    }

    fn decrease_nesting(&mut self) -> Option<()> {
        while self
            .nesting
            .last()
            .is_some_and(|&n| self.kinds[n] == Kind::Alternation)
        {
            self.nesting.pop();
            self.node = self.nesting.last().copied();
        }
        self.nesting.pop();
        let node = *self.nesting.last()?;
        self.node = Some(node);
        if let Some(&last) = self.children[node]
            .last()
            .filter(|&&l| self.kinds[l] == Kind::Alternation)
        {
            self.node = Some(last);
        }
        Some(())
    }

    fn conditional_open(&mut self) -> Option<()> {
        let e = self.add(Kind::Conditional);
        self.conditional_nesting.push(e);
        self.nest(e)
    }

    fn add_branch(&mut self, cond: usize) -> Option<usize> {
        let branches = self.children[cond]
            .iter()
            .filter(|&&e| self.kinds[e] == Kind::Seq)
            .count();
        if branches == 2 {
            return None; // TooManyBranches
        }
        let b = self.add(Kind::Seq);
        self.children[cond].push(b);
        Some(b)
    }

    fn condition(&mut self) -> Option<()> {
        let cond = *self.conditional_nesting.last()?;
        let kinds = &self.kinds;
        self.children[cond].retain(|&e| kinds[e] != Kind::Condition);
        let e = self.add(Kind::Condition);
        self.children[cond].insert(0, e);
        self.add_branch(cond).map(|_| ())
    }

    fn separator(&mut self) -> Option<()> {
        let cond = *self.conditional_nesting.last()?;
        let b = self.add_branch(cond)?;
        self.node = Some(b);
        Some(())
    }

    fn conditional_close(&mut self) -> Option<()> {
        self.conditional_nesting.pop();
        self.decrease_nesting()?;
        self.node = match self.conditional_nesting.last() {
            Some(&c) => Some(c),
            None => self.nesting.last().copied(),
        };
        Some(())
    }

    /// `sequence_operation(Alternation, token)`.
    fn alternation(&mut self) -> Option<()> {
        let node = self.node?;
        if self.kinds[node] != Kind::Alternation {
            let alt = self.add(Kind::Alternation);
            let seq = self.add(Kind::Seq);
            self.children[alt].push(seq);
            self.children[seq] = std::mem::take(&mut self.children[node]);
            self.nest(alt)?;
        }
        let alt = self.node?;
        let seq = self.add(Kind::Seq);
        self.children[alt].push(seq);
        Some(())
    }

    /// `extract_quantifier_target(...)` and `quantify` on it.
    fn quantify(&mut self) -> Option<()> {
        let mut at = self.node?;
        let target = loop {
            let t = *self.children[at]
                .iter()
                .rev()
                .find(|&&e| self.kinds[e] != Kind::Leaf(true))?;
            if self.kinds[t] == Kind::Seq {
                at = t;
            } else {
                break t;
            }
        };
        if self.kinds[target] == Kind::Switch {
            return None;
        }
        // A quantified target gets wrapped in an implicit passive group,
        // which changes no capture count.
        Some(())
    }

    fn captures(&self) -> (usize, usize) {
        let (mut named, mut numbered) = (0, 0);
        let mut stack = vec![0];
        while let Some(e) = stack.pop() {
            match self.kinds[e] {
                Kind::Group(Some(true)) => named += 1,
                Kind::Group(Some(false)) => numbered += 1,
                _ => {}
            }
            stack.extend(self.children[e].iter().copied());
        }
        (named, numbered)
    }
}

/// The `)` ending a conditional's condition that starts at `i`: `<name>`,
/// `'name'` (possibly empty) or a (negative) number, as the scanner accepts.
fn condition_end(c: &[char], i: usize) -> Option<usize> {
    let close = match *c.get(i)? {
        q @ ('<' | '\'') => {
            let close_ch = if q == '<' { '>' } else { '\'' };
            let first = *c.get(i + 1)?;
            if first != close_ch && (first.is_ascii_digit() || "-!=".contains(first)) {
                return None;
            }
            (i + 1..c.len()).find(|&k| c[k] == close_ch)? + 1
        }
        _ => {
            let mut k = i;
            if c.get(k) == Some(&'-') {
                k += 1;
            }
            let s = k;
            while c.get(k).is_some_and(|d| d.is_ascii_digit()) {
                k += 1;
            }
            if k == s {
                return None;
            }
            k
        }
    };
    (c.get(close) == Some(&')')).then_some(close)
}

/// The end of an interval quantifier (`{n}`, `{n,}`, `{,m}`, `{n,m}`, plus
/// a `?` or `+`) whose `{` is just before `i`; any other `{` is a literal.
fn interval_end(c: &[char], mut i: usize) -> Option<usize> {
    let digits = |i: &mut usize| {
        let s = *i;
        while c.get(*i).is_some_and(|d| d.is_ascii_digit()) {
            *i += 1;
        }
        *i > s
    };
    let min = digits(&mut i);
    let mut max = false;
    if c.get(i) == Some(&',') {
        i += 1;
        max = digits(&mut i);
    }
    if !(min || max) || c.get(i) != Some(&'}') {
        return None;
    }
    i += 1;
    if matches!(c.get(i), Some('?' | '+')) {
        i += 1;
    }
    Some(i)
}

/// The scanner's check on a group option's text after `(?`:
/// `/([^\-mixdau:]|^$)|-.*([dau])/` must not match.
fn valid_options(body: &str) -> bool {
    !body.is_empty()
        && body.chars().all(|ch| "-mixdau".contains(ch))
        && body
            .find('-')
            .is_none_or(|d| !body[d..].chars().any(|ch| "dau".contains(ch)))
}

/// `/\(\?([mixdau]*)(-(?:[mix]*))*(:)?/`'s `$1` and `$2` (the last `-...`).
fn split_options(body: &str) -> (&str, Option<&str>) {
    let d = body.find('-').unwrap_or(body.len());
    let positive = &body[..d];
    let negative = body[d..].rfind('-').map(|r| &body[d + r..]);
    (positive, negative)
}

/// Skips the escape whose `\` is just before `i`. `\c`/`\C-` take the
/// next character (or escaped character), or a `\M-` and the character
/// after it; `\M-` likewise with a `\c`/`\C-`.
fn skip_escape(c: &[char], i: usize, high: bool) -> Option<usize> {
    let at = |k: usize| c.get(k).copied();
    // The character a control or meta escape applies to: an escaped
    // character, or a plain one.
    let target = |k: usize| -> Option<usize> {
        match at(k)? {
            '\\' => at(k + 1).map(|_| k + 2),
            _ => Some(k + 1),
        }
    };
    let starts = |k: usize, s: &str| s.chars().enumerate().all(|(j, ch)| at(k + j) == Some(ch));
    match at(i)? {
        'c' | 'C' if at(i) == Some('c') || at(i + 1) == Some('-') => {
            if high {
                return None;
            }
            let k = if at(i) == Some('c') { i + 1 } else { i + 2 };
            if starts(k, "\\M-") {
                target(k + 3)
            } else {
                target(k)
            }
        }
        'M' if at(i + 1) == Some('-') => {
            if high {
                return None;
            }
            let k = i + 2;
            if starts(k, "\\c") {
                target(k + 2)
            } else if starts(k, "\\C-") {
                target(k + 3)
            } else {
                target(k)
            }
        }
        // `\x` takes one or two hex digits.
        'x' => at(i + 1).filter(char::is_ascii_hexdigit).map(|_| i + 2),
        _ => Some(i + 1),
    }
}

/// Skips a character set whose `[` is just before `i`, nested sets and
/// POSIX classes included.
fn skip_set(c: &[char], mut i: usize, high: bool) -> Option<usize> {
    if c.get(i) == Some(&'^') {
        i += 1;
    }
    while i < c.len() {
        match c[i] {
            '\\' => i = skip_escape(c, i + 1, high)?,
            ']' => return Some(i + 1),
            '[' => {
                if let Some(end) = (c.get(i + 1) == Some(&':'))
                    .then(|| posix_class_end(c, i + 2))
                    .flatten()
                {
                    i = end.ok()?;
                    continue;
                }
                i = skip_set(c, i + 1, high)?;
            }
            _ => i += 1,
        }
    }
    None
}

/// Where `[:` at `i - 2` starts a POSIX class (`[:` `^`? `[^\[\]]*` `:]`):
/// its end, or `Err` for a name regexp_parser doesn't know.
fn posix_class_end(c: &[char], i: usize) -> Option<Result<usize, ()>> {
    let mut k = i;
    while k + 1 < c.len() && c[k] != '[' && c[k] != ']' {
        if c[k] == ':' && c[k + 1] == ']' {
            let name: String = c[i..k].iter().collect();
            let name = name.strip_prefix('^').unwrap_or(&name);
            const POSIX: &[&str] = &[
                "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print",
                "punct", "space", "upper", "word", "xdigit",
            ];
            return Some(if POSIX.contains(&name) {
                Ok(k + 2)
            } else {
                Err(())
            });
        }
        k += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::capture_counts;

    #[test]
    fn counts_like_regexp_parser() {
        let cases: &[(&str, bool, Option<(usize, usize)>)] = &[
            ("(foo)(bar)", false, Some((0, 2))),
            ("(?<foo>FOO)(BAR)", false, Some((1, 1))),
            ("(?:a)(?=b)(?<=c)(?<!d)(?!e)(?>f)(?~g)", false, Some((0, 0))),
            ("[(]\\((a)", false, Some((0, 1))),
            ("[](b)]", false, Some((0, 1))),
            ("(?x-x-i) {2}", false, None),
            ("(?x)a | *", false, None),
            ("(?#c){x}", false, Some((0, 0))),
            ("(?#a\\)(b)", false, Some((0, 1))),
            ("\\M-\\C-((b)", false, Some((0, 1))),
            ("(a(?x) b)#(c)", false, Some((0, 1))),
            ("(?x: a)#(c)", false, Some((0, 1))),
            ("(?x: a)#(c)", true, Some((0, 0))),
            ("(?x-x-i)#(c)", false, Some((0, 0))),
            ("(a)(?(1)(b)|c)", false, Some((0, 2))),
            ("(?'n'a)(b)", false, Some((1, 1))),
            ("(?)", false, None),
            ("\\cA日", false, None),
            ("\\cAé(a)", false, Some((0, 1))),
            ("(?(1)(((?(<a>))|)))", false, None),
            ("((((?(<>)))))", false, Some((0, 3))),
            ("(x)(?(1)y|z|w)", false, None),
            ("(a)(?(1)1)", false, None),
            ("(?(<>)((?:(?(''))[](?u)))*(?<c>))", false, Some((1, 1))),
            ("(a)(?(1)1)1)x)", false, Some((0, 1))),
            ("(a)(?(1)1)0)x)", false, None),
            ("[[:foo:]](a)", false, None),
            ("[[:a]:]](b)", false, Some((0, 1))),
            ("(a", false, None),
            ("a)", false, None),
        ];
        for (src, x, want) in cases {
            assert_eq!(capture_counts(src, *x), *want, "{src} x={x}");
        }
    }
}
