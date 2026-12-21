//! `Style/TrailingCommaInArguments`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send`/`csend` that has
//! arguments and is parenthesized (`loc.end` is `)`) or calls `[]`. In
//! Prism terms:
//!
//! * A `CallNode` whose `closing_loc` is `)` (`foo(a)`, `a.()`, `a&.[](1)`,
//!   `a.[]=(1, 2)`), or that is named `[]` (`a[1]`, `a.[] 1`). `a[1] = 2`
//!   and attribute writes (`a.b=(1)`) are `[]=`/`b=` without parentheses
//!   and are skipped, as upstream skips them.
//! * The `IndexOperatorWriteNode`/`IndexAndWriteNode`/`IndexOrWriteNode`
//!   of `a[1] += 2`, `a[1] &&= 2` and `a[1] ||= 2`, whose target is a
//!   `(send a :[] 1)` in Parser (`a[1], b = ...` targets are `[]=` sends,
//!   so `IndexTargetNode` is skipped).
//!
//! Parser's arguments are Prism's `ArgumentsNode` plus a `BlockArgumentNode`
//! block (`block_pass`); a literal block wraps the `send` instead, so the
//! `send`'s range ends at its `)` (or `]`, or last argument), not at the
//! block's end. A `KeywordHashNode` is a braceless `hash`.
//! `super(...)` and `yield(...)` are not `send`s and are not checked.

use crate::offense::Offense;
use crate::source::LineIndex;
use ruby_prism::{
    BlockArgumentNode, CallNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode,
    Location, Node,
};
use std::collections::HashSet;
use trailing_comma::{CallShape, Ctx, Item, Style, Subject};

pub const COP_NAME: &str = "Style/TrailingCommaInArguments";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingCommaInArguments),
    notes: "verified 2026-12-05: 0 diffs offenses + -a/-A on spec corpus, 5 repos default/src, spec suite (mini for -a/-A), 4 styles x Ruby 2.7/3.4 x both parser engines, adversarial inputs",
};

const KIND: &str = "parameter of %<article>s method call";

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingCommaInArguments;

#[derive(Debug, Clone, Copy)]
pub struct Config {
    pub style: Style,
}

impl super::NativeCop for TrailingCommaInArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            style: trailing_comma::configured_style(cop_config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            &file.source.raw,
            file.source.line_index(),
            file.parse,
            file.nodes(),
            self.style,
        )
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    src: &[u8],
    lines: &LineIndex,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &super::nodes::NodeIndex<'_>,
    style: Style,
) -> Vec<Offense> {
    let comments = trailing_comma::comment_index(parse, lines);
    let mut v = Checker {
        ctx: Ctx {
            src,
            lines,
            comments: &comments,
            style,
            cop_name: COP_NAME,
        },
        offenses: vec![],
        seen: HashSet::new(),
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::CallNode,
        super::nodes::Kind::IndexOperatorWriteNode,
        super::nodes::Kind::IndexAndWriteNode,
        super::nodes::Kind::IndexOrWriteNode,
    ]) {
        let n = nodes.node(id);
        if let Some(n) = n.as_call_node() {
            v.visit_call_node(&n);
        } else if let Some(n) = n.as_index_operator_write_node() {
            v.visit_index_operator_write_node(&n);
        } else if let Some(n) = n.as_index_and_write_node() {
            v.visit_index_and_write_node(&n);
        } else if let Some(n) = n.as_index_or_write_node() {
            v.visit_index_or_write_node(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    ctx: Ctx<'a>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Parser's arguments of a call: the `ArgumentsNode`'s, then a block pass.
fn call_arguments<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

impl Checker<'_> {
    fn line(&self, pos: usize) -> usize {
        self.ctx.lines.line_of(pos)
    }

    /// `on_send` for a call with arguments that upstream inspects.
    /// `begin`/`end` is the `send`'s range, `closing` its `loc.end` when
    /// parenthesized.
    fn on_send(
        &mut self,
        args: &[Node<'_>],
        begin: usize,
        end: usize,
        closing: Option<(usize, usize)>,
        selector_begin: usize,
    ) {
        let items: Vec<Item> = args
            .iter()
            .map(|a| {
                let (b, e) = range(&a.location());
                Item {
                    begin: b,
                    end: e,
                    heredoc: trailing_comma::heredoc(a),
                    no_put: a.as_block_argument_node().is_some()
                        || a.as_forwarding_arguments_node().is_some(),
                }
            })
            .collect();
        let mut elements = Vec::with_capacity(items.len());
        for a in args {
            let r = range(&a.location());
            match a.as_keyword_hash_node() {
                Some(h) if self.line(r.0) != self.line(r.1) => {
                    elements.extend(h.elements().iter().map(|e| range(&e.location())));
                }
                _ => elements.push(r),
            }
        }
        let last = args.last().expect("arguments");
        let subject = Subject {
            begin,
            end,
            elements,
            end_loc: closing
                .unwrap_or_else(|| trailing_comma::last_char(self.ctx.lines, begin, end)),
            call: Some(CallShape {
                selector_begin,
                last_arg_braced_hash: last.as_hash_node().is_some(),
            }),
            items,
        };
        let last_end = subject.items.last().expect("items").end;
        self.ctx.check(
            &subject,
            KIND,
            last_end,
            end,
            &mut self.offenses,
            &mut self.seen,
        );
    }

    fn on_call(&mut self, node: &CallNode<'_>) {
        let args = call_arguments(node.arguments(), node.block());
        if args.is_empty() {
            return;
        }
        let closing = node.closing_loc().filter(|c| c.as_slice() == b")");
        if closing.is_none() && node.name().as_slice() != b"[]" {
            return;
        }
        let begin = node.location().start() as usize;
        let end = match node.closing_loc() {
            Some(c) => c.end() as usize,
            // `a.[] 1`: the send ends with its last argument.
            None => args.last().unwrap().location().end() as usize,
        };
        let selector_begin = node.message_loc().map_or(begin, |m| m.start() as usize);
        self.on_send(
            &args,
            begin,
            end,
            closing.map(|c| range(&c)),
            selector_begin,
        );
    }

    /// The `(send recv :[] ...)` target of an index operator-write.
    fn on_index_write(
        &mut self,
        location: Location<'_>,
        receiver: Option<Node<'_>>,
        opening: Location<'_>,
        arguments: Option<ruby_prism::ArgumentsNode<'_>>,
        closing: Location<'_>,
        block: Option<BlockArgumentNode<'_>>,
    ) {
        let args = call_arguments(arguments, block.map(|b| b.as_node()));
        if args.is_empty() {
            return;
        }
        let begin = receiver.map_or(location.start(), |r| r.location().start()) as usize;
        let end = closing.end() as usize;
        self.on_send(&args, begin, end, None, opening.start() as usize);
    }
}

impl Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        self.on_call(node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'_>) {
        self.on_index_write(
            node.location(),
            node.receiver(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
        );
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'_>) {
        self.on_index_write(
            node.location(),
            node.receiver(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
        );
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'_>) {
        self.on_index_write(
            node.location(),
            node.receiver(),
            node.opening_loc(),
            node.arguments(),
            node.closing_loc(),
            node.block(),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, source corrected by that offense alone).
    fn run(src: &str, style: Style) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let lines = LineIndex::new(src.as_bytes());
        let nodes = crate::cops::nodes::NodeIndex::build(&result.node());
        let mut offs = check(src.as_bytes(), &lines, &result, &nodes, style);
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                let out = match &o.corrector {
                    Some(c) => String::from_utf8(c.rewrite(src.as_bytes())).unwrap(),
                    None => {
                        let mut out = src.to_string();
                        for e in o.edits.iter().rev() {
                            out.replace_range(e.begin..e.end, &e.replacement_str());
                        }
                        out
                    }
                };
                (src[o.begin..o.end].to_string(), o.message, out)
            })
            .collect()
    }

    #[test]
    fn no_comma_single_line_and_index() {
        let offs = run("foo(1, 2,)\nx[1, 2, ]\n", Style::NoComma);
        assert_eq!(offs.len(), 2);
        assert_eq!(
            offs[0].1,
            "Avoid comma after the last parameter of a method call."
        );
        assert_eq!(offs[0].2, "foo(1, 2)\nx[1, 2, ]\n");
        assert_eq!(offs[1].2, "foo(1, 2,)\nx[1, 2 ]\n");
    }

    #[test]
    fn skips_attribute_and_index_writes_and_super() {
        for src in [
            "a.b = 1, 2\n",
            "a[1, 2,] = 3\n",
            "super(1, 2)\n",
            "foo 1, 2\n",
        ] {
            assert!(run(src, Style::NoComma).is_empty(), "{src}");
        }
    }

    #[test]
    fn index_operator_write_is_checked() {
        assert_eq!(run("a[1, 2,] += 3\n", Style::NoComma).len(), 1);
    }

    #[test]
    fn comma_style_puts_comma() {
        let src = "foo(\n  1,\n  bar(2,\n      3)\n)\n";
        let offs = run(src, Style::Comma);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].0, "3)");
        assert_eq!(
            offs[0].1,
            "Put a comma after the last parameter of a multiline method call."
        );
        assert_eq!(offs[0].2, "foo(\n  1,\n  bar(2,\n      3),\n)\n");
    }

    #[test]
    fn block_pass_gets_no_comma() {
        assert!(run("foo(\n  a,\n  &b\n)\n", Style::Comma).is_empty());
    }

    #[test]
    fn heredoc_comma_must_be_on_the_same_line() {
        assert!(run("foo(a, <<~X\n,x\nX\n)\n", Style::NoComma).is_empty());
        assert_eq!(
            run("foo(\n  a, <<~X,\n  x\nX\n)\n", Style::NoComma).len(),
            1
        );
    }

    #[test]
    fn diff_comma_and_consistent_comma() {
        let src = "foo(1, [\n  2,\n],)\n";
        assert_eq!(run(src, Style::DiffComma).len(), 1);
        assert_eq!(run(src, Style::ConsistentComma).len(), 0);
        let src = "foo(\n  1, # c\n  2 # d\n)\n";
        assert_eq!(
            run(src, Style::DiffComma)[0].2,
            "foo(\n  1, # c\n  2, # d\n)\n"
        );
    }
}

/// Upstream's `TrailingComma` mixin (rubocop 1.92.3,
/// `lib/rubocop/cop/mixin/trailing_comma.rb`), shared by
/// `Style/TrailingCommaInArguments`, `Style/TrailingCommaInArrayLiteral` and
/// `Style/TrailingCommaInHashLiteral`.
///
/// The mixin only looks at a node's source range, its items' ranges, the
/// range of its closing bracket and the raw text in between, so a cop
/// describes the Parser node it would inspect as a [`Subject`] (all ranges
/// are byte offsets into the raw source) and the logic here needs no AST.
/// The one AST-dependent helper, `heredoc?`, is [`heredoc`], which answers
/// for a Prism node what upstream answers for the Parser node it becomes.
///
/// Positions: upstream works on Parser's buffer, where CRLF is LF; every
/// test here treats a CR as whitespace, so scanning the raw bytes gives the
/// same answers. Lines are 0-based [`LineIndex`] lines, which Parser's
/// `line`/`last_line` match (`last_line` is the line of `end_pos`).
pub mod trailing_comma {
    use crate::corrector::Corrector;
    use crate::offense::{Edit, Offense, Severity};
    use crate::source::LineIndex;
    use ruby_prism::Node;
    use std::collections::{HashMap, HashSet};

    /// `EnforcedStyleForMultiline`. A style the cop's `SupportedStylesForMultiline`
    /// lists but the mixin does not know behaves like `no_comma` (every `case`
    /// in the mixin falls through to its `else`), so it maps to [`Style::NoComma`].
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Style {
        NoComma,
        Comma,
        ConsistentComma,
        DiffComma,
    }

    impl Style {
        pub fn from_name(name: &str) -> Style {
            match name {
                "comma" => Style::Comma,
                "consistent_comma" => Style::ConsistentComma,
                "diff_comma" => Style::DiffComma,
                _ => Style::NoComma,
            }
        }

        /// `extra_avoid_comma_info`.
        fn extra_avoid_comma_info(self) -> &'static str {
            match self {
                Style::Comma => ", unless each item is on its own line",
                Style::ConsistentComma => ", unless items are split onto multiple lines",
                Style::DiffComma => ", unless that item immediately precedes a newline",
                Style::NoComma => "",
            }
        }
    }

    /// Reads `EnforcedStyleForMultiline` as `ConfigurableEnforcedStyle#style`
    /// does: `Err` when upstream would raise (`Unknown style ... selected!`, or
    /// a value without `to_sym`).
    pub fn configured_style(cop_config: &crate::config::CopConfig) -> Result<Style, String> {
        use crate::config::Value;
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyleForMultiline")
            .and_then(sym)
            .ok_or("EnforcedStyleForMultiline is not a string")?;
        let supported = match cop_config.get("SupportedStylesForMultiline") {
            Some(Value::Array(a)) => a
                .iter()
                .map(sym)
                .collect::<Option<Vec<String>>>()
                .ok_or("SupportedStylesForMultiline holds a non-string")?,
            _ => return Err("SupportedStylesForMultiline is not an array".into()),
        };
        if !supported.contains(&style) {
            return Err(format!("Unknown style {style} selected!"));
        }
        Ok(Style::from_name(&style))
    }

    /// One item (`items` in `check`): an argument or a literal's element.
    #[derive(Debug, Clone, Copy)]
    pub struct Item {
        pub begin: usize,
        pub end: usize,
        /// `heredoc?(item)`.
        pub heredoc: bool,
        /// A `block_pass` or `forwarded_args`: `put_comma` adds nothing.
        pub no_put: bool,
    }

    /// What `method_name_and_arguments_on_same_line?` needs of a call.
    #[derive(Debug, Clone, Copy)]
    pub struct CallShape {
        /// `node.loc.selector&.begin || node.loc.expression.begin`.
        pub selector_begin: usize,
        /// The last argument is a `hash` with braces.
        pub last_arg_braced_hash: bool,
    }

    /// The node the mixin inspects, as ranges.
    #[derive(Debug, Clone)]
    pub struct Subject {
        /// `node.source_range`.
        pub begin: usize,
        pub end: usize,
        /// The items (`node.arguments` / `node.children`); not empty.
        pub items: Vec<Item>,
        /// `elements(node)`: the items, with the pairs of a multi-line braceless
        /// hash argument in its place.
        pub elements: Vec<(usize, usize)>,
        /// `node_end_location(node)`: `loc.end`, or the node's last character.
        pub end_loc: (usize, usize),
        /// `Some` for a `send`/`csend` (`call_type?`).
        pub call: Option<CallShape>,
    }

    /// The file the mixin runs over.
    pub struct Ctx<'a> {
        pub src: &'a [u8],
        pub lines: &'a LineIndex,
        /// `processed_source.comment_at_line`: 0-based line -> begin of the
        /// comment that starts there (the last one, as `comment_index` keeps).
        pub comments: &'a HashMap<usize, usize>,
        pub style: Style,
        pub cop_name: &'static str,
    }

    /// `processed_source.comment_index` from Prism's comments.
    pub fn comment_index(
        parse: &ruby_prism::ParseResult<'_>,
        lines: &LineIndex,
    ) -> HashMap<usize, usize> {
        let mut m = HashMap::new();
        for c in parse.comments() {
            let start = c.location().start() as usize;
            m.insert(lines.line_of(start), start);
        }
        m
    }

    const MSG_AVOID: &str = "Avoid comma after the last ";
    const MSG_PUT: &str = "Put a comma after the last ";

    /// Ruby's `\s`.
    fn ws(b: u8) -> bool {
        matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
    }

    impl Ctx<'_> {
        fn line(&self, pos: usize) -> usize {
            self.lines.line_of(pos)
        }

        /// `check(node, items, kind, begin_pos, end_pos)`. `kind` holds
        /// `%<article>s`; offenses go to `out` unless their range is in `seen`.
        pub fn check(
            &self,
            node: &Subject,
            kind: &str,
            begin_pos: usize,
            end_pos: usize,
            out: &mut Vec<Offense>,
            seen: &mut HashSet<(usize, usize)>,
        ) {
            let after = &self.src[begin_pos..end_pos.max(begin_pos)];
            match self.comma_offset(&node.items, after) {
                Some(off) if !self.inside_comment(begin_pos, off) => {
                    if !self.should_have_comma(node) {
                        self.avoid_comma(kind, begin_pos + off, out, seen);
                    }
                }
                _ => {
                    if self.should_have_comma(node) {
                        self.put_comma(&node.items, kind, out, seen);
                    }
                }
            }
        }

        /// `comma_offset`: `/\A\s*,/` (without newlines when an item is a
        /// heredoc), then the index of the first comma, which is that one.
        fn comma_offset(&self, items: &[Item], after: &[u8]) -> Option<usize> {
            let heredoc = items.iter().any(|i| i.heredoc);
            let i = after
                .iter()
                .position(|&b| !ws(b) || (heredoc && b == b'\n'))?;
            (after[i] == b',').then_some(i)
        }

        /// `inside_comment?`: a comment on the line where the range begins,
        /// starting before the comma.
        fn inside_comment(&self, range_begin: usize, comma_offset: usize) -> bool {
            self.comments
                .get(&self.line(range_begin))
                .is_some_and(|&c| c < range_begin + comma_offset)
        }

        /// `should_have_comma?(style, node)`.
        fn should_have_comma(&self, node: &Subject) -> bool {
            match self.style {
                Style::Comma => self.multiline(node) && self.no_elements_on_same_line(node),
                Style::ConsistentComma => {
                    self.multiline(node) && !self.method_name_and_arguments_on_same_line(node)
                }
                Style::DiffComma => self.multiline(node) && self.last_item_precedes_newline(node),
                Style::NoComma => false,
            }
        }

        /// `multiline?(node)`.
        fn multiline(&self, node: &Subject) -> bool {
            self.line(node.begin) != self.line(node.end) && !self.allowed_multiline_argument(node)
        }

        /// `allowed_multiline_argument?`.
        fn allowed_multiline_argument(&self, node: &Subject) -> bool {
            node.elements.len() == 1 && !self.begins_its_line(node.end_loc.0)
        }

        /// `Util.begins_its_line?`: only whitespace precedes `pos` on its line,
        /// and `pos` is not whitespace.
        fn begins_its_line(&self, pos: usize) -> bool {
            let start = self.lines.line_start(self.line(pos));
            self.src[start..pos].iter().all(|&b| ws(b))
                && self.src.get(pos).is_some_and(|&b| !ws(b))
        }

        /// `method_name_and_arguments_on_same_line?`.
        fn method_name_and_arguments_on_same_line(&self, node: &Subject) -> bool {
            let Some(call) = node.call else {
                return false;
            };
            let last = node.items.last().expect("items");
            let last_arg_line = self.line(last.end);
            if self.line(node.end) != last_arg_line {
                return false;
            }
            if call.last_arg_braced_hash {
                return true;
            }
            self.line(call.selector_begin) == last_arg_line
        }

        /// `no_elements_on_same_line?`.
        fn no_elements_on_same_line(&self, node: &Subject) -> bool {
            let mut ranges = node.elements.clone();
            ranges.push(node.end_loc);
            ranges
                .windows(2)
                .all(|w| self.line(w[0].1) != self.line(w[1].0))
        }

        /// `last_item_precedes_newline?`: the text from the last item to the
        /// node's end starts with `/,?\s*(#.*)?\n/`.
        fn last_item_precedes_newline(&self, node: &Subject) -> bool {
            let last = node.items.last().expect("items");
            let mut s = &self.src[last.end..node.end.max(last.end)];
            if s.first() == Some(&b',') {
                // `,?` is greedy, and backtracking it cannot help: the rest
                // would then have to start with whitespace, `#` or LF.
                s = &s[1..];
            }
            // `\s*` backtracks to the last LF of the leading whitespace when
            // there is one; otherwise a comment must follow it, then an LF.
            let n = s.iter().position(|&b| !ws(b)).unwrap_or(s.len());
            if s[..n].contains(&b'\n') {
                return true;
            }
            if s.get(n) != Some(&b'#') {
                return false;
            }
            s[n..].contains(&b'\n')
        }

        /// `avoid_comma`.
        fn avoid_comma(
            &self,
            kind: &str,
            pos: usize,
            out: &mut Vec<Offense>,
            seen: &mut HashSet<(usize, usize)>,
        ) {
            let article = if kind.contains("array") { "an" } else { "a" };
            let message = format!(
                "{MSG_AVOID}{}{}.",
                kind.replace("%<article>s", article),
                self.style.extra_avoid_comma_info()
            );
            // PunctuationCorrector.swap_comma: the range is the comma, so
            // `corrector.remove(range)`, which a flat edit is.
            let edits = vec![Edit {
                begin: pos,
                end: pos + 1,
                replacement: vec![],
                replacement_json: None,
            }];
            self.add(pos, pos + 1, message, edits, None, out, seen);
        }

        /// `put_comma`.
        fn put_comma(
            &self,
            items: &[Item],
            kind: &str,
            out: &mut Vec<Offense>,
            seen: &mut HashSet<(usize, usize)>,
        ) {
            let last = items.last().expect("items");
            if last.no_put {
                return;
            }
            // autocorrect_range: from the first non-space of the item's last
            // line (counted from its last LF, if any) to its end.
            let expr = &self.src[last.begin..last.end];
            let ix = expr.iter().rposition(|&b| b == b'\n').unwrap_or(0);
            let Some(first) = expr[ix..].iter().position(|&b| !ws(b)) else {
                return; // upstream raises (nil + Integer); never happens.
            };
            let begin = last.begin + ix + first;
            let message = format!("{MSG_PUT}{}.", kind.replace("%<article>s", "a multiline"));
            // `corrector.insert_after(last_item, ',')`: anchored to the whole
            // item, not to the offense range.
            let mut corrector = Corrector::new(self.src.len());
            if corrector.insert_after(last.begin, last.end, ",").is_err() {
                return; // a fresh corrector never refuses an insertion.
            }
            self.add(begin, last.end, message, vec![], Some(corrector), out, seen);
        }

        #[allow(clippy::too_many_arguments)]
        fn add(
            &self,
            begin: usize,
            end: usize,
            message: String,
            edits: Vec<Edit>,
            corrector: Option<Corrector>,
            out: &mut Vec<Offense>,
            seen: &mut HashSet<(usize, usize)>,
        ) {
            if !seen.insert((begin, end)) {
                return;
            }
            out.push(Offense {
                cop_name: self.cop_name.to_string(),
                severity: Severity::Convention,
                message,
                begin,
                end,
                correctable: true,
                edits,
                corrector,
                ..Default::default()
            });
        }
    }

    /// `node_end_location` for a node without `loc.end`: its last character.
    pub fn last_char(lines: &LineIndex, begin: usize, end: usize) -> (usize, usize) {
        let mut b = end.saturating_sub(1);
        while b > begin && lines.char_len(b, end) == 0 {
            b -= 1;
        }
        (b, end)
    }

    fn is_heredoc_opening(open: Option<ruby_prism::Location<'_>>) -> bool {
        open.is_some_and(|o| o.as_slice().starts_with(b"<<"))
    }

    /// The children after the method name of the Parser `send` a Prism node
    /// becomes (receiver first), or `None` when it is not a `send`: a
    /// safe-navigation call is a `csend`, and a call with a literal block is
    /// the `send` inside a `block` node.
    fn parser_send<'pr>(node: &Node<'pr>) -> Option<(Option<Node<'pr>>, Vec<Node<'pr>>)> {
        let call = node.as_call_node()?;
        if call.is_safe_navigation() {
            return None;
        }
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        match call.block() {
            Some(b) if b.as_block_argument_node().is_some() => args.push(b),
            Some(_) => return None,
            None => {}
        }
        Some((call.receiver(), args))
    }

    /// `heredoc?(node)` for the Parser node a Prism node becomes.
    pub fn heredoc(node: &Node<'_>) -> bool {
        // `node.loc?(:heredoc_body)`: a str/dstr/xstr heredoc.
        if let Some(n) = node.as_string_node() {
            return is_heredoc_opening(n.opening_loc());
        }
        if let Some(n) = node.as_interpolated_string_node() {
            return is_heredoc_opening(n.opening_loc());
        }
        if let Some(n) = node.as_x_string_node() {
            return is_heredoc_opening(Some(n.opening_loc()));
        }
        if let Some(n) = node.as_interpolated_x_string_node() {
            return is_heredoc_opening(Some(n.opening_loc()));
        }
        if let Some((receiver, args)) = parser_send(node) {
            // heredoc_send?: `children.size == 2` means no arguments (the
            // receiver may be nil); otherwise the last argument.
            return match args.last() {
                Some(last) => heredoc(last),
                None => receiver.is_some_and(|r| heredoc(&r)),
            };
        }
        // `pair` and `hash`: the last child.
        if let Some(n) = node.as_assoc_node() {
            return heredoc(&n.value());
        }
        if let Some(n) = node.as_hash_node() {
            return n.elements().iter().last().is_some_and(|e| heredoc(&e));
        }
        if let Some(n) = node.as_keyword_hash_node() {
            return n.elements().iter().last().is_some_and(|e| heredoc(&e));
        }
        // An `a:` shorthand value is an `lvar` or a receiverless, argumentless
        // `send`: never a heredoc. Everything else is not either.
        false
    }
}
