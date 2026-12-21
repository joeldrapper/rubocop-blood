//! `Style/SingleLineDoEndBlock`, matched directly on Prism's AST.
//!
//! Parser shapes this relies on:
//!
//! * The cop's `block`/`numblock`/`itblock` nodes are Prism `BlockNode`s of
//!   a `CallNode`, `SuperNode` or `ForwardingSuperNode`, and `LambdaNode`s.
//!   The block's range starts where its send node starts (the call's
//!   receiver, `super`, `->`) and ends with `end`.
//! * `do_line`: the block's `args` range is Prism's `BlockParametersNode`
//!   (pipes included); its children are empty when it has no parameters and
//!   no block-locals (`||`).
//! * The block's `body` range follows Parser's `begin_body` builder: the
//!   statements, or for a body with `rescue`/`ensure` the `rescue`/`ensure`
//!   node ranges of `eh_keyword_map` and `rescue_body_map`.
//! * Heredocs (`any_str` with a heredoc map) are Prism strings and
//!   x-strings whose opening starts with `<<`; their range is the opener and
//!   `heredoc_end` is the terminator line without its line break.
//! * `CheckSingleLineSuitability` (only with `Layout/RedundantLineBreak`
//!   enabled with `InspectBlocks`): the block is on one line, so
//!   `to_single_line` changes nothing and no `begin`/`sym` descendant can be
//!   multiline. `if` is `IfNode`/`UnlessNode` except a `case ... in` guard
//!   (Parser's `if_guard`); `kwbegin`/`rescue`/`ensure` come from
//!   `BeginNode`s and `RescueModifierNode`. `str` values are Prism's
//!   unescaped bytes; the string parts of an interpolated regexp keep their
//!   escapes in Parser and cannot hold a newline on one line.

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, Node, Visit};

pub const COP_NAME: &str = "Style/SingleLineDoEndBlock";

const MSG: &str = "Prefer multiline `do`...`end` block.";

pub const COP: super::Cop = super::Cop {
    native: Some(&SingleLineDoEndBlock),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), autocorrect -a/-A (corpus + rubocop spec mini corpus); fixtures with -a/-A under 13 configs: default, Layout/RedundantLineBreak InspectBlocks on/off/department disabled, LineLength Max 20/200/nil/disabled, IndentationStyle IndentationWidth, IndentationWidth Width, cop IndentationWidth, cop disabled, TargetRubyVersion 2.6/3.3/3.4; shapes: heredocs (before do, in body, receiver, x-heredoc, trailing code/comment after end, preceding argument), numblock/itblock, csend, ::Const, super/zsuper, lambdas, block params/locals, rescue/ensure bodies, dstr/xstr/%w/dsym/regexp, string continuations, tab indentation, directives, CRLF, binary/latin-1/invalid UTF-8; single_line? is do/end on one line (a chained block spanning lines counts)",
};

pub struct SingleLineDoEndBlock;

struct Configured {
    /// `single_line_blocks_preferred?`, with `CheckSingleLineSuitability`'s
    /// settings when it holds.
    suitability: Option<Suitability>,
}

struct Suitability {
    /// `max_line_length` (`None` when `Layout/LineLength` is disabled).
    max: Option<i64>,
    /// `tab_indentation_width`.
    tab_width: i64,
}

impl super::NativeCop for SingleLineDoEndBlock {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `@config.for_enabled_cop('Layout/RedundantLineBreak')['InspectBlocks']`
        let preferred = config.cop_enabled_in_config("Layout/RedundantLineBreak")
            && config
                .for_cop_owned("Layout/RedundantLineBreak")
                .get("InspectBlocks")
                .is_some_and(Value::truthy);
        let suitability = if preferred {
            // `config.for_cop('Layout/LineLength')['Max'] || 120` when enabled.
            let max = if config.cop_enabled_in_config("Layout/LineLength") {
                let ll = config.for_cop_owned("Layout/LineLength");
                Some(match ll.get("Max") {
                    None | Some(Value::Nil) | Some(Value::Bool(false)) => 120,
                    Some(Value::Int(i)) => *i,
                    Some(v) => return Err(format!("Layout/LineLength Max {}", v.inspect())),
                })
            } else {
                None
            };
            let int_or_next = |v: Option<&Value>| -> Result<Option<i64>, String> {
                match v {
                    None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
                    Some(Value::Int(i)) => Ok(Some(*i)),
                    Some(v) => Err(format!("indentation width {}", v.inspect())),
                }
            };
            let tab_width = match int_or_next(
                config
                    .for_cop_owned("Layout/IndentationStyle")
                    .get("IndentationWidth"),
            )? {
                Some(w) => w,
                None => match int_or_next(cop_config.get("IndentationWidth"))? {
                    Some(w) => w,
                    None => {
                        int_or_next(config.for_cop_owned("Layout/IndentationWidth").get("Width"))?
                            .unwrap_or(2)
                    }
                },
            };
            Some(Suitability { max, tab_width })
        } else {
            None
        };
        Ok(Box::new(Configured { suitability }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let source = file.source;
        let index = source.line_index();
        let mut heredocs = Heredocs {
            source,
            list: vec![],
        };
        let nodes = file.nodes();
        // The old walk's enter hooks: nodes reached through a typed field
        // were left out.
        for id in nodes.ids_of_any(&[
            Kind::StringNode,
            Kind::InterpolatedStringNode,
            Kind::XStringNode,
            Kind::InterpolatedXStringNode,
        ]) {
            if nodes.entered(id) {
                heredocs.add(nodes.node(id));
            }
        }
        let comment_lines: std::collections::HashSet<usize> = file
            .parse
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        let mut finder = Finder {
            cfg: self,
            source,
            heredocs: heredocs.list,
            comment_lines,
            offenses: vec![],
        };
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
            Kind::LambdaNode,
        ]) {
            finder.on_node(nodes.node(id));
        }
        finder.offenses
    }
}

/// A heredoc: its opener's range, the end of its terminator line (without
/// the line break) and that line.
#[derive(Clone, Copy)]
struct Heredoc {
    begin: usize,
    end: usize,
    end_pos: usize,
    end_line: usize,
}

struct Heredocs<'s> {
    source: &'s SourceFile,
    list: Vec<Heredoc>,
}

impl Heredocs<'_> {
    fn add(&mut self, node: &Node<'_>) {
        let (opening, closing) = if let Some(s) = node.as_string_node() {
            (s.opening_loc(), s.closing_loc())
        } else if let Some(s) = node.as_interpolated_string_node() {
            (s.opening_loc(), s.closing_loc())
        } else if let Some(s) = node.as_x_string_node() {
            (Some(s.opening_loc()), Some(s.closing_loc()))
        } else if let Some(s) = node.as_interpolated_x_string_node() {
            (Some(s.opening_loc()), Some(s.closing_loc()))
        } else {
            return;
        };
        let (Some(opening), Some(closing)) = (opening, closing) else {
            return;
        };
        if !opening.as_slice().starts_with(b"<<") {
            return;
        }
        let raw = &self.source.raw;
        let mut end_pos = closing.end() as usize;
        if end_pos > closing.start() as usize && raw[end_pos - 1] == b'\n' {
            end_pos -= 1;
            if end_pos > closing.start() as usize && raw[end_pos - 1] == b'\r' {
                end_pos -= 1;
            }
        }
        let end_line = self.source.line_index().line_of(end_pos);
        self.list.push(Heredoc {
            begin: opening.start() as usize,
            end: opening.end() as usize,
            end_pos,
            end_line,
        });
    }
}

impl<'pr> Visit<'pr> for Heredocs<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.add(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.add(&node);
    }
}

struct Finder<'a> {
    cfg: &'a Configured,
    source: &'a SourceFile,
    heredocs: Vec<Heredoc>,
    comment_lines: std::collections::HashSet<usize>,
    offenses: Vec<Offense>,
}

/// The parts of a Parser block the cop reads.
struct Block<'pr> {
    /// The node holding the whole block (call, super, lambda).
    owner: Node<'pr>,
    begin: usize,
    opening: (usize, usize),
    closing: (usize, usize),
    /// `do_line`.
    do_line: (usize, usize),
    body: Option<Node<'pr>>,
}

impl<'pr> Finder<'_> {
    fn block_node(&mut self, owner: Node<'pr>, begin: usize, block: &BlockNode<'pr>) {
        let opening = block.opening_loc();
        let closing = block.closing_loc();
        let opening = (opening.start() as usize, opening.end() as usize);
        let do_line = match block.parameters() {
            Some(p) => match p.as_block_parameters_node() {
                Some(bp) if !block_params_empty(&bp) => {
                    (bp.location().start() as usize, bp.location().end() as usize)
                }
                _ => opening,
            },
            None => opening,
        };
        self.check(Block {
            owner,
            begin,
            opening,
            closing: (closing.start() as usize, closing.end() as usize),
            do_line,
            body: block.body(),
        });
    }

    fn check(&mut self, b: Block<'pr>) {
        let raw = &self.source.raw;
        if &raw[b.opening.0..b.opening.1] == b"{" {
            return;
        }
        let index = self.source.line_index();
        // `BlockNode#single_line?`: `do` and `end` on one line.
        if index.line_of(b.opening.0) != index.line_of(b.closing.0) {
            return;
        }
        let line = index.line_of(b.begin);
        let last_line = index.line_of(b.closing.1);
        if let Some(s) = &self.cfg.suitability
            && self.suitable_as_single_line(s, &b, line, last_line)
        {
            return;
        }
        let corrector = self.correction(&b, line);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: b.begin,
            end: b.closing.1,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    fn suitable_as_single_line(
        &self,
        s: &Suitability,
        b: &Block<'pr>,
        first: usize,
        last: usize,
    ) -> bool {
        // `too_long_as_single_line?`
        if let Some(max) = s.max {
            // A binary file's lines are `ASCII-8BIT` strings: one byte, one
            // character (each byte stands in for one char here).
            let binary = self.source.encoding().is_binary();
            let lines: Vec<String> = (first..=last)
                .map(|l| {
                    if binary {
                        self.source
                            .line_bytes(l)
                            .iter()
                            .map(|&b| b as char)
                            .collect()
                    } else {
                        self.source.line_text(l).into_owned()
                    }
                })
                .collect();
            let single = to_single_line(&lines.join("\n"));
            if line_length(&single, s.tab_width) > max {
                return false;
            }
        }
        // `comment_within?`
        if (first..=last).any(|l| self.comment_lines.contains(&l)) {
            return false;
        }
        let mut w = SplitWalker {
            source: &self.source.raw,
            index: self.source.line_index(),
            heredocs: &self.heredocs,
            unsafe_: false,
        };
        w.visit(&b.owner);
        !w.unsafe_
    }

    fn correction(&self, b: &Block<'pr>, line: usize) -> Option<Corrector> {
        let mut c = Corrector::new(self.source.raw.len());
        if let Some(heredoc) = self.heredoc_opened_before_do(line, b.opening.0) {
            if self.code_after_end(b.closing.1) {
                return None;
            }
            // move_body_after_heredoc
            let body = b.body.as_ref().map(body_range);
            c.remove(b.do_line.1, b.closing.1).ok()?;
            if let Some((s, e)) = body {
                // `body.source`: the buffer's bytes (raw in a binary file).
                let mut text = vec![b'\n'];
                self.source.buffer_bytes(s, e, &mut text);
                c.insert_after(heredoc.end_pos, heredoc.end_pos, text)
                    .ok()?;
            }
            let last = body
                .and_then(|r| self.trailing_heredoc(r))
                .unwrap_or(heredoc);
            c.insert_after(last.end_pos, last.end_pos, "\nend").ok()?;
        } else {
            // break_block_body
            c.insert_after(b.do_line.0, b.do_line.1, "\n").ok()?;
            match b
                .body
                .as_ref()
                .map(body_range)
                .and_then(|r| self.trailing_heredoc(r))
            {
                Some(h) => {
                    c.remove(b.closing.0, b.closing.1).ok()?;
                    c.insert_after(h.end_pos, h.end_pos, "\nend").ok()?;
                }
                None => c.insert_before(b.closing.0, b.closing.1, "\n").ok()?,
            }
        }
        Some(c)
    }

    /// The heredoc opened on `line` before `do` whose body ends lowest.
    fn heredoc_opened_before_do(&self, line: usize, do_begin: usize) -> Option<Heredoc> {
        let index = self.source.line_index();
        let mut best: Option<Heredoc> = None;
        for h in &self.heredocs {
            if index.line_of(h.begin) == line
                && h.end <= do_begin
                && best.is_none_or(|b| h.end_line > b.end_line)
            {
                best = Some(*h);
            }
        }
        best
    }

    /// `trailing_heredoc(body)`: the body's heredoc ending lowest.
    fn trailing_heredoc(&self, (s, e): (usize, usize)) -> Option<Heredoc> {
        let mut best: Option<Heredoc> = None;
        for h in &self.heredocs {
            if h.begin >= s && h.end <= e && best.is_none_or(|b| h.end_line > b.end_line) {
                best = Some(*h);
            }
        }
        best
    }

    /// `code_after_end?`: the rest of `end`'s line, stripped, is neither
    /// empty nor a comment.
    fn code_after_end(&self, end: usize) -> bool {
        let raw = &self.source.raw;
        let stop = raw[end..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(raw.len(), |i| end + i);
        let rest = &raw[end..stop];
        let is_space = |b: &u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | 0);
        let start = rest.iter().position(|b| !is_space(b));
        match start {
            None => false,
            Some(i) => rest[i] != b'#',
        }
    }
}

fn block_params_empty(bp: &ruby_prism::BlockParametersNode<'_>) -> bool {
    if bp.locals().iter().next().is_some() {
        return false;
    }
    match bp.parameters() {
        None => true,
        Some(p) => {
            p.requireds().iter().next().is_none()
                && p.optionals().iter().next().is_none()
                && p.rest().is_none()
                && p.posts().iter().next().is_none()
                && p.keywords().iter().next().is_none()
                && p.keyword_rest().is_none()
                && p.block().is_none()
        }
    }
}

fn loc_range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// The Parser range of a block's body (`begin_body`).
fn body_range(body: &Node<'_>) -> (usize, usize) {
    let Some(begin) = body.as_begin_node() else {
        return loc_range(body);
    };
    let compound = begin.statements().and_then(|s| {
        if s.body().iter().next().is_some() {
            Some(loc_range(&s.as_node()))
        } else {
            None
        }
    });
    let mut result = compound;
    if let Some(first) = begin.rescue_clause() {
        let mut bodies = vec![];
        let mut cur = Some(first);
        while let Some(r) = cur {
            let kw = r.keyword_loc();
            let mut end = kw.end() as usize;
            if let Some(last) = r.exceptions().iter().last() {
                end = last.location().end() as usize;
            }
            if let Some(v) = r.reference() {
                end = v.location().end() as usize;
            }
            if let Some(t) = r.then_keyword_loc() {
                end = t.end() as usize;
            }
            if let Some(s) = r.statements()
                && s.body().iter().next().is_some()
            {
                end = s.location().end() as usize;
            }
            bodies.push((kw.start() as usize, end));
            cur = r.subsequent();
        }
        let start = compound.map_or(bodies[0].0, |c| c.0);
        let end = match begin.else_clause() {
            Some(e) => match e.statements() {
                Some(s) if s.body().iter().next().is_some() => s.location().end() as usize,
                _ => e.else_keyword_loc().end() as usize,
            },
            None => bodies.last().unwrap().1,
        };
        result = Some((start, end));
    }
    if let Some(ens) = begin.ensure_clause() {
        let kw = ens.ensure_keyword_loc();
        let start = result.map_or(kw.start() as usize, |r| r.0);
        let end = match ens.statements() {
            Some(s) if s.body().iter().next().is_some() => s.location().end() as usize,
            _ => kw.end() as usize,
        };
        result = Some((start, end));
    }
    result.unwrap_or_else(|| loc_range(body))
}

/// `CheckSingleLineSuitability#to_single_line` (`\s` and `\w` spelled out:
/// Ruby's are ASCII-only).
fn to_single_line(source: &str) -> String {
    use std::sync::OnceLock;
    static RES: OnceLock<[onig::Regex; 5]> = OnceLock::new();
    let res = RES.get_or_init(|| {
        let s = r"[ \t\n\v\f\r]";
        [
            onig::Regex::new(&format!(r#"" *\\\n{s}*'"#)).unwrap(),
            onig::Regex::new(&format!(r#"' *\\\n{s}*""#)).unwrap(),
            onig::Regex::new(&format!(r#"(["']) *\\\n{s}*\1"#)).unwrap(),
            onig::Regex::new(r"\n[ \t\n\v\f\r]*(?=(&)?\.[a-zA-Z0-9_])").unwrap(),
            onig::Regex::new(&format!(r"{s}*\\?\n{s}*")).unwrap(),
        ]
    });
    let out = res[0].replace_all(source, r#"" + '"#);
    let out = res[1].replace_all(&out, r#"' + ""#);
    let out = res[2].replace_all(&out, "");
    let out = res[3].replace_all(&out, "");
    res[4].replace_all(&out, " ")
}

/// `line_length`: characters, leading tabs widened.
fn line_length(line: &str, tab_width: i64) -> i64 {
    let count = line.chars().count() as i64;
    // `line.match?(/^[^\t]/)`: some line starts with anything but a tab.
    if !line.starts_with('\t')
        || line
            .split('\n')
            .skip(1)
            .any(|l| !l.is_empty() && !l.starts_with('\t'))
    {
        return count;
    }
    let index = line.chars().position(|c| c != '\t').unwrap_or(0) as i64;
    count + index * (tab_width - 1)
}

/// `safe_to_split?`'s descendant checks: finds a node that makes it false.
struct SplitWalker<'h> {
    source: &'h [u8],
    index: &'h crate::source::LineIndex,
    heredocs: &'h [Heredoc],
    unsafe_: bool,
}

impl SplitWalker<'_> {
    fn is_heredoc(&self, begin: usize) -> bool {
        self.heredocs.iter().any(|h| h.begin == begin)
    }

    fn multiline(&self, node: &Node<'_>) -> bool {
        let (s, e) = loc_range(node);
        self.index.line_of(s) != self.index.line_of(e)
    }

    /// A regexp's string part keeps its source in Parser: it holds a
    /// newline only when the source does.
    fn regexp_part(&mut self, part: &Node<'_>) {
        let (s, e) = loc_range(part);
        if self.source[s..e].contains(&b'\n') {
            self.unsafe_ = true;
        }
    }
}

impl<'pr> Visit<'pr> for SplitWalker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let bad = match &node {
            Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CaseNode { .. }
            | Node::DefNode { .. }
            | Node::RescueModifierNode { .. } => true,
            Node::BeginNode { .. } => {
                let b = node.as_begin_node().unwrap();
                b.begin_keyword_loc().is_some()
                    || b.rescue_clause().is_some()
                    || b.ensure_clause().is_some()
            }
            Node::InterpolatedStringNode { .. } => self.is_heredoc(loc_range(&node).0),
            // Parser `begin`s: parentheses, interpolations and bodies of
            // several statements.
            Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => {
                self.multiline(&node)
            }
            Node::SymbolNode { .. } => self.multiline(&node),
            _ => false,
        };
        if bad {
            self.unsafe_ = true;
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        let bad = if let Some(s) = node.as_string_node() {
            s.unescaped().contains(&b'\n') || self.is_heredoc(loc_range(&node).0)
        } else if let Some(s) = node.as_x_string_node() {
            s.unescaped().contains(&b'\n')
        } else if node.as_symbol_node().is_some() {
            self.multiline(&node)
        } else if let Some(r) = node.as_regular_expression_node() {
            let c = r.content_loc();
            self.source[c.start() as usize..c.end() as usize].contains(&b'\n')
        } else if let Some(r) = node.as_match_last_line_node() {
            let c = r.content_loc();
            self.source[c.start() as usize..c.end() as usize].contains(&b'\n')
        } else {
            false
        };
        if bad {
            self.unsafe_ = true;
        }
    }

    // Typed children skip `visit_branch_node_enter`, so bodies of several
    // statements (Parser `begin`s) are checked here.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        if node.body().len() >= 2 && self.multiline(&node.as_node()) {
            self.unsafe_ = true;
        }
        ruby_prism::visit_statements_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        // `in pattern if guard`: Parser's `if_guard`, not an `if`.
        let pattern = node.pattern();
        if let Some(i) = pattern.as_if_node() {
            self.visit(&i.predicate());
            if let Some(s) = i.statements() {
                self.visit_statements_node(&s);
            }
        } else if let Some(u) = pattern.as_unless_node() {
            self.visit(&u.predicate());
            if let Some(s) = u.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        for part in node.parts().iter() {
            if part.as_string_node().is_some() {
                self.regexp_part(&part);
            } else {
                self.visit(&part);
            }
        }
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        for part in node.parts().iter() {
            if part.as_string_node().is_some() {
                self.regexp_part(&part);
            } else {
                self.visit(&part);
            }
        }
    }
}

impl<'pr> Finder<'_> {
    fn on_node(&mut self, node: &Node<'pr>) {
        if let Some(call) = node.as_call_node() {
            if let Some(block) = call.block().and_then(|b| b.as_block_node()) {
                self.block_node(call.as_node(), call.location().start() as usize, &block);
            }
        } else if let Some(sup) = node.as_super_node() {
            if let Some(block) = sup.block().and_then(|b| b.as_block_node()) {
                self.block_node(sup.as_node(), sup.location().start() as usize, &block);
            }
        } else if let Some(fwd) = node.as_forwarding_super_node() {
            if let Some(block) = fwd.block() {
                self.block_node(fwd.as_node(), fwd.location().start() as usize, &block);
            }
        } else if let Some(lambda) = node.as_lambda_node() {
            let opening = lambda.opening_loc();
            let closing = lambda.closing_loc();
            let opening = (opening.start() as usize, opening.end() as usize);
            self.check(Block {
                owner: lambda.as_node(),
                begin: lambda.location().start() as usize,
                opening,
                closing: (closing.start() as usize, closing.end() as usize),
                do_line: opening,
                body: lambda.body(),
            });
        }
    }
}
