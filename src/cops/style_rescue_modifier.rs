//! `Style/RescueModifier`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports every `resbody` whose keyword is a
//! `kRESCUE_MOD` token, at its parent `rescue` node, and corrects it into a
//! `begin`/`rescue`/`end` block (`ParenthesesCorrector` removes parentheses
//! around it).
//!
//! Parser node shapes this relies on:
//!
//! * A Parser `rescue` node whose `resbody` is a modifier is Prism's
//!   `RescueModifierNode`: `body` is its `expression`, the `resbody` body its
//!   `rescue_expression`, with the same ranges (an unbracketed `mrhs` is an
//!   `ArrayNode` without `opening_loc`). From Ruby 2.7 on, `a, b = c rescue d`
//!   puts the rescue inside the `masgn` in both ASTs; Parser's Ruby 2.6 and
//!   earlier grammars wrap the `masgn` instead, so those target versions go
//!   to the bridge.
//! * Commissioner calls `on_resbody` after walking the rescue's body and
//!   before the resbody's own children, so a modifier in the body is seen
//!   before the one around it, and one in the rescue expression after it
//!   (`inside_corrected_rescue_body?`, `ignore_node`).
//! * The rescue's parent has a `)` end (`parentheses?`) only when it is a
//!   parenthesized `begin`: Prism's `ParenthesesNode` around a
//!   `StatementsNode` holding the rescue. Its `children` are those
//!   statements. A ternary's branches are the `if`'s children in Parser
//!   (Prism: `StatementsNode`, `ElseNode` in between).
//! * `any_str` heredocs are Prism's (interpolated) string and xstring nodes
//!   whose opening starts with `<<`; `loc.heredoc_end` runs from the start of
//!   the closing line to the end of the terminator (Prism's `closing_loc`
//!   without its line break).
//! * `RangeHelp` positions index Parser's buffer, where `\r\n` is `\n`: the
//!   space moves here step over `\r\n` as one newline.

use super::nodes::{Id, Kind};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Style/RescueModifier";

const MSG: &str = "Avoid using `rescue` in its modifier form.";

pub const COP: super::Cop = super::Cop {
    native: Some(&RescueModifier),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff 4 spec groups + 10 repo dirs (379 offenses), difftest repos (379) and full spec suite (123), autocorrect -a/-A on repos (67+2+1 files) and minicorpus (144 offenses, 136 files); IndentationWidth 0/3/false/'4', Layout/IndentationWidth Width 4/nil, targets 2.7/3.3/3.4, parser_prism and parser_whitequark on scratch edge cases (parens incl. heredoc/comment before `)`, ternary `?`, orphaned comma, CRLF, multibyte, tabs, &., numblock/itblock, endless def, nested rescues); TargetRubyVersion < 2.7 runs in the bridge (Parser wraps a rescued masgn there)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RescueModifier;

struct Configured {
    /// `configured_indentation_width`.
    width: usize,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<i64, String> {
    use crate::config::value::Value;
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::NativeCop for RescueModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        if config.target_ruby_version() < 2.7 {
            return Err("Parser wraps a rescued masgn below Ruby 2.7".into());
        }
        let width = configured_indentation_width(cop_config, config)?;
        // `' ' * width` raises for a negative width (left to upstream).
        let width = usize::try_from(width).map_err(|_| format!("negative width {width}"))?;
        if width > 1 << 16 {
            return Err(format!("indentation width {width}"));
        }
        Ok(Box::new(Configured { width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Finder {
            cfg: self,
            file,
            src: &file.source.raw,
            stack: vec![],
            ignored_depth: 0,
            offenses: vec![],
        };
        let nodes = file.nodes();
        // The old walk ran `on_resbody` after visiting the rescue's
        // expression (its first child) and before its rescue expression:
        // order the rescues by the end of their expression's subtree.
        let mut rescues: Vec<(Id, Id)> = nodes
            .ids_of(Kind::RescueModifierNode)
            .iter()
            .map(|&id| (nodes.subtree(id + 1).end, id))
            .collect();
        rescues.sort_unstable();
        // The rescue expressions of ignored rescues, as id ranges.
        let mut ignored: Vec<std::ops::Range<Id>> = vec![];
        for (_, id) in rescues {
            let node = nodes.node(id).as_rescue_modifier_node().unwrap();
            // The branch nodes the old walk's enter hook had pushed: the
            // entered ancestors, outermost first, and the node itself.
            v.stack.clear();
            v.stack.extend(
                std::iter::once(id)
                    .chain(nodes.ancestors(id))
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            v.stack.reverse();
            v.ignored_depth = ignored.iter().filter(|r| r.contains(&id)).count();
            let operation = node.expression();
            let rescue_expr = node.rescue_expression();
            if v.on_resbody(&node, &operation, &rescue_expr) {
                // The rescue expression is the node's second child, right
                // after the expression's subtree.
                ignored.push(nodes.subtree(id + 1).end..nodes.subtree(id).end);
            }
        }
        v.offenses
    }
}

struct Finder<'a, 'f, 'pr> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    /// The branch nodes being visited, innermost last.
    stack: Vec<&'a Node<'pr>>,
    /// How many rescue expressions of ignored (corrected) rescue nodes
    /// enclose the current node.
    ignored_depth: usize,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

impl<'pr> Finder<'_, '_, 'pr> {
    /// The Parser parent of the node at `stack[i]`, as an index into the
    /// stack, skipping a `StatementsNode` (Parser has none unless it holds
    /// several statements, and then only in a `begin`).
    fn parser_parent(&self, i: usize) -> Option<usize> {
        let p = i.checked_sub(1)?;
        if self.stack[p].as_statements_node().is_some() {
            let gp = p.checked_sub(1)?;
            // A parenthesized `begin` is the statements' parent anyway.
            return Some(gp);
        }
        Some(p)
    }

    /// `on_resbody`; returns whether the rescue node is ignored afterwards.
    fn on_resbody(
        &mut self,
        node: &ruby_prism::RescueModifierNode<'pr>,
        operation: &Node<'pr>,
        rescue_expr: &Node<'pr>,
    ) -> bool {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return false;
        }
        let mut offense = crate::cops::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        );
        let mut ignored = false;
        // `add_offense` runs the block only on enabled lines.
        if self.file.enabled_lines(COP_NAME, begin, end)
            && heredoc_end(rescue_expr, self.src).is_none()
            && self.ignored_depth == 0
        {
            match self.correct(begin, end, operation, rescue_expr) {
                Ok(c) => {
                    ignored = true;
                    if !c.is_empty() {
                        offense.correctable = true;
                        offense.corrector = Some(c);
                    }
                }
                Err(e) => {
                    // The corrector raised: upstream's callback stops before
                    // the offense is added.
                    // At the resbody node, whose callback raised.
                    let kw = node.keyword_loc().start() as usize;
                    let (line, col) = self.file.source.line_index().line_col(kw);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(col as u64),
                        class: match e {
                            crate::corrector::CorrectorError::Clobbering => {
                                "Parser::ClobberingError".into()
                            }
                            crate::corrector::CorrectorError::OutOfBounds => "IndexError".into(),
                        },
                        message: "corrector failed".into(),
                    });
                    return false;
                }
            }
        }
        self.offenses.push(offense);
        ignored
    }

    /// The corrector block, past its `next`s.
    fn correct(
        &self,
        begin: usize,
        end: usize,
        operation: &Node<'pr>,
        rescue_expr: &Node<'pr>,
    ) -> Result<Corrector, crate::corrector::CorrectorError> {
        let src = self.src;
        let mut c = Corrector::new(src.len());
        // The rescue node is the top of the stack.
        let me = self.stack.len() - 1;
        let paren = self
            .parser_parent(me)
            .filter(|&p| self.stack[p].as_parentheses_node().is_some());

        // `correct_rescue_block`.
        let column = crate::cops::util::column(self.file.source, begin);
        let mut node_offset = " ".repeat(column);
        let mut node_indentation = format!("{node_offset}{}", " ".repeat(self.cfg.width));
        if paren.is_some() {
            node_indentation.pop();
            node_offset.pop();
        }
        let (ob, oe) = range(operation);
        if operation
            .as_array_node()
            .is_some_and(|a| a.opening_loc().is_none())
        {
            c.wrap(ob, oe, "[", "]")?;
        }
        c.remove(oe, end)?;
        c.insert_before(ob, oe, format!("begin\n{node_indentation}"))?;
        let (ab, ae) = heredoc_end(operation, src).unwrap_or((ob, oe));
        let (rb, re) = range(rescue_expr);
        let mut clause = Vec::new();
        clause.extend_from_slice(format!("\n{node_offset}rescue\n{node_indentation}").as_bytes());
        clause.extend_from_slice(&src[rb..re]);
        clause.extend_from_slice(format!("\n{node_offset}end").as_bytes());
        c.insert_after(ab, ae, clause)?;

        if let Some(p) = paren {
            self.parentheses_correct(&mut c, p)?;
        }
        Ok(c)
    }

    /// `ParenthesesCorrector.correct(corrector, node)` for the
    /// `ParenthesesNode` at `stack[p]`.
    fn parentheses_correct(
        &self,
        c: &mut Corrector,
        p: usize,
    ) -> Result<(), crate::corrector::CorrectorError> {
        let src = self.src;
        let node = self.stack[p].as_parentheses_node().unwrap();
        let open = node.opening_loc();
        let close = node.closing_loc();
        let (open_b, open_e) = (open.start() as usize, open.end() as usize);
        let (close_b, close_e) = (close.start() as usize, close.end() as usize);
        let children: Vec<Node<'pr>> = match node.body() {
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
            None => vec![],
        };
        let last_child = children.last();

        // Remove `(` and the space after it.
        let e = final_pos_right(src, open_e, false, true, true);
        c.remove(open_b, e)?;

        // `remove_close_paren`.
        let after = text_after_close_paren(src, close_e);
        let heredoc_before = last_child.is_some_and(|lc| {
            let mut v = Heredocs { src, ends: vec![] };
            v.visit(lc);
            v.ends.iter().any(|&(_, e)| e <= close_b)
        });
        if heredoc_before && (after.starts_with(b".") || after.starts_with(b"&.")) {
            let b = final_pos_left(src, close_b, false, true, false);
            c.replace(b, close_e, "\n")?;
        } else {
            let comment_swallows = last_child.is_some_and(|lc| {
                let body_end = lc.location().end() as usize;
                body_end < close_b
                    && comment_line(&src[body_end..close_b])
                    && !after.is_empty()
                    && !after.starts_with(b"#")
            });
            let b = final_pos_left(src, close_b, false, !comment_swallows, false);
            c.remove(b, close_e)?;
        }

        // `handle_orphaned_comma`.
        let line_b = crate::cops::util::line_start_of(self.file.source, close_b);
        let line_e = crate::cops::util::line_end_of(src, close_b);
        let line = &src[line_b..line_e];
        if paren_comma_at_start(line) {
            let b = final_pos_left(src, close_b, true, true, true);
            let mut e = close_e;
            let heredoc_last = children.last().and_then(|lc| heredoc_of(lc, src));
            if heredoc_last.is_some() {
                e += comma_after_paren_len(line);
            }
            c.remove(b, e)?;
            if let (Some(lc), Some(_)) = (children.last(), heredoc_last) {
                let (lb, le) = range(lc);
                c.insert_after(lb, le, ",")?;
            }
        }

        // A ternary condition followed directly by `?`.
        if let Some(q) = self.ternary_question(p) {
            let idx = self.file.source.line_index();
            let last_column = idx.line_col(close_e).1;
            let q_column = idx.line_col(q).1;
            if last_column == q_column {
                c.insert_after(close_b, close_e, " ")?;
            }
        }
        Ok(())
    }

    /// The `?` of the ternary that is the Parser parent of `stack[p]`.
    fn ternary_question(&self, p: usize) -> Option<usize> {
        let mut i = p.checked_sub(1)?;
        if self.stack[i].as_statements_node().is_some() {
            i = i.checked_sub(1)?;
            if self.stack[i].as_else_node().is_some() {
                i = i.checked_sub(1)?;
            }
        }
        let f = self.stack[i].as_if_node()?;
        if f.if_keyword_loc().is_some() {
            return None;
        }
        let q = f.then_keyword_loc()?;
        (q.as_slice() == b"?").then(|| q.start() as usize)
    }
}

/// `#[^\n]*\n` somewhere in `text`.
fn comment_line(text: &[u8]) -> bool {
    text.iter()
        .position(|&b| b == b'#')
        .is_some_and(|i| text[i..].contains(&b'\n'))
}

/// `close_paren.source_line[(close_paren.column + 1)..].to_s.lstrip`.
fn text_after_close_paren(src: &[u8], close_e: usize) -> &[u8] {
    let line_e = crate::cops::util::line_end_of(src, close_e);
    let rest = &src[close_e.min(line_e)..line_e];
    let skip = rest
        .iter()
        .position(|&b| !(b == 0 || crate::cops::util::is_space(b)))
        .unwrap_or(rest.len());
    &rest[skip..]
}

/// `line.start_with?(/\s*\)\s*,/)`.
fn paren_comma_at_start(line: &[u8]) -> bool {
    let mut i = 0;
    while i < line.len() && crate::cops::util::is_space(line[i]) {
        i += 1;
    }
    if line.get(i) != Some(&b')') {
        return false;
    }
    i += 1;
    while i < line.len() && crate::cops::util::is_space(line[i]) {
        i += 1;
    }
    line.get(i) == Some(&b',')
}

/// `line.match(/(?<=\))\s*,/)[0].size`.
fn comma_after_paren_len(line: &[u8]) -> usize {
    for p in 1..=line.len() {
        if line[p - 1] != b')' {
            continue;
        }
        let mut i = p;
        while i < line.len() && crate::cops::util::is_space(line[i]) {
            i += 1;
        }
        if line.get(i) == Some(&b',') {
            return i + 1 - p;
        }
    }
    0
}

/// The newline (Parser's `\n`, `\r\n` in the raw source) ending at `pos`.
fn newline_before(src: &[u8], pos: usize) -> usize {
    if pos >= 1 && src[pos - 1] == b'\n' {
        if pos >= 2 && src[pos - 2] == b'\r' {
            2
        } else {
            1
        }
    } else {
        0
    }
}

/// The newline starting at `pos`.
fn newline_at(src: &[u8], pos: usize) -> usize {
    match src.get(pos) {
        Some(b'\n') => 1,
        Some(b'\r') if src.get(pos + 1) == Some(&b'\n') => 2,
        _ => 0,
    }
}

/// `RangeHelp#final_pos` moving right from `pos`.
fn final_pos_right(
    src: &[u8],
    mut pos: usize,
    continuations: bool,
    newlines: bool,
    whitespace: bool,
) -> usize {
    while matches!(src.get(pos), Some(b' ' | b'\t')) {
        pos += 1;
    }
    if continuations {
        while src.get(pos) == Some(&b'\\') && newline_at(src, pos + 1) > 0 {
            pos += 1 + newline_at(src, pos + 1);
        }
    }
    if newlines {
        loop {
            let n = newline_at(src, pos);
            if n == 0 {
                break;
            }
            pos += n;
        }
    }
    if whitespace {
        while src
            .get(pos)
            .is_some_and(|&b| crate::cops::util::is_space(b))
        {
            pos += 1;
        }
    }
    pos
}

/// `RangeHelp#final_pos` moving left from `pos`.
fn final_pos_left(
    src: &[u8],
    mut pos: usize,
    continuations: bool,
    newlines: bool,
    whitespace: bool,
) -> usize {
    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    if continuations {
        loop {
            let n = newline_before(src, pos);
            if n == 0 || pos < n + 1 || src[pos - n - 1] != b'\\' {
                break;
            }
            pos -= n + 1;
        }
    }
    if newlines {
        loop {
            let n = newline_before(src, pos);
            if n == 0 {
                break;
            }
            pos -= n;
        }
    }
    if whitespace {
        while pos > 0 && crate::cops::util::is_space(src[pos - 1]) {
            pos -= 1;
        }
    }
    pos
}

/// `loc.heredoc_end` of a heredoc `str`/`dstr`/`xstr`: `(begin, end)`.
fn heredoc_of(n: &Node<'_>, src: &[u8]) -> Option<(usize, usize)> {
    let (open, close) = match n {
        Node::StringNode { .. } => {
            let s = n.as_string_node().unwrap();
            (s.opening_loc()?, s.closing_loc()?)
        }
        Node::InterpolatedStringNode { .. } => {
            let s = n.as_interpolated_string_node().unwrap();
            (s.opening_loc()?, s.closing_loc()?)
        }
        Node::XStringNode { .. } => {
            let s = n.as_x_string_node().unwrap();
            (s.opening_loc(), s.closing_loc())
        }
        Node::InterpolatedXStringNode { .. } => {
            let s = n.as_interpolated_x_string_node().unwrap();
            (s.opening_loc(), s.closing_loc())
        }
        _ => return None,
    };
    if !open.as_slice().starts_with(b"<<") {
        return None;
    }
    let begin = close.start() as usize;
    let mut end = close.end() as usize;
    if end > begin && src[end - 1] == b'\n' {
        end -= 1;
        if end > begin && src[end - 1] == b'\r' {
            end -= 1;
        }
    }
    Some((begin, end))
}

/// Every heredoc's `heredoc_end` in a subtree.
struct Heredocs<'s> {
    src: &'s [u8],
    ends: Vec<(usize, usize)>,
}

impl<'pr> Visit<'pr> for Heredocs<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if let Some(r) = heredoc_of(&node, self.src) {
            self.ends.push(r);
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if let Some(r) = heredoc_of(&node, self.src) {
            self.ends.push(r);
        }
    }
}

/// `heredoc_end(node)`: the `heredoc_end` ending last in the subtree.
fn heredoc_end(n: &Node<'_>, src: &[u8]) -> Option<(usize, usize)> {
    let mut v = Heredocs { src, ends: vec![] };
    v.visit(n);
    let mut best: Option<(usize, usize)> = None;
    for r in v.ends {
        if best.is_none_or(|b| r.1 > b.1) {
            best = Some(r);
        }
    }
    best
}
