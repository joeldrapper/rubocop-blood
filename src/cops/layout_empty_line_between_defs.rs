//! `Layout/EmptyLineBetweenDefs`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) walks every Parser `begin` node and checks each
//! pair of consecutive children that are both "candidates" (a `def`/`defs`,
//! `class`, `module`, or a macro listed in `DefLikeMacros`). In Prism terms:
//!
//! * a Parser `begin` is a `StatementsNode` with two or more statements,
//!   except the statements of an explicit `begin ... end` without
//!   `rescue`/`ensure` (Parser's `kwbegin` holds those directly);
//! * a macro is a receiverless call (`send`), or a block whose call is one
//!   (`foo do end`, `-> {}` as `lambda`, `super do end` as `super`), in
//!   macro scope: `in_macro_scope?` is tracked down the tree with the
//!   Parser shape (root, `class`/`module`/`sclass`/class constructors set
//!   it; `begin`/`kwbegin`/blocks/`if` branches pass it on; anything else
//!   clears it);
//! * a node's end is its range's end, or the end of the last heredoc
//!   terminator below it when that is later (Parser's `heredoc_end` stops
//!   before the line break; Prism's closing includes it).
//!
//! `processed_source.lines` stops at `__END__` after the last token, which
//! never reaches the lines between two definitions, so no tokens are needed.
//!
//! Upstream bug reproduced: when the first definition has no line break
//! after it (`def a\nend; def b; end` at the end of a file without a final
//! newline) the correction raises (`nil > Integer`), which aborts the cop's
//! `on_begin` for the rest of that `begin` node; no offense is added for
//! that pair or any later pair of the same node. The error is reported as
//! upstream's `Commissioner` does, at the `begin` node's line and column.

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{
    BeginNode, BlockNode, CallNode, ForwardingSuperNode, IfNode, LambdaNode, Node, NodeList,
    StatementsNode, SuperNode, UnlessNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/EmptyLineBetweenDefs";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EmptyLineBetweenDefs),
    notes: "Verified 0 diffs: spec corpus, 5 src + 5 default repos, src repos under stress configs (each of the Method/Class/ModuleDefs flags off, AllowAdjacentOneLineDefs both ways, NumberOfEmptyLines 0/2/[1]/[0,1]/[1,2]/[2,1], a 60-name DefLikeMacros) and under Ruby 3.4 + parser_prism; adversarial files (CRLF, binary encoding, heredocs, no final newline, __END__, directives, numbered/it blocks, lambdas, super blocks, class constructors, multiline-call one-line blocks) at Ruby 2.7/3.3/3.4; -a/-A identical on all of those plus 2 repos. Fixed: a block's single_line? is its braces/do-end on one line. Non-integer NumberOfEmptyLines and non-string DefLikeMacros go to the bridge.",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EmptyLineBetweenDefs;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    method_defs: bool,
    class_defs: bool,
    module_defs: bool,
    allow_adjacent_one_line: bool,
    /// `DefLikeMacros`, as method names.
    macros: Vec<Vec<u8>>,
    /// `Array(NumberOfEmptyLines).first` / `.last`.
    min: i64,
    max: i64,
}

impl super::NativeCop for EmptyLineBetweenDefs {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        // `cop_config.fetch('DefLikeMacros', []).map(&:to_sym)`.
        let macros = match cop_config.get("DefLikeMacros") {
            None => vec![],
            Some(Value::Array(a)) => a
                .iter()
                .map(|v| match v {
                    Value::Str(s) | Value::Sym(s) => Ok(s.as_bytes().to_vec()),
                    other => Err(format!("unsupported DefLikeMacros entry {}", other.to_s())),
                })
                .collect::<Result<_, _>>()?,
            Some(other) => return Err(format!("unsupported DefLikeMacros {}", other.to_s())),
        };
        let (min, max) = match cop_config.get("NumberOfEmptyLines") {
            Some(Value::Int(i)) => (*i, *i),
            Some(Value::Array(a)) => match (a.first(), a.last()) {
                (Some(Value::Int(first)), Some(Value::Int(last))) => (*first, *last),
                _ => return Err("unsupported NumberOfEmptyLines array".into()),
            },
            other => {
                return Err(format!(
                    "unsupported NumberOfEmptyLines {}",
                    other.map_or("nil".to_string(), |v| v.to_s())
                ));
            }
        };
        Ok(Box::new(Settings {
            method_defs: truthy("EmptyLineBetweenMethodDefs"),
            class_defs: truthy("EmptyLineBetweenClassDefs"),
            module_defs: truthy("EmptyLineBetweenModuleDefs"),
            allow_adjacent_one_line: truthy("AllowAdjacentOneLineDefs"),
            macros,
            min,
            max,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let idx = file.source.line_index();
        let enabled = |b, e| file.enabled_lines(COP_NAME, b, e);
        let eq = super::util::ParserEq::for_file(file);
        let (offenses, errors) = if self.macros.is_empty() {
            check_indexed(&file.source.raw, idx, file.nodes(), self, eq, &enabled)
        } else {
            check(
                &file.source.raw,
                idx,
                &file.parse.node(),
                self,
                eq,
                &enabled,
            )
        };
        for begin in errors {
            let (line, column) = idx.line_col(begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `>' for nil".into(),
            });
        }
        offenses
    }
}

/// Runs the cop over one parsed file: the offenses, and the start of each
/// `begin` node whose `on_begin` raised upstream.
pub fn check(
    src: &[u8],
    idx: &LineIndex,
    root: &Node<'_>,
    cfg: &Settings,
    eq: super::util::ParserEq<'_>,
    enabled: &dyn Fn(usize, usize) -> bool,
) -> (Vec<Offense>, Vec<usize>) {
    let mut v = Checker {
        eq,
        src,
        idx,
        cfg,
        has_heredoc: src.windows(2).any(|w| w == b"<<"),
        scope: true,
        stack: Vec::new(),
        offenses: Vec::new(),
        seen: HashSet::new(),
        opener: None,
        errors: Vec::new(),
        enabled,
    };
    v.visit(root);
    (v.offenses, v.errors)
}

/// [`check`] without `DefLikeMacros`, from the shared walk: macro scope
/// then never matters (only a macro needs it), so each Parser `begin` is
/// checked as [`check`] reaches it, in preorder: every `StatementsNode` of
/// two or more statements except those of a `begin` without
/// `rescue`/`ensure` (`Checker::visit_children`), whose error position is
/// that of the `( ... )` or `#{ ... }` holding the statements, if any.
fn check_indexed(
    src: &[u8],
    idx: &LineIndex,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: &Settings,
    eq: super::util::ParserEq<'_>,
    enabled: &dyn Fn(usize, usize) -> bool,
) -> (Vec<Offense>, Vec<usize>) {
    use super::nodes::Kind as K;
    debug_assert!(cfg.macros.is_empty());
    let mut v = Checker {
        eq,
        src,
        idx,
        cfg,
        has_heredoc: src.windows(2).any(|w| w == b"<<"),
        scope: true,
        stack: Vec::new(),
        offenses: Vec::new(),
        seen: HashSet::new(),
        opener: None,
        errors: Vec::new(),
        enabled,
    };
    // No pair of candidates without two `def`/`class`/`module` nodes.
    if nodes.ids_of(K::DefNode).len()
        + nodes.ids_of(K::ClassNode).len()
        + nodes.ids_of(K::ModuleNode).len()
        < 2
    {
        return (v.offenses, v.errors);
    }
    for (id, node) in nodes.of(K::StatementsNode) {
        let st = node.as_statements_node().unwrap();
        let body = st.body();
        if body.len() < 2 {
            continue;
        }
        let parent = nodes.parent(id);
        let opener = match parent.map(|p| (p, nodes.kind(p))) {
            Some((p, K::BeginNode)) => {
                let b = nodes.node(p).as_begin_node().unwrap();
                if b.rescue_clause().is_none() && b.ensure_clause().is_none() {
                    continue;
                }
                None
            }
            Some((p, K::ParenthesesNode | K::EmbeddedStatementsNode)) => {
                Some(nodes.node(p).location().start() as usize)
            }
            _ => None,
        };
        let begin = opener.unwrap_or(st.location().start() as usize);
        // Macro scope only matters for a macro: any value does.
        v.check_begin(&body, false, begin);
    }
    (v.offenses, v.errors)
}

/// What a candidate is, for the message and the offense range.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Method,
    Class,
    Module,
    Send,
    Block,
}

impl Kind {
    /// `node_type`.
    fn name(self) -> &'static str {
        match self {
            Kind::Method => "method",
            Kind::Class => "class",
            Kind::Module => "module",
            Kind::Send => "send",
            Kind::Block => "block",
        }
    }
}

struct Candidate<'pr> {
    kind: Kind,
    node: Node<'pr>,
    /// The node's range (`source_range`).
    start: usize,
    end: usize,
    /// `def_location`.
    loc: (usize, usize),
    /// `single_line?`: for a block (`BlockNode#single_line?`) its opening
    /// and closing (`{`/`}`, `do`/`end`) are on one line, whatever the
    /// call's arguments span; for anything else its range is on one line.
    single: bool,
}

/// The opening and closing of a block candidate's block (`loc.begin`,
/// `loc.end`).
fn block_delims(node: &Node<'_>) -> Option<(usize, usize)> {
    let pair = |o: ruby_prism::Location<'_>, c: ruby_prism::Location<'_>| {
        Some((o.start() as usize, c.start() as usize))
    };
    if let Some(l) = node.as_lambda_node() {
        return pair(l.opening_loc(), l.closing_loc());
    }
    let block = if let Some(c) = node.as_call_node() {
        c.block()
    } else if let Some(s) = node.as_super_node() {
        s.block()
    } else {
        return node
            .as_forwarding_super_node()?
            .block()
            .and_then(|b| pair(b.opening_loc(), b.closing_loc()));
    };
    let b = block?.as_block_node()?;
    pair(b.opening_loc(), b.closing_loc())
}

struct Checker<'a> {
    /// Parser node equality, for conditions ([`super::util::ParserEq::condition_is_branch`]).
    eq: super::util::ParserEq<'a>,
    src: &'a [u8],
    idx: &'a LineIndex,
    cfg: &'a Settings,
    /// The file has `<<` somewhere, so a node may hold a heredoc.
    has_heredoc: bool,
    /// `in_macro_scope?` for a Parser node at the position being visited.
    scope: bool,
    stack: Vec<bool>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
    /// Where the `begin` of the next statements starts when it has a
    /// `loc.begin` (`(`, `#{`); otherwise it starts at its first child.
    opener: Option<usize>,
    /// Start of each `begin` whose `on_begin` raised.
    errors: Vec<usize>,
    /// `enabled_lines?` for an offense range.
    enabled: &'a dyn Fn(usize, usize) -> bool,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// `(send #global_const?({:Class :Module :Struct}) :new ...)` or
/// `(send #global_const?(:Data) :define ...)`: the call part of
/// `class_constructor?`.
fn class_constructor_call(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation() {
        return false;
    }
    let Some(recv) = call.receiver() else {
        return false;
    };
    let cname: &[u8] = if let Some(c) = recv.as_constant_read_node() {
        c.name().as_slice()
    } else if let Some(c) = recv.as_constant_path_node() {
        if c.parent().is_some() {
            return false;
        }
        match c.name() {
            Some(n) => n.as_slice(),
            None => return false,
        }
    } else {
        return false;
    };
    match call.name().as_slice() {
        b"new" => matches!(cname, b"Class" | b"Module" | b"Struct"),
        b"define" => cname == b"Data",
        _ => false,
    }
}

/// Every byte Ruby's `lstrip` removes.
fn is_strip_space(b: u8) -> bool {
    matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')
}

/// The largest heredoc `heredoc_end.end_pos` below a node.
struct HeredocEnd<'a> {
    src: &'a [u8],
    max: Option<usize>,
}

impl HeredocEnd<'_> {
    fn add(
        &mut self,
        opening: Option<ruby_prism::Location<'_>>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let (Some(o), Some(c)) = (opening, closing) else {
            return;
        };
        if !o.as_slice().starts_with(b"<<") {
            return;
        }
        let mut e = c.end() as usize;
        if e > c.start() as usize && self.src[e - 1] == b'\n' {
            e -= 1;
            if e > c.start() as usize && self.src[e - 1] == b'\r' {
                e -= 1;
            }
        }
        self.max = Some(self.max.map_or(e, |m| m.max(e)));
    }
}

impl<'pr> Visit<'pr> for HeredocEnd<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.add(node.opening_loc(), node.closing_loc());
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(Some(node.opening_loc()), Some(node.closing_loc()));
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.add(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.add(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl<'a> Checker<'a> {
    /// `candidate?`, for a child of a `begin` whose children have macro
    /// scope `scope`.
    fn candidate<'pr>(&self, node: Node<'pr>, scope: bool) -> Option<Candidate<'pr>> {
        let (start, end) = range(&node);
        let (kind, loc) = self.classify(&node, scope, start, end)?;
        let (first, last) = match kind {
            Kind::Block => block_delims(&node).unwrap_or((start, end)),
            _ => (start, end),
        };
        let single = self.idx.line_of(first) == self.idx.line_of(last);
        Some(Candidate {
            kind,
            node,
            start,
            end,
            loc,
            single,
        })
    }

    fn classify(
        &self,
        node: &Node<'_>,
        scope: bool,
        start: usize,
        end: usize,
    ) -> Option<(Kind, (usize, usize))> {
        if let Some(d) = node.as_def_node() {
            if !self.cfg.method_defs {
                return None;
            }
            let kw = d.def_keyword_loc();
            return Some((
                Kind::Method,
                (kw.start() as usize, d.name_loc().end() as usize),
            ));
        }
        if let Some(c) = node.as_class_node() {
            if !self.cfg.class_defs {
                return None;
            }
            let kw = c.class_keyword_loc();
            return Some((
                Kind::Class,
                (
                    kw.start() as usize,
                    c.constant_path().location().end() as usize,
                ),
            ));
        }
        if let Some(m) = node.as_module_node() {
            if !self.cfg.module_defs {
                return None;
            }
            let kw = m.module_keyword_loc();
            return Some((
                Kind::Module,
                (
                    kw.start() as usize,
                    m.constant_path().location().end() as usize,
                ),
            ));
        }
        // `macro_candidate?`: the dispatch must be receiverless and in macro
        // scope (its parent is the `begin`, or the block whose parent is).
        let (kind, name): (Kind, &[u8]) = if let Some(call) = node.as_call_node() {
            if call.receiver().is_some() {
                return None;
            }
            let block = call.block().is_some_and(|b| b.as_block_node().is_some());
            (
                if block { Kind::Block } else { Kind::Send },
                call.name().as_slice(),
            )
        } else if node.as_lambda_node().is_some() {
            (Kind::Block, b"lambda")
        } else if let Some(s) = node.as_super_node() {
            if !s.block().is_some_and(|b| b.as_block_node().is_some()) {
                return None;
            }
            (Kind::Block, b"super")
        } else {
            // `zsuper` with a block; anything else is no candidate.
            node.as_forwarding_super_node()?.block()?;
            (Kind::Block, b"super")
        };
        if !scope || !self.cfg.macros.iter().any(|m| m == name) {
            return None;
        }
        Some((kind, (start, end)))
    }

    /// `on_begin` for a Parser `begin` with these children.
    fn check_begin(&mut self, body: &NodeList<'_>, scope: bool, begin: usize) {
        let mut prev: Option<Candidate<'_>> = None;
        for n in body.iter() {
            let cur = self.candidate(n, scope);
            if let (Some(p), Some(c)) = (&prev, &cur)
                && !self.check_defs(p, c)
            {
                // Upstream raised: the rest of this `on_begin` is skipped.
                self.errors.push(begin);
                return;
            }
            prev = cur;
        }
    }

    /// `end_loc(node).end_pos`.
    fn end_loc(&self, c: &Candidate<'_>) -> usize {
        if !self.has_heredoc {
            return c.end;
        }
        let mut h = HeredocEnd {
            src: self.src,
            max: None,
        };
        // `each_descendant`: the node itself is never a string.
        h.visit(&c.node);
        match h.max {
            Some(m) if m > c.end => m,
            _ => c.end,
        }
    }

    /// The bytes of the 0-based line `i` without its line break.
    fn line(&self, i: usize) -> &'a [u8] {
        let start = self.idx.line_start(i);
        let end = if i + 1 < self.idx.line_count() {
            self.idx.line_start(i + 1) - 1
        } else {
            self.src.len()
        };
        &self.src[start..end]
    }

    /// `check_defs`; false when upstream raises.
    fn check_defs(&mut self, prev: &Candidate<'_>, node: &Candidate<'_>) -> bool {
        let end_pos = self.end_loc(prev);
        // `lines_between_defs`: 0-based `def_end(prev)` .. `def_start(node) - 2`.
        let first = self.idx.line_of(end_pos) + 1;
        let last = self.idx.line_of(node.start) as i64 - 1;
        let blanks: Vec<bool> = if last < 0 {
            vec![]
        } else {
            (first..=last as usize)
                .map(|i| self.line(i).iter().all(|&b| is_strip_space(b)))
                .collect()
        };
        let count = blanks.iter().filter(|&&b| b).count() as i64;

        if self.cfg.min <= count && count <= self.cfg.max {
            return true;
        }
        // `multiple_blank_lines_groups?`
        let blank_start = blanks.iter().rposition(|&b| b);
        let non_blank_end = blanks.iter().position(|&b| !b);
        if let (Some(bs), Some(nb)) = (blank_start, non_blank_end)
            && bs > nb
        {
            return true;
        }
        if prev.single && node.single && self.cfg.allow_adjacent_one_line {
            return true;
        }

        if self.seen.contains(&node.loc) {
            return true;
        }
        self.seen.insert(node.loc);

        // `add_offense` runs the corrector block only on enabled lines.
        let (edits, corrector) = if (self.enabled)(node.loc.0, node.loc.1) {
            match self.correction(end_pos, node, count) {
                Some(c) => c,
                None => return false,
            }
        } else {
            (vec![], None)
        };

        let expected = if self.cfg.min != self.cfg.max {
            format!("{}..{} empty lines", self.cfg.min, self.cfg.max)
        } else {
            let lines = if self.cfg.max == 1 { "line" } else { "lines" };
            format!("{} empty {}", self.cfg.max, lines)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Expected {} between {} definitions; found {}.",
                expected,
                node.kind.name(),
                count
            ),
            begin: node.loc.0,
            end: node.loc.1,
            correctable: true,
            edits,
            corrector,
            ..Default::default()
        });
        true
    }

    /// `autocorrect`'s correction: `corrector.remove` as an edit, or
    /// `corrector.insert_after(range_between(newline_pos, newline_pos + 1))`
    /// as a corrector; `None` when upstream raises.
    fn correction(
        &self,
        end_pos: usize,
        node: &Candidate<'_>,
        count: i64,
    ) -> Option<(Vec<Edit>, Option<Corrector>)> {
        // `autocorrect`: the first line break after the first definition.
        let Some(nl) = self.src[end_pos..].iter().position(|&b| b == b'\n') else {
            // `nil > begin_pos` raises NoMethodError.
            return None;
        };
        let nl = end_pos + nl;
        // (byte where the newline character starts, byte just after it)
        let (nl_start, nl_after) = if nl > node.start {
            // `newline_pos = begin_pos - 1`: the character before the node.
            let mut b = node.start - 1;
            while b > 0 && (self.src[b] & 0xC0) == 0x80 {
                b -= 1;
            }
            (b, node.start)
        } else if nl > 0 && self.src[nl - 1] == b'\r' {
            (nl - 1, nl + 1)
        } else {
            (nl, nl + 1)
        };
        Some(if count > self.cfg.max {
            let difference = (count - self.cfg.max) as usize;
            let mut e = nl_start;
            for _ in 0..difference {
                e = self.next_char(e);
            }
            let edit = Edit {
                begin: nl_start,
                end: e,
                replacement: vec![],
                replacement_json: None,
            };
            (vec![edit], None)
        } else {
            let difference = (self.cfg.min - count) as usize;
            let mut corrector = Corrector::new(self.src.len());
            corrector
                .insert_after(nl_start, nl_after, vec![b'\n'; difference])
                .ok()?;
            (vec![], Some(corrector))
        })
    }

    /// The byte after the buffer character at `b` (a CRLF is one `\n`).
    fn next_char(&self, b: usize) -> usize {
        let src = self.src;
        if b >= src.len() {
            return b + 1;
        }
        if src[b] == b'\r' && src.get(b + 1) == Some(&b'\n') {
            return b + 2;
        }
        let mut e = b + 1;
        while e < src.len() && (src[e] & 0xC0) == 0x80 {
            e += 1;
        }
        e
    }

    /// Visits statements that are direct children of a Parser node (a
    /// `kwbegin`), not a `begin` of their own.
    fn visit_children(&mut self, node: &StatementsNode<'_>) {
        for n in node.body().iter() {
            self.visit(&n);
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(self.scope);
        self.scope = match node {
            // Transparent, Parser wrappers, or handled by their own visit.
            Node::ProgramNode { .. }
            | Node::StatementsNode { .. }
            | Node::ElseNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::ArgumentsNode { .. }
            | Node::BlockNode { .. }
            | Node::BeginNode { .. }
            | Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CallNode { .. }
            | Node::SuperNode { .. }
            | Node::ForwardingSuperNode { .. }
            | Node::LambdaNode { .. } => self.scope,
            Node::ClassNode { .. } | Node::ModuleNode { .. } | Node::SingletonClassNode { .. } => {
                true
            }
            _ => false,
        };
    }

    fn visit_branch_node_leave(&mut self) {
        self.scope = self.stack.pop().unwrap_or(true);
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        let opener = self.opener.take();
        let body = node.body();
        if body.len() >= 2 {
            let begin = opener.unwrap_or(node.location().start() as usize);
            self.check_begin(&body, self.scope, begin);
        }
        self.visit_children(node);
    }

    fn visit_parentheses_node(&mut self, node: &ruby_prism::ParenthesesNode<'pr>) {
        if let Some(b) = node.body() {
            if b.as_statements_node().is_some() {
                self.opener = Some(node.location().start() as usize);
            }
            self.visit(&b);
        }
    }

    fn visit_embedded_statements_node(&mut self, node: &ruby_prism::EmbeddedStatementsNode<'pr>) {
        if let Some(st) = node.statements() {
            self.opener = Some(node.location().start() as usize);
            self.visit_statements_node(&st);
        }
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        let own = self.scope;
        let plain = node.rescue_clause().is_none() && node.ensure_clause().is_none();
        if let Some(st) = node.statements() {
            if plain {
                self.visit_children(&st);
            } else {
                self.scope = false;
                self.visit_statements_node(&st);
            }
        }
        self.scope = false;
        if let Some(r) = node.rescue_clause() {
            self.visit_rescue_node(&r);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(e) = node.ensure_clause() {
            self.visit_ensure_node(&e);
        }
        self.scope = own;
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        let own = self.scope;
        self.scope = own && self.eq.condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = own;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit(&s);
        }
        self.scope = own;
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        let own = self.scope;
        self.scope = own && self.eq.condition_is_branch(&node.as_node());
        self.visit(&node.predicate());
        self.scope = own;
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        self.scope = own;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let own = self.scope;
        // The send's children are in macro scope when it is a class
        // constructor; so is the body of its block.
        let ctor = class_constructor_call(node);
        self.scope = ctor;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            if b.as_block_node().is_some() {
                self.scope = ctor || own;
            }
            self.visit(&b);
        }
        self.scope = own;
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        let own = self.scope;
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        self.scope = own;
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.scope = own;
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        let own = self.scope;
        self.scope = false;
        if let Some(a) = node.arguments() {
            self.visit_arguments_node(&a);
        }
        if let Some(b) = node.block() {
            if b.as_block_node().is_some() {
                self.scope = own;
            }
            self.visit(&b);
        }
        self.scope = own;
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.visit_block_node(&b);
        }
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        let own = self.scope;
        if let Some(p) = node.parameters() {
            self.scope = false;
            self.visit(&p);
        }
        self.scope = own;
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.scope = own;
    }
}
