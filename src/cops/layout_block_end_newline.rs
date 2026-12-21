//! `Layout/BlockEndNewline`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment` (included, unused) and
//! `Util#begins_its_line?`/`#same_line?`) needs no tokens. What it needs
//! from the Parser AST, reconstructed here:
//!
//! * every Parser block: a call, `super` or zsuper with a literal block, and
//!   a lambda literal; `single_line?` compares the lines of its opening
//!   (`{`/`do`) and closing (`}`/`end`);
//! * `node.children.compact.last`: the body, else the `args` node. An
//!   `args` without pipes or parentheses has no expression, so upstream's
//!   `offense_range` raises `NoMethodError` (undefined method `end' for nil)
//!   for an empty, unparameterised block whose end does not begin its line
//!   (`foo do\n; end`); `Commissioner` rescues it at the block, and this port
//!   records the same error ([`super::FileContext::cop_error`]);
//! * the end of the body's expression. For a `do` body with `rescue`/
//!   `ensure` it follows Parser's `eh_keyword_map`/`rescue_body_map`, where
//!   the engines differ on a `rescue` without statements: parser_whitequark
//!   ends it at a `then` keyword, or at a `;` after the header with only
//!   blanks and escaped line breaks between;
//!   `Prism::Translation::Parser` ignores `then` and ends it at a
//!   `;` after any whitespace (`srange_semicolon`). Other engines go to the
//!   bridge;
//! * `last_heredoc_argument`: the last `str` heredoc among a `send`'s
//!   arguments, else its receiver's. A heredoc is a Parser `str` only when
//!   it has exactly one body line (an interpolating heredoc joins lines
//!   ending in a line continuation); an empty one, one with interpolation or
//!   with several lines is a `dstr`, which upstream skips. `heredoc_end` is
//!   the terminator line without its line break.
//!
//! The correction replaces the range from the body's end through the
//! closing with a line break and that text left-stripped (`edits`), or,
//! with a heredoc argument whose terminator follows the closing, removes the
//! text from the body's end to the end of the code on the closing's line and
//! inserts it after the terminator (a [`crate::corrector::Corrector`], as
//! upstream calls `remove` and `insert_after`). No correction when a
//! descendant block ending on the same line would take the heredoc path.

use super::nodes::Kind as NodeKind;
use super::util::{begins_its_line, column, is_space, line_end_of, line0};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Layout/BlockEndNewline";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BlockEndNewline),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g02, 27 offenses), all 10 corpus variants (54), rubocop spec suite (67; -a/-A on a 506-file mini corpus, 94), edge cases (32 files + 2 binary, 224-231 offenses per config) at TargetRubyVersion 2.7/3.3/3.4 and ParserEngine parser_prism on 3.3 (do/brace/lambda/super/zsuper, &., numblock/itblock, empty and `;` bodies incl. upstream NoMethodError, rescue/else/ensure with then/`;`/line continuations, heredoc arguments incl. nested blocks and comments, CRLF, Latin-1, Shift_JIS, binary); other ParserEngine values go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct BlockEndNewline;

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Settings {
    /// `ParserEngine: parser_prism` (else `parser_whitequark`).
    prism: bool,
}

impl super::NativeCop for BlockEndNewline {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let prism = match config.parser_engine().as_str() {
            "parser_prism" => true,
            "parser_whitequark" => false,
            _ => return Err("unsupported ParserEngine".into()),
        };
        Ok(Box::new(Settings { prism }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            prism: self.prism,
            offenses: vec![],
        };
        let nodes = file.nodes();
        let kinds = [
            NodeKind::CallNode,
            NodeKind::SuperNode,
            NodeKind::ForwardingSuperNode,
            NodeKind::LambdaNode,
        ];
        for id in nodes.ids_of_any(&kinds) {
            // The old walk looked at nodes in `visit_branch_node_enter`.
            if nodes.entered(id) {
                with_block(nodes.node(id), |blk| w.on_block(blk));
            }
        }
        w.offenses
    }
}

/// Parser's block flavour: `children.compact.last` is the body for a
/// `numblock`/`itblock`, which always has one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Block,
    Numbered,
}

/// What a Parser block's descendants are reached through besides its
/// parameters and body.
enum Head<'a, 'pr> {
    Call(&'a CallNode<'pr>),
    Super(&'a ruby_prism::SuperNode<'pr>),
    None,
}

/// One Parser block.
struct Blk<'a, 'pr> {
    /// Start of the block's expression (its `send`'s).
    start: usize,
    /// `loc.begin`: `{` or `do`.
    open: usize,
    /// `loc.end`: `}` or `end`.
    close: (usize, usize),
    params: Option<Node<'pr>>,
    body: Option<Node<'pr>>,
    kind: Kind,
    head: Head<'a, 'pr>,
}

fn kind_of(params: &Option<Node<'_>>) -> Kind {
    match params {
        Some(p) if p.as_numbered_parameters_node().is_some() => Kind::Numbered,
        Some(p) if p.as_it_parameters_node().is_some() => Kind::Numbered,
        _ => Kind::Block,
    }
}

fn span(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// Calls `f` with the Parser block a node is (if any).
fn with_block<'pr, R>(node: &Node<'pr>, f: impl FnOnce(&Blk<'_, 'pr>) -> R) -> Option<R> {
    if let Some(call) = node.as_call_node() {
        let b = call.block()?.as_block_node()?;
        let params = b.parameters();
        let blk = Blk {
            start: call.location().start() as usize,
            open: b.opening_loc().start() as usize,
            close: span(&b.closing_loc()),
            kind: kind_of(&params),
            params,
            body: b.body(),
            head: Head::Call(&call),
        };
        return Some(f(&blk));
    }
    if let Some(sup) = node.as_super_node() {
        let b = sup.block()?.as_block_node()?;
        let params = b.parameters();
        let blk = Blk {
            start: sup.location().start() as usize,
            open: b.opening_loc().start() as usize,
            close: span(&b.closing_loc()),
            kind: kind_of(&params),
            params,
            body: b.body(),
            head: Head::Super(&sup),
        };
        return Some(f(&blk));
    }
    if let Some(sup) = node.as_forwarding_super_node() {
        let b = sup.block()?;
        let params = b.parameters();
        let blk = Blk {
            start: sup.location().start() as usize,
            open: b.opening_loc().start() as usize,
            close: span(&b.closing_loc()),
            kind: kind_of(&params),
            params,
            body: b.body(),
            head: Head::None,
        };
        return Some(f(&blk));
    }
    if let Some(l) = node.as_lambda_node() {
        let params = l.parameters();
        let blk = Blk {
            start: l.location().start() as usize,
            open: l.opening_loc().start() as usize,
            close: span(&l.closing_loc()),
            kind: kind_of(&params),
            params,
            body: l.body(),
            head: Head::None,
        };
        return Some(f(&blk));
    }
    None
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    prism: bool,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn src(&self) -> &[u8] {
        &self.file.source.raw
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    fn on_block(&mut self, blk: &Blk<'_, '_>) {
        if self.line(blk.open) == self.line(blk.close.0) {
            return;
        }
        if begins_its_line(self.file.source, blk.close.0) {
            return;
        }
        let Some(from) = self.last_child_end(blk) else {
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(self.line(blk.start) as u64 + 1),
                column: Some(column(self.file.source, blk.start) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `end' for nil".into(),
            });
            return;
        };
        let text = lstrip(&self.src()[from..blk.close.1]);
        if text.starts_with(b";") {
            return;
        }
        let message = format!(
            "Expression at {}, {} should be on its own line.",
            self.line(blk.close.0) + 1,
            column(self.file.source, blk.close.0) + 1
        );
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            blk.close.0,
            blk.close.1,
            None,
        );
        if !self.overlaps_inner_heredoc_correction(blk) {
            o.correctable = true;
            if let Some(heredoc_end) = self.heredoc_argument_after_block_end(blk) {
                let code_end = self.code_end_pos(from, blk.close.1);
                let raw = &self.src()[from..code_end];
                let begin = from + (raw.len() - lstrip(raw).len());
                let end = begin + strip(raw).len();
                let mut c = crate::corrector::Corrector::new(self.src().len());
                let mut insert = b"\n".to_vec();
                self.file.source.buffer_bytes(begin, end, &mut insert);
                let ok = c.remove(from, code_end).is_ok()
                    && c.insert_after(heredoc_end, heredoc_end, insert).is_ok();
                if ok {
                    o.corrector = Some(c);
                } else {
                    o.correctable = false;
                }
            } else {
                let mut rep = b"\n".to_vec();
                self.file
                    .source
                    .buffer_bytes(blk.close.1 - text.len(), blk.close.1, &mut rep);
                o.edits = vec![Edit {
                    begin: from,
                    end: blk.close.1,
                    replacement: rep,
                    replacement_json: None,
                }];
            }
        }
        self.offenses.push(o);
    }

    /// End of `node.children.compact.last`'s expression; `None` for an
    /// `args` without one.
    fn last_child_end(&self, blk: &Blk<'_, '_>) -> Option<usize> {
        if let Some(body) = &blk.body {
            return Some(self.body_end(body));
        }
        if blk.kind == Kind::Numbered {
            // Unreachable: a numbered/`it` block has a body.
            return None;
        }
        blk.params.as_ref().map(|p| p.location().end() as usize)
    }

    /// End of a block body's Parser expression.
    fn body_end(&self, body: &Node<'_>) -> usize {
        let Some(b) = body
            .as_begin_node()
            .filter(|b| b.begin_keyword_loc().is_none())
        else {
            return body.location().end() as usize;
        };
        if let Some(e) = b.ensure_clause() {
            return match e.statements() {
                Some(s) => s.location().end() as usize,
                None => e.ensure_keyword_loc().end() as usize,
            };
        }
        if let Some(e) = b.else_clause() {
            return match e.statements() {
                Some(s) => s.location().end() as usize,
                None => e.else_keyword_loc().end() as usize,
            };
        }
        if let Some(mut r) = b.rescue_clause() {
            while let Some(n) = r.subsequent() {
                r = n;
            }
            return self.resbody_end(&r, &b);
        }
        body.location().end() as usize
    }

    /// `rescue_body_map`'s end for the last `resbody`.
    fn resbody_end(&self, r: &ruby_prism::RescueNode<'_>, b: &ruby_prism::BeginNode<'_>) -> usize {
        if let Some(s) = r.statements() {
            return s.location().end() as usize;
        }
        let header = match (r.reference(), r.exceptions().iter().last()) {
            (Some(v), _) => v.location().end() as usize,
            (None, Some(e)) => e.location().end() as usize,
            (None, None) => r.keyword_loc().end() as usize,
        };
        let src = self.src();
        if self.prism {
            // `srange_semicolon(find_start_offset, find_end_offset)`.
            let find_end = b
                .else_clause()
                .map(|e| e.location().start() as usize)
                .or_else(|| b.ensure_clause().map(|e| e.location().start() as usize))
                .or_else(|| b.end_keyword_loc().map(|l| l.start() as usize))
                .unwrap_or(header + 1)
                .min(src.len());
            let mut i = header;
            while i < find_end && is_space(src[i]) {
                i += 1;
            }
            if i < find_end && src[i] == b';' {
                return i + 1;
            }
            header
        } else {
            // The `then` rule's token: `kTHEN`, or a `;` term.
            if let Some(t) = r.then_keyword_loc()
                && t.as_slice() == b"then"
            {
                return t.end() as usize;
            }
            // The lexer skips blanks and escaped line breaks (`\` before
            // `\n` or `\r\n`).
            let mut i = header;
            while i < src.len() {
                match src[i] {
                    b' ' | b'\t' | 0x0b | 0x0c | b'\r' => i += 1,
                    b'\\' if src.get(i + 1) == Some(&b'\n') => i += 2,
                    b'\\' if src[i + 1..].starts_with(b"\r\n") => i += 3,
                    _ => break,
                }
            }
            if i < src.len() && src[i] == b';' {
                return i + 1;
            }
            header
        }
    }

    /// `overlaps_inner_heredoc_correction?`.
    fn overlaps_inner_heredoc_correction(&self, blk: &Blk<'_, '_>) -> bool {
        let mut f = Finder {
            w: self,
            close_line: self.line(blk.close.0),
            found: false,
        };
        match &blk.head {
            Head::Call(c) => {
                if let Some(r) = c.receiver() {
                    f.visit(&r);
                }
                if let Some(a) = c.arguments() {
                    f.visit(&a.as_node());
                }
            }
            Head::Super(s) => {
                if let Some(a) = s.arguments() {
                    f.visit(&a.as_node());
                }
            }
            Head::None => {}
        }
        if let Some(p) = &blk.params {
            f.visit(p);
        }
        if let Some(b) = &blk.body {
            f.visit(b);
        }
        f.found
    }

    /// `heredoc_correction?`.
    fn heredoc_correction(&self, blk: &Blk<'_, '_>) -> bool {
        if self.line(blk.open) == self.line(blk.close.0) {
            return false;
        }
        if begins_its_line(self.file.source, blk.close.0) {
            return false;
        }
        self.heredoc_argument_after_block_end(blk).is_some()
    }

    /// `heredoc_argument_after_block_end`: the end of the heredoc's
    /// `heredoc_end` (the insertion point), when it starts after the
    /// block's closing.
    fn heredoc_argument_after_block_end(&self, blk: &Blk<'_, '_>) -> Option<usize> {
        let body = blk.body.as_ref()?;
        // A Parser `begin` (several statements) or `rescue`/`ensure` is no
        // call.
        let stmts = body.as_statements_node()?;
        let list = stmts.body();
        if list.len() != 1 {
            return None;
        }
        let node = list.iter().next()?;
        let (begin, end) = self.last_heredoc_argument(&node)?;
        (begin > blk.close.0).then_some(end)
    }

    /// `last_heredoc_argument`: the `heredoc_end` of the last Parser `str`
    /// heredoc among a `send`'s arguments, else its receiver's.
    fn last_heredoc_argument(&self, node: &Node<'_>) -> Option<(usize, usize)> {
        let call = node.as_call_node()?;
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return None;
        }
        if let Some(args) = call.arguments() {
            let args: Vec<Node<'_>> = args.arguments().iter().collect();
            for a in args.iter().rev() {
                if let Some(r) = self.str_heredoc_end(a) {
                    return Some(r);
                }
            }
        }
        self.last_heredoc_argument(&call.receiver()?)
    }

    /// The `heredoc_end` range of a heredoc that Parser makes a `str`.
    fn str_heredoc_end(&self, node: &Node<'_>) -> Option<(usize, usize)> {
        let (opening, closing, content) = if let Some(s) = node.as_string_node() {
            let o = s.opening_loc()?;
            (o, s.closing_loc()?, span(&s.content_loc()))
        } else {
            let s = node.as_interpolated_string_node()?;
            let o = s.opening_loc()?;
            let c = s.closing_loc()?;
            let mut first = None;
            for p in &s.parts() {
                // Prism splits a `<<~` heredoc at line continuations; any
                // other part is interpolation.
                let st = p.as_string_node()?;
                first.get_or_insert(st.location().start() as usize);
            }
            let cs = c.start() as usize;
            (o, c, (first?, cs))
        };
        let op = opening.as_slice();
        if !op.starts_with(b"<<") {
            return None;
        }
        let plain = op.contains(&b'\'');
        let body = &self.src()[content.0..content.1];
        let mut lines = 0;
        let mut backslashes = 0;
        for (i, &b) in body.iter().enumerate() {
            if b == b'\n' {
                let bs = if i > 0 && body[i - 1] == b'\r' {
                    // `\` before `\r\n`.
                    body[..i - 1]
                        .iter()
                        .rev()
                        .take_while(|&&c| c == b'\\')
                        .count()
                } else {
                    backslashes
                };
                if plain || bs % 2 == 0 {
                    lines += 1;
                }
            }
            backslashes = if b == b'\\' { backslashes + 1 } else { 0 };
        }
        if !body.is_empty() && body.last() != Some(&b'\n') {
            lines += 1;
        }
        if lines != 1 {
            return None;
        }
        let (b, mut e) = span(&closing);
        let src = self.src();
        if e > b && src[e - 1] == b'\n' {
            e -= 1;
            if e > b && src[e - 1] == b'\r' {
                e -= 1;
            }
        }
        Some((b, e))
    }

    /// `code_end_pos`: the end of the code on the line of `end`.
    fn code_end_pos(&self, begin: usize, end: usize) -> usize {
        let line = self.line(end);
        let comment = self
            .file
            .parse
            .comments()
            .map(|c| c.location().start() as usize)
            .filter(|&s| self.line(s) == line)
            .last();
        match comment {
            None => line_end_of(self.src(), end),
            Some(c) => begin + rstrip(&self.src()[begin..c]).len(),
        }
    }
}

/// Visits a block's descendants for `overlaps_inner_heredoc_correction?`.
struct Finder<'w, 'f, 'a> {
    w: &'w Walker<'f, 'a>,
    close_line: usize,
    found: bool,
}

impl<'pr> Visit<'pr> for Finder<'_, '_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.found {
            return;
        }
        let hit = with_block(&node, |blk| {
            self.w.line(blk.close.0) == self.close_line && self.w.heredoc_correction(blk)
        });
        if hit == Some(true) {
            self.found = true;
        }
    }
}

/// Ruby's `String#lstrip` (whitespace and NUL).
fn lstrip(s: &[u8]) -> &[u8] {
    let n = s.iter().take_while(|&&b| b == 0 || is_space(b)).count();
    &s[n..]
}

/// Ruby's `String#rstrip` (whitespace and NUL).
fn rstrip(s: &[u8]) -> &[u8] {
    let n = s
        .iter()
        .rev()
        .take_while(|&&b| b == 0 || is_space(b))
        .count();
    &s[..s.len() - n]
}

fn strip(s: &[u8]) -> &[u8] {
    rstrip(lstrip(s))
}
