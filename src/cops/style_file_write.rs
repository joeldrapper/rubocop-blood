//! `Style/FileWrite` (RuboCop 1.92.3), native on Prism's AST.
//!
//! Favors `File.write`/`File.binwrite` over `File.open(name, 'w')` followed
//! by a single `write`.
//!
//! # Parser shapes on Prism
//!
//! Upstream's `on_send` takes a `File.open` send `node` matching
//! `(send (const {nil? cbase} :File) :open $_ (str $MODE) (block-pass (sym
//! :write))?)` and looks at `node.parent`:
//!
//! * `(send _ :write $_)`: a `write` send (not `&.`) with exactly one
//!   Parser argument, of which `node` is a direct child. That is `node` as
//!   the receiver (`File.open(f, 'w').write(c)`), but also `node` as the
//!   argument (`x.write(File.open(f, 'w'))`, `write(File.open(f, 'w'))`):
//!   the content is then `node` itself. Upstream reports and corrects that
//!   shape too (the correction keeps the text before `open`, so it yields
//!   `x.write(File.write(f, File.open(f, 'w'))`); reproduced as an upstream
//!   quirk. In Prism the `write` call is the parent `CallNode`; its Parser
//!   arguments are Prism's `arguments` plus a `&blk` block argument, and a
//!   literal block on it is not part of the Parser `send`
//!   ([`send_range`]). The `open` call is a Parser `send` only when it has
//!   no literal block (otherwise its parent is the `block` node).
//! * `(block _ (args (arg $_)) (send (lvar $_) :write $_))`: `node` with a
//!   literal block (a Prism `BlockNode` on the `open` call) taking exactly
//!   one plain parameter (`|f|`, and `|f,|`, which Parser also gives as
//!   `(args (arg :f))`: Prism's `ImplicitRestNode`; no shadow locals), whose
//!   body is the single statement `f.write(content)` (a `write` call, not
//!   `&.`, on a local variable named as the parameter, with one Parser
//!   argument and no literal block). Numbered-parameter and `it` blocks are
//!   `numblock`/`itblock` (or have no `args` below Ruby 2.7/3.4), so they
//!   never match.
//!
//! The content must not be a `splat` (a `&blk`, `**h` or `...` argument is
//! accepted and copied, as upstream does). An anonymous `*` (Ruby 3.2+) is
//! Parser's `forwarded_restarg`, not a `splat`, so upstream accepts it too
//! (a Prism `SplatNode` without an expression).
//!
//! The offense is on the `write` send, or on the whole `block` node (the
//! Prism call with its block). The correction replaces from the `open`
//! selector to the offense's end with `write(<filename>, <content>)`
//! (`binwrite` for modes ending in `b`), followed by every heredoc (a
//! Prism `String`/`InterpolatedString`/`XString`/`InterpolatedXString` node
//! opened with `<<`) in the filename and content subtrees whose terminator
//! ends inside the replaced range, each as `heredoc_body.begin` ..
//! `heredoc_end.end` joined with newlines. Parser's `heredoc_body` begins
//! at the start of the body's first line (Prism's `content_loc` start for a
//! plain heredoc; the line start of the first part for an interpolated one,
//! whose first part may begin after the indentation); `heredoc_end` is the
//! terminator line without its line break (Prism's `closing_loc` minus the
//! trailing LF/CRLF). As upstream's `flat_map`, a heredoc in both the
//! filename and the content (the content is the `open` call itself, above)
//! is restored twice. Source slices go through
//! [`SourceFile::buffer_bytes`] (UTF-8, LF), as Parser's `Range#source`.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    CallNode, InterpolatedStringNode, InterpolatedXStringNode, Node, StringNode, Visit, XStringNode,
};
use std::collections::HashSet;

use super::util::{is_global_const, line_start_of, literal_block, offense, send_range};

pub const COP_NAME: &str = "Style/FileWrite";

const TRUNCATING_WRITE_MODES: &[&[u8]] = &[b"w", b"wt", b"wb", b"w+", b"w+t", b"w+b"];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FileWrite),
    notes: "zero diffs: spec corpus (48), 5 repos default + src (68), adversarial set at Ruby 2.7/3.3/3.4 \
            (block params, splats, anonymous `*`, heredoc restoration), ISO-8859-1/Shift_JIS LF/CRLF; \
            -a/-A byte-identical on rails/mastodon/discourse, spec corpus and fixtures",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FileWrite;

impl super::NativeCop for FileWrite {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

/// A call's Parser arguments: Prism's arguments plus a `&blk` argument.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

/// `file_open?`: `(send (const {nil? cbase} :File) :open $_ (str
/// $%TRUNCATING_WRITE_MODES) (block-pass (sym :write))?)`, giving the
/// filename and the mode.
fn file_open<'pr>(call: &CallNode<'pr>) -> Option<(Node<'pr>, Vec<u8>)> {
    if call.is_safe_navigation() || call.name().as_slice() != b"open" {
        return None;
    }
    if !call
        .receiver()
        .is_some_and(|r| is_global_const(&r, &[b"File"]))
    {
        return None;
    }
    let mut args = parser_args(call);
    match args.len() {
        2 => {}
        3 => {
            let pass = args[2].as_block_argument_node()?;
            let sym = pass.expression()?;
            let sym = sym.as_symbol_node()?;
            if sym.unescaped() != b"write" {
                return None;
            }
        }
        _ => return None,
    }
    let mode = args[1].as_string_node()?;
    let mode = mode.unescaped();
    if !TRUNCATING_WRITE_MODES.contains(&mode) {
        return None;
    }
    let mode = mode.to_vec();
    Some((args.swap_remove(0), mode))
}

/// A `write` send (`(send _ :write $_)`) with its single Parser argument.
fn send_write<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if call.is_safe_navigation() || call.name().as_slice() != b"write" {
        return None;
    }
    let mut args = parser_args(call);
    if args.len() != 1 {
        return None;
    }
    args.pop()
}

/// The `open` call `c` as a Parser `send` (no literal block) matching
/// `file_open?`.
fn open_send<'pr>(node: &Node<'pr>) -> Option<(CallNode<'pr>, Node<'pr>, Vec<u8>)> {
    let c = node.as_call_node()?;
    if literal_block(&c).is_some() {
        return None;
    }
    let (filename, mode) = file_open(&c)?;
    Some((c, filename, mode))
}

/// `block_write?` on the `open` call's literal block, giving the content.
fn block_write<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let block = literal_block(call)?;
    let params = block.parameters()?.as_block_parameters_node()?;
    if params.locals().iter().next().is_some() {
        return None;
    }
    let p = params.parameters()?;
    if p.optionals().iter().next().is_some()
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let mut req = p.requireds().iter();
    let arg = req.next()?.as_required_parameter_node()?;
    if req.next().is_some() {
        return None;
    }
    let body = block.body()?.as_statements_node()?;
    let mut stmts = body.body().iter();
    let stmt = stmts.next()?;
    if stmts.next().is_some() {
        return None;
    }
    let send = stmt.as_call_node()?;
    if literal_block(&send).is_some() {
        return None;
    }
    let lvar = send.receiver()?.as_local_variable_read_node()?;
    let content = send_write(&send)?;
    (lvar.name().as_slice() == arg.name().as_slice()).then_some(content)
}

/// A heredoc's Parser locations: `heredoc_body.begin_pos` and
/// `heredoc_end.end_pos`.
#[derive(Clone, Copy)]
struct Heredoc {
    body_begin: usize,
    end_end: usize,
}

struct HeredocFinder<'a> {
    src: &'a SourceFile,
    found: Vec<Heredoc>,
}

impl HeredocFinder<'_> {
    fn push(
        &mut self,
        opening: Option<ruby_prism::Location<'_>>,
        body_begin: Option<usize>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        let (Some(open), Some(close)) = (opening, closing) else {
            return;
        };
        if !open.as_slice().starts_with(b"<<") {
            return;
        }
        let raw = &self.src.raw;
        let mut end = close.end() as usize;
        if end > close.start() as usize && raw[end - 1] == b'\n' {
            end -= 1;
            if end > close.start() as usize && raw[end - 1] == b'\r' {
                end -= 1;
            }
        }
        let body_begin = body_begin.unwrap_or(close.start() as usize);
        self.found.push(Heredoc {
            body_begin,
            end_end: end,
        });
    }

    fn first_part_line(&self, parts: Option<Node<'_>>) -> Option<usize> {
        parts.map(|p| line_start_of(self.src, p.location().start() as usize))
    }
}

impl<'pr> Visit<'pr> for HeredocFinder<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.push(
            node.opening_loc(),
            Some(node.content_loc().start() as usize),
            node.closing_loc(),
        );
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.push(
            Some(node.opening_loc()),
            Some(node.content_loc().start() as usize),
            Some(node.closing_loc()),
        );
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        let begin = self.first_part_line(node.parts().iter().next());
        self.push(node.opening_loc(), begin, node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        let begin = self.first_part_line(node.parts().iter().next());
        self.push(Some(node.opening_loc()), begin, Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl Checker<'_> {
    /// `on_send` for an `open` call, with the content and the Parser range
    /// of `node.parent` (the write node).
    fn add(
        &mut self,
        open: &CallNode<'_>,
        filename: &Node<'_>,
        mode: &[u8],
        content: &Node<'_>,
        write: (usize, usize),
    ) {
        // An anonymous `*` is Parser's `forwarded_restarg`, not a `splat`.
        if content
            .as_splat_node()
            .is_some_and(|s| s.expression().is_some())
        {
            return;
        }
        if !self.seen.insert(write) {
            return;
        }
        let method: &[u8] = if mode.ends_with(b"b") {
            b"binwrite"
        } else {
            b"write"
        };
        let message = format!("Use `File.{}`.", String::from_utf8_lossy(method));

        let src = self.source;
        let mut rep = method.to_vec();
        rep.push(b'(');
        let f = filename.location();
        src.buffer_bytes(f.start() as usize, f.end() as usize, &mut rep);
        rep.extend_from_slice(b", ");
        let c = content.location();
        src.buffer_bytes(c.start() as usize, c.end() as usize, &mut rep);
        rep.push(b')');

        let mut finder = HeredocFinder { src, found: vec![] };
        finder.visit(filename);
        finder.visit(content);
        let mut heredocs: Vec<Heredoc> = finder
            .found
            .into_iter()
            .filter(|h| h.end_end <= write.1)
            .collect();
        heredocs.sort_by_key(|h| h.body_begin);
        for h in heredocs {
            rep.push(b'\n');
            src.buffer_bytes(h.body_begin, h.end_end, &mut rep);
        }

        let begin = open
            .message_loc()
            .map_or(open.location().start() as usize, |m| m.start() as usize);
        let edit = Edit {
            begin,
            end: write.1,
            replacement: rep,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            write.0,
            write.1,
            Some(vec![edit]),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // `node` as the parent `write` send of an `open` send.
        if let Some(arg) = send_write(node) {
            let range = send_range(node);
            if let Some(recv) = node.receiver()
                && let Some((open, filename, mode)) = open_send(&recv)
            {
                self.add(&open, &filename, &mode, &arg, range);
            }
            if let Some((open, filename, mode)) = open_send(&arg) {
                self.add(&open, &filename, &mode, &arg, range);
            }
        }
        // `node` as an `open` send whose parent is its block.
        if literal_block(node).is_some()
            && let Some((filename, mode)) = file_open(node)
            && let Some(content) = block_write(node)
        {
            let loc = node.location();
            let range = (loc.start() as usize, loc.end() as usize);
            self.add(node, &filename, &mode, &content, range);
        }
        ruby_prism::visit_call_node(self, node);
    }
}
