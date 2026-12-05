//! `ReparsedEquivalence`: verifies that corrections (here: removals) leave
//! the AST unchanged, by reparsing. Only `verified_by_reparse` with the
//! default hooks (no `normalize_reparsed_ast`/`preprocess_reparsed_source`)
//! and removal corrections is ported so far, with `oversized: :report`
//! ([`verified_by_reparse`]) or `:verify` ([`Options::oversized_verify`]).
//! Used by `Style/MethodCallWithoutArgsParentheses` (removing `()`) and
//! `Style/RedundantLineContinuation` (removing a `\`, with
//! [`Options::ignore_layout`]).
//!
//! Upstream compares Parser ASTs (`==`: types and children, no locations).
//! This port reparses with Prism (with the target Ruby's syntax version, so
//! that `it` resolves as upstream's parser would) and compares the trees
//! node by node: kind, shape, and each node's own source text (what its
//! children and comments do not cover: names, operators, keywords, literal
//! text), with a call's parentheses left out (Parser does not record them)
//! and `__LINE__` standing for its line number (Parser's `int`). The
//! removed `()` only ever belong to the call's own text, so identical trees
//! compare equal, and a reparse that Parser would see differently (a call
//! becoming a local variable, a following operator becoming an argument)
//! does not.
//!
//! Everything is compared on the source as Parser's buffer holds it
//! (UTF-8, LF line endings). Upstream quirks reproduced:
//!
//! * The corrected scope fragment is cut from the corrected source with a
//!   length delta against `raw_source`, which still has its CRLFs, so in a
//!   CRLF file every fragment loses that many trailing characters (and
//!   fails to verify).
//! * The whole corrected file is the buffer's UTF-8 text, still carrying
//!   the file's encoding magic comment, so Parser decodes it a second time:
//!   non-ASCII text in a non-UTF-8 file no longer compares equal.
//! * With `parser_whitequark`, an identifier starting with a non-ASCII
//!   capital is a method name (Prism: a constant), so a `ConstantReadNode`
//!   so named compares as a call.

use crate::source::SourceFile;
use ruby_prism::{Node, Visit};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};

/// `MAX_VERIFICATION_FRAGMENT_SIZE`.
pub const MAX_VERIFICATION_FRAGMENT_SIZE: usize = 64 * 1024;

/// A correction to verify: removing the raw byte range `begin..end`,
/// inside `scope` (the raw byte range of its `reparse_scope` node; `None`
/// for the whole file).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Item {
    pub begin: usize,
    pub end: usize,
    pub scope: Option<(usize, usize)>,
}

/// How upstream parses: the syntax version and engine.
#[derive(Debug, Clone, Copy)]
pub struct Parser {
    pub version: ruby_prism::Version,
    pub whitequark: bool,
}

impl Parser {
    /// For a configuration (`Config#target_ruby_version`,
    /// `Config#parser_engine`).
    pub fn for_config(config: &crate::config::Config) -> Parser {
        let target = config.target_ruby_version();
        let version = if target < 3.4 {
            ruby_prism::Version::CRuby3_3
        } else if target < 3.5 {
            ruby_prism::Version::CRuby3_4
        } else if target < 4.1 {
            ruby_prism::Version::CRuby4_0
        } else {
            ruby_prism::Version::CRuby4_1
        };
        Parser {
            version,
            whitequark: config.parser_engine() == "parser_whitequark",
        }
    }
}

/// How a cop calls `verified_by_reparse`, and how its trees compare.
#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    /// `oversized: :verify`: reparse scopes above
    /// [`MAX_VERIFICATION_FRAGMENT_SIZE`] too (`:report`, the default,
    /// accepts their items unverified).
    pub oversized_verify: bool,
    /// Leave whitespace and line continuations (`\` + newline) out of the
    /// own text of every node but a literal's (string, symbol, regexp,
    /// xstring, whose content is compared exactly, heredoc bodies
    /// included). For corrections that only change layout (removing a line
    /// continuation), where the Parser AST does not record whitespace.
    pub ignore_layout: bool,
}

/// `verified_by_reparse(items)` (`oversized: :report`), for removals.
pub fn verified_by_reparse(source: &SourceFile, parser: Parser, items: &[Item]) -> Vec<Item> {
    verified_by_reparse_with(source, parser, items, Options::default())
}

/// `verified_by_reparse(items, oversized:)`, for removals, with [`Options`].
/// An item's range may lie outside its scope (upstream's
/// `corrected_scope_fragment` then cuts the fragment off by the edits'
/// length delta all the same).
pub fn verified_by_reparse_with(
    source: &SourceFile,
    parser: Parser,
    items: &[Item],
    opts: Options,
) -> Vec<Item> {
    let mut v = Verifier::new(source, parser, opts);
    v.precompute(items);
    // scope_groups, in first-seen order.
    let mut order: Vec<Option<(usize, usize)>> = vec![];
    let mut groups: HashMap<Option<(usize, usize)>, Vec<Item>> = HashMap::new();
    for it in items {
        groups
            .entry(it.scope)
            .or_insert_with(|| {
                order.push(it.scope);
                vec![]
            })
            .push(*it);
    }
    let mut out = vec![];
    for scope in order {
        let group = &groups[&scope];
        if !opts.oversized_verify && v.too_large(scope) {
            out.extend_from_slice(group);
        } else {
            out.extend(v.verified_subset(scope, group));
        }
    }
    out
}

struct Verifier<'a> {
    source: &'a SourceFile,
    parser: Parser,
    opts: Options,
    /// `Buffer#source` (UTF-8, LF) and the raw offset of each byte.
    buffer: Vec<u8>,
    map: Option<Vec<u32>>,
    /// CRLFs in the raw source (`raw_source.length - buffer.length`).
    crlf: usize,
    originals: HashMap<Option<(usize, usize)>, Option<Vec<u64>>>,
}

impl<'a> Verifier<'a> {
    fn new(source: &'a SourceFile, parser: Parser, opts: Options) -> Verifier<'a> {
        let (buffer, map) = match source.buffer_source() {
            Some((b, m)) => (b, Some(m)),
            None => (source.raw.clone(), None),
        };
        let crlf = source.raw.windows(2).filter(|w| w == b"\r\n").count();
        Verifier {
            source,
            parser,
            opts,
            buffer,
            map,
            crlf,
            originals: HashMap::new(),
        }
    }

    /// The in-context trees of the scopes that need them, from one parse.
    fn precompute(&mut self, items: &[Item]) {
        let mut wanted = HashMap::new();
        for it in items {
            if let Some((b, e)) = it.scope {
                let (bb, be) = (self.pos(b), self.pos(e));
                if !self.buffer[bb..be].windows(8).any(|w| w == b"__LINE__") {
                    wanted.insert((bb, be), (b, e));
                }
            }
        }
        if wanted.is_empty() {
            return;
        }
        let opts = options(self.parser, self.binary());
        let parse = ruby_prism::parse_with_options(&self.buffer, &opts);
        let mut finder = ScopeFinder {
            buffer: &self.buffer,
            comments: comment_ranges(&parse),
            whitequark: self.parser.whitequark,
            ignore_layout: self.opts.ignore_layout,
            wanted: &wanted,
            found: HashMap::new(),
        };
        finder.visit(&parse.node());
        let found = finder.found;
        for (bufr, rawr) in &wanted {
            self.originals.insert(Some(*rawr), found.get(bufr).cloned());
        }
    }

    fn binary(&self) -> bool {
        self.source.encoding().is_binary()
    }

    /// The buffer offset of a raw offset.
    fn pos(&self, raw: usize) -> usize {
        match &self.map {
            None => raw,
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
        }
    }

    fn too_large(&self, scope: Option<(usize, usize)>) -> bool {
        let idx = self.source.line_index();
        let size = match scope {
            Some((b, e)) => idx.char_len(b, e),
            None => idx.char_len(0, self.source.raw.len()) + self.crlf,
        };
        size > MAX_VERIFICATION_FRAGMENT_SIZE
    }

    fn verified_subset(&mut self, scope: Option<(usize, usize)>, group: &[Item]) -> Vec<Item> {
        if self.corrections_verify(scope, group) {
            return group.to_vec();
        }
        if group.len() == 1 {
            return vec![];
        }
        let half = group.len() / 2;
        let mut out = self.verified_subset(scope, &group[..half]);
        out.extend(self.verified_subset(scope, &group[half..]));
        out
    }

    fn corrections_verify(&mut self, scope: Option<(usize, usize)>, items: &[Item]) -> bool {
        let mut ranges: Vec<(usize, usize)> = items
            .iter()
            .map(|i| (self.pos(i.begin), self.pos(i.end)))
            .collect();
        ranges.sort_unstable();
        if ranges.windows(2).any(|w| w[1].0 < w[0].1) {
            return false; // Parser::ClobberingError
        }
        let mut corrected = Vec::with_capacity(self.buffer.len());
        let mut cursor = 0;
        for &(b, e) in &ranges {
            corrected.extend_from_slice(&self.buffer[cursor..b]);
            cursor = e;
        }
        corrected.extend_from_slice(&self.buffer[cursor..]);
        if let Some((b, e)) = scope {
            // corrected_scope_fragment: `corrected[scope.begin_pos...
            // (scope.end_pos + delta)]` in characters, where the delta is
            // against `raw_source`, so it also counts the raw source's CRs.
            let binary = self.binary();
            let chars = |t: &[u8]| -> usize {
                if binary {
                    t.len()
                } else {
                    t.iter().filter(|&&c| (c & 0xC0) != 0x80).count()
                }
            };
            let (bb, be) = (self.pos(b), self.pos(e));
            let begin = chars(&self.buffer[..bb]);
            let end = chars(&self.buffer[..be]) as isize + chars(&corrected) as isize
                - chars(&self.buffer) as isize
                - self.crlf as isize;
            let at = |n: usize| -> usize {
                if binary {
                    return n.min(corrected.len());
                }
                let mut seen = 0;
                for (i, &c) in corrected.iter().enumerate() {
                    if (c & 0xC0) != 0x80 {
                        if seen == n {
                            return i;
                        }
                        seen += 1;
                    }
                }
                corrected.len()
            };
            let from = at(begin);
            let to = if end <= begin as isize {
                from
            } else {
                at(end as usize)
            };
            corrected = corrected[from..to].to_vec();
        } else if self.source.encoding() != crate::source::encodings::Encoding::UTF_8 {
            // The magic comment makes Parser decode the UTF-8 text again.
            let again = SourceFile::from_bytes(self.source.path.clone(), corrected);
            if again.encoding_error().is_some() {
                return false;
            }
            corrected = match again.buffer_source() {
                Some((b, _)) => b,
                None => again.raw,
            };
        }
        let Some(original) = self.original(scope) else {
            return false;
        };
        let magic = scope.is_none() && self.binary();
        signature_with(
            &corrected,
            self.parser,
            scope.is_some(),
            magic,
            self.opts.ignore_layout,
        )
        .is_some_and(|sig| sig == original)
    }

    /// `normalized_original`: the original side's tree, cached.
    fn original(&mut self, scope: Option<(usize, usize)>) -> Option<Vec<u64>> {
        if let Some(o) = self.originals.get(&scope) {
            return o.clone();
        }
        let sig = match scope {
            None => signature_with(
                &self.buffer,
                self.parser,
                false,
                self.binary(),
                self.opts.ignore_layout,
            ),
            Some((b, e)) => {
                let (bb, be) = (self.pos(b), self.pos(e));
                // Only reached with `__LINE__` (see `precompute`): reparsed
                // standalone, so fragment lines cancel out.
                signature_with(
                    &self.buffer[bb..be],
                    self.parser,
                    true,
                    false,
                    self.opts.ignore_layout,
                )
            }
        };
        self.originals.insert(scope, sig.clone());
        sig
    }
}

/// Parses as UTF-8 (the buffer's text, a fragment without the magic
/// comment), or with `magic` as the encoding magic comment says (a binary
/// file's buffer holds its raw bytes).
fn options(parser: Parser, magic: bool) -> ruby_prism::ParseOptions {
    let opts = ruby_prism::Options::default().version(parser.version);
    if magic {
        opts.build()
    } else {
        opts.encoding("UTF-8").encoding_locked(true).build()
    }
}

fn comment_ranges(parse: &ruby_prism::ParseResult<'_>) -> Vec<(usize, usize)> {
    let mut v: Vec<(usize, usize)> = parse
        .comments()
        .map(|c| {
            let l = c.location();
            (l.start() as usize, l.end() as usize)
        })
        .collect();
    v.sort_unstable();
    v
}

/// The tree of `text` (`None` unless it parses without errors): the
/// whole program, or with `single` its only top-level node (Parser's
/// root; several statements make a `begin`, which never equals a scope
/// node).
#[allow(dead_code)] // used by tests
pub fn signature(text: &[u8], parser: Parser, single: bool, magic: bool) -> Option<Vec<u64>> {
    signature_with(text, parser, single, magic, false)
}

/// [`signature`], with [`Options::ignore_layout`].
pub fn signature_with(
    text: &[u8],
    parser: Parser,
    single: bool,
    magic: bool,
    ignore_layout: bool,
) -> Option<Vec<u64>> {
    let opts = options(parser, magic);
    let parse = ruby_prism::parse_with_options(text, &opts);
    if parse.errors().next().is_some() {
        return None;
    }
    let root = parse.node();
    let mut sig = Sig::new(text, comment_ranges(&parse), parser.whitequark);
    sig.ignore_layout = ignore_layout;
    if single {
        let program = root.as_program_node()?;
        let body: Vec<Node<'_>> = program.statements().body().iter().collect();
        if body.len() != 1 {
            return None;
        }
        sig.visit(&body[0]);
    } else {
        sig.visit(&root);
    }
    Some(sig.out)
}

/// Collects the trees of the scope nodes at the wanted buffer ranges
/// inside the whole buffer's parse (upstream's already parsed nodes).
struct ScopeFinder<'a> {
    buffer: &'a [u8],
    comments: Vec<(usize, usize)>,
    whitequark: bool,
    ignore_layout: bool,
    wanted: &'a HashMap<(usize, usize), (usize, usize)>,
    found: HashMap<(usize, usize), Vec<u64>>,
}

impl<'pr> Visit<'pr> for ScopeFinder<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let l = node.location();
        let r = (l.start() as usize, l.end() as usize);
        if self.wanted.contains_key(&r)
            && !self.found.contains_key(&r)
            && (node.as_def_node().is_some()
                || node.as_class_node().is_some()
                || node.as_module_node().is_some()
                || node.as_singleton_class_node().is_some())
        {
            let mut sig = Sig::new(self.buffer, self.comments.clone(), self.whitequark);
            sig.ignore_layout = self.ignore_layout;
            sig.visit(&node);
            self.found.insert(r, sig.out);
        }
    }
}

struct Frame {
    start: usize,
    end: usize,
    idx: usize,
    kind: u64,
    line: Option<i32>,
    covered: Vec<(usize, usize)>,
    /// A literal, whose own text is compared exactly under `ignore_layout`.
    literal: bool,
    /// A heredoc's body (outside the node's location), compared as well.
    body: Option<(usize, usize)>,
}

/// Pre-order node hashes: depth, kind, own text.
struct Sig<'a> {
    src: &'a [u8],
    /// Sorted comment ranges, left out of every node's own text.
    comments: Vec<(usize, usize)>,
    whitequark: bool,
    /// [`Options::ignore_layout`].
    ignore_layout: bool,
    frames: Vec<Frame>,
    out: Vec<u64>,
}

/// The kind of a `send` (Prism `CallNode`).
const CALL_KIND: u64 = 1;

impl<'a> Sig<'a> {
    fn new(src: &'a [u8], comments: Vec<(usize, usize)>, whitequark: bool) -> Sig<'a> {
        Sig {
            src,
            comments,
            whitequark,
            ignore_layout: false,
            frames: vec![],
            out: vec![],
        }
    }

    fn enter(&mut self, node: Node<'_>) {
        let loc = node.location();
        let mut covered = vec![];
        let kind = if let Some(c) = node.as_call_node() {
            if let (Some(o), Some(cl)) = (c.opening_loc(), c.closing_loc())
                && o.as_slice() == b"("
            {
                covered.push((o.start() as usize, cl.end() as usize));
            }
            CALL_KIND
        } else if self.whitequark
            && node
                .as_constant_read_node()
                .is_some_and(|c| c.name().as_slice().first().is_some_and(|&b| b >= 0x80))
        {
            CALL_KIND
        } else {
            let mut h = DefaultHasher::new();
            std::mem::discriminant(&node).hash(&mut h);
            h.finish() | 2
        };
        let line = node.as_source_line_node().map(|_| loc.start_line());
        let (literal, body) = if self.ignore_layout {
            literal_text(&node)
        } else {
            (false, None)
        };
        self.frames.push(Frame {
            start: loc.start() as usize,
            end: loc.end() as usize,
            idx: self.out.len(),
            kind,
            line,
            covered,
            literal,
            body,
        });
        self.out.push(0);
    }

    /// Hashes `src[a..b]` without the comments in it (and, with `layout`
    /// false, without whitespace and line continuations).
    fn hash_text(&self, h: &mut DefaultHasher, a: usize, b: usize, layout: bool) {
        let mut cursor = a;
        let mut i = self.comments.partition_point(|c| c.1 <= a);
        while i < self.comments.len() && self.comments[i].0 < b {
            let (cs, ce) = self.comments[i];
            if cs > cursor {
                self.hash_segment(h, cursor, cs, layout);
            }
            cursor = cursor.max(ce.min(b));
            i += 1;
        }
        if cursor < b {
            self.hash_segment(h, cursor, b, layout);
        }
    }

    fn hash_segment(&self, h: &mut DefaultHasher, a: usize, b: usize, layout: bool) {
        if layout {
            h.write(&self.src[a..b]);
            return;
        }
        let mut run = a;
        for i in a..b {
            let c = self.src[i];
            let skip = matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
                || (c == b'\\' && self.src.get(i + 1) == Some(&b'\n'));
            if skip {
                if run < i {
                    h.write(&self.src[run..i]);
                }
                run = i + 1;
            }
        }
        if run < b {
            h.write(&self.src[run..b]);
        }
    }

    fn leave(&mut self) {
        let Some(mut f) = self.frames.pop() else {
            return;
        };
        let mut h = DefaultHasher::new();
        (self.frames.len(), f.kind, f.line).hash(&mut h);
        let layout = !self.ignore_layout || f.literal;
        f.covered.sort_unstable();
        let mut cursor = f.start;
        for &(s, e) in &f.covered {
            let s = s.clamp(f.start, f.end);
            let e = e.clamp(f.start, f.end);
            if s > cursor {
                self.hash_text(&mut h, cursor, s, layout);
            }
            cursor = cursor.max(e);
        }
        if cursor < f.end {
            self.hash_text(&mut h, cursor, f.end, layout);
        }
        if let Some((s, e)) = f.body {
            h.write_u8(0);
            self.hash_text(&mut h, s, e, true);
        }
        self.out[f.idx] = h.finish();
        if let Some(parent) = self.frames.last_mut() {
            parent.covered.push((f.start, f.end));
            parent.covered.extend(
                f.covered
                    .into_iter()
                    .filter(|&(s, e)| s < f.start || e > f.end),
            );
        }
    }
}

impl<'pr> Visit<'pr> for Sig<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.leave();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.leave();
    }
}

/// Whether `node` is a literal whose own text is its content (compared
/// exactly under [`Options::ignore_layout`]), and a heredoc's body, which
/// lies outside the node's location.
fn literal_text(node: &Node<'_>) -> (bool, Option<(usize, usize)>) {
    let heredoc = |open: Option<ruby_prism::Location<'_>>,
                   content: ruby_prism::Location<'_>,
                   close: Option<ruby_prism::Location<'_>>| {
        open.filter(|o| o.as_slice().starts_with(b"<<")).map(|_| {
            let end = close.map_or(content.end(), |c| c.end());
            (content.start() as usize, end as usize)
        })
    };
    if let Some(s) = node.as_string_node() {
        return (
            true,
            heredoc(s.opening_loc(), s.content_loc(), s.closing_loc()),
        );
    }
    if let Some(x) = node.as_x_string_node() {
        return (
            true,
            heredoc(
                Some(x.opening_loc()),
                x.content_loc(),
                Some(x.closing_loc()),
            ),
        );
    }
    (
        node.as_symbol_node().is_some() || node.as_regular_expression_node().is_some(),
        None,
    )
}

#[cfg(test)]
mod tests {
    use super::{Parser, signature_with};

    const P33: Parser = Parser {
        version: ruby_prism::Version::CRuby3_3,
        whitequark: true,
    };

    fn same_layout(a: &str, b: &str) -> bool {
        let (x, y) = (
            signature_with(a.as_bytes(), P33, false, false, true),
            signature_with(b.as_bytes(), P33, false, false, true),
        );
        x.is_some() && x == y
    }

    #[test]
    fn layout_signatures() {
        assert!(same_layout("foo. \\\n  bar\n", "foo. \n  bar\n"));
        assert!(same_layout("[a, \\\n b]\n", "[a, \n b]\n"));
        assert!(!same_layout("super \\\n  \"s\"\n", "super \n  \"s\"\n"));
        assert!(!same_layout("foo \\\n  (a)\n", "foo \n  (a)\n"));
        assert!(!same_layout("x = <<~A\n  a\nA\n", "x = <<~A\n  b\nA\n"));
    }
}
