//! `ReparsedEquivalence`: verifies that corrections leave the AST
//! unchanged, by reparsing. Only `verified_by_reparse` with the default
//! hooks (no `normalize_reparsed_ast`/`preprocess_reparsed_source`) is
//! ported so far, with `oversized: :report` ([`verified_by_reparse`]) or
//! `:verify` ([`Options::oversized_verify`]), for removals ([`Item`]) or
//! replacements ([`Correction`], [`verified_corrections`]).
//! Used by `Style/MethodCallWithoutArgsParentheses` (removing `()`),
//! `Style/RedundantLineContinuation` (removing a `\`, with
//! [`Options::ignore_layout`]) and `Style/MethodCallWithArgsParentheses`
//! (`foo(a)` to `foo a`, with [`Options::ignore_layout`]).
//!
//! Upstream compares Parser ASTs (`==`: types and children, no locations).
//! This port reparses with Prism (with the target Ruby's syntax version, so
//! that `it` resolves as upstream's parser would) and compares the trees
//! node by node: kind, shape, and each node's own source text (what its
//! children and comments do not cover: names, operators, keywords, literal
//! text), with the parentheses of a call or `yield` left out (Parser does
//! not record them), a heredoc's body and terminator compared with the
//! heredoc (not with the node whose range happens to hold them), a numbered
//! parameters node compared by its count (Prism locates it at the whole
//! block), and `__LINE__` standing for its line number (Parser's `int`). The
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
//! * Below Ruby 3.3 (Parser's grammar), a command's first argument in
//!   parentheses after a space (`foo (a; b)`, `foo (a;)`, `foo (a` +
//!   blank line + `)`) must hold a single statement followed by at most one
//!   newline token, or Parser fails to parse the reparse
//!   ([`ParenArgCheck`]).
//! * A scope fragment of a binary (`# encoding: binary`) file is parsed
//!   as UTF-8 (it has no magic comment): invalid UTF-8 anywhere in it
//!   raises `EncodingError`, and its non-ASCII strings and symbols are
//!   UTF-8 where the original tree's are binary, so they never compare
//!   equal (unless the original side is reparsed too, for `__LINE__`).
//! * With `parser_whitequark`, an identifier starting with a non-ASCII
//!   capital is a method name (Prism: a constant), so a `ConstantReadNode`
//!   so named compares as a call.
//! * With `parser_whitequark`, a leading-dot (`.`/`&.`) line continues the
//!   previous expression across lines holding only whitespace (and comment
//!   lines), as long as no line is empty; Prism rejects that. Such
//!   whitespace lines are reparsed as comments ([`whitequark_leading_dots`]).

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
    /// The target Ruby version (`Config#target_ruby_version`): the Parser
    /// gem's grammar below 3.3 ([`ParenArgCheck`]).
    pub target: f64,
}

impl Parser {
    /// For a configuration (`Config#target_ruby_version`,
    /// `Config#parser_engine`).
    pub fn for_config(config: &crate::config::Config) -> Parser {
        let target = config.target_ruby_version();
        // Parser's `Ruby34` grammar (parser_whitequark) has no implicit `it`
        // parameter (`Config#it_block`): `it` stays a method call, as in
        // Prism's 3.3 syntax (a 3.4 reparse rejects `{ |a| it() }` -> `it`).
        let version = if target < 3.4 || !config.it_block() {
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
            target,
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

/// A correction to verify: replacing each raw byte range `begin..end` with
/// its text (UTF-8, as upstream's corrector writes it), inside `scope` (as
/// [`Item::scope`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Correction {
    pub edits: Vec<(usize, usize, Vec<u8>)>,
    pub scope: Option<(usize, usize)>,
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
    let corrections: Vec<Correction> = items
        .iter()
        .map(|i| Correction {
            edits: vec![(i.begin, i.end, vec![])],
            scope: i.scope,
        })
        .collect();
    verified_corrections(source, parser, &corrections, opts)
        .into_iter()
        .map(|k| items[k])
        .collect()
}

/// `verified_by_reparse(items, oversized:)` for corrections made of
/// replacements: the indices of the verified ones, in upstream's order
/// (scope groups in first-seen order).
pub fn verified_corrections(
    source: &SourceFile,
    parser: Parser,
    items: &[Correction],
    opts: Options,
) -> Vec<usize> {
    let mut v = Verifier::new(source, parser, opts);
    v.precompute(items);
    // scope_groups, in first-seen order.
    let mut order: Vec<Option<(usize, usize)>> = vec![];
    let mut groups: HashMap<Option<(usize, usize)>, Vec<usize>> = HashMap::new();
    for (k, it) in items.iter().enumerate() {
        groups
            .entry(it.scope)
            .or_insert_with(|| {
                order.push(it.scope);
                vec![]
            })
            .push(k);
    }
    let mut out = vec![];
    for scope in order {
        let group = &groups[&scope];
        if !opts.oversized_verify && v.too_large(scope) {
            out.extend_from_slice(group);
        } else {
            out.extend(v.verified_subset(scope, items, group));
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
    fn precompute(&mut self, items: &[Correction]) {
        let mut wanted = HashMap::new();
        for it in items {
            if let Some((b, e)) = it.scope {
                let (bb, be) = (self.pos(b), self.pos(e));
                if !self.has_line((b, e)) {
                    wanted.insert((bb, be), (b, e));
                }
            }
        }
        if wanted.is_empty() {
            return;
        }
        let opts = options(self.parser, self.binary());
        let fixed = whitequark_leading_dots(&self.buffer, self.parser, &opts);
        let parse = ruby_prism::parse_with_options(fixed.as_deref().unwrap_or(&self.buffer), &opts);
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

    /// Whether the scope's source contains `__LINE__` (its original side
    /// is reparsed standalone).
    fn has_line(&self, (b, e): (usize, usize)) -> bool {
        let (bb, be) = (self.pos(b), self.pos(e));
        self.buffer[bb..be].windows(8).any(|w| w == b"__LINE__")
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

    fn verified_subset(
        &mut self,
        scope: Option<(usize, usize)>,
        items: &[Correction],
        group: &[usize],
    ) -> Vec<usize> {
        if self.corrections_verify(scope, items, group) {
            return group.to_vec();
        }
        if group.len() == 1 {
            return vec![];
        }
        let half = group.len() / 2;
        let mut out = self.verified_subset(scope, items, &group[..half]);
        out.extend(self.verified_subset(scope, items, &group[half..]));
        out
    }

    fn corrections_verify(
        &mut self,
        scope: Option<(usize, usize)>,
        items: &[Correction],
        group: &[usize],
    ) -> bool {
        let mut edits: Vec<(usize, usize, &[u8])> = group
            .iter()
            .flat_map(|&k| items[k].edits.iter())
            .map(|(b, e, t)| (self.pos(*b), self.pos(*e), t.as_slice()))
            .collect();
        edits.sort_unstable();
        edits.dedup();
        if edits.windows(2).any(|w| w[1].0 < w[0].1) {
            return false; // Parser::ClobberingError
        }
        let mut corrected = Vec::with_capacity(self.buffer.len());
        let mut cursor = 0;
        for &(b, e, t) in &edits {
            corrected.extend_from_slice(&self.buffer[cursor..b]);
            corrected.extend_from_slice(t);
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
            // `parse` forces the fragment (no magic comment) to UTF-8;
            // `Buffer#source=` raises `EncodingError` on invalid bytes.
            if binary && std::str::from_utf8(&corrected).is_err() {
                return false;
            }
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
        // A binary file's tree holds binary strings and symbols; the
        // fragment's are UTF-8, so non-ASCII ones never compare equal,
        // unless the original side was reparsed (`__LINE__`) as UTF-8 too.
        let utf8_values = self.binary() && scope.is_some_and(|s| !self.has_line(s));
        signature_checked(
            &corrected,
            self.parser,
            scope.is_some(),
            magic,
            self.opts.ignore_layout,
            utf8_values,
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
                let text = &self.buffer[bb..be];
                // Only reached with `__LINE__` (see `precompute`): reparsed
                // standalone, so fragment lines cancel out; as UTF-8, so a
                // binary file's invalid bytes raise `EncodingError`.
                if self.binary() && std::str::from_utf8(text).is_err() {
                    None
                } else {
                    signature_with(text, self.parser, true, false, self.opts.ignore_layout)
                }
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
    signature_checked(text, parser, single, magic, ignore_layout, false)
}

/// [`signature_with`]; with `utf8_values`, `None` too when a string or
/// symbol value is non-ASCII (see [`non_ascii_value`]).
fn signature_checked(
    text: &[u8],
    parser: Parser,
    single: bool,
    magic: bool,
    ignore_layout: bool,
    utf8_values: bool,
) -> Option<Vec<u64>> {
    let opts = options(parser, magic);
    let fixed = whitequark_leading_dots(text, parser, &opts);
    let text = fixed.as_deref().unwrap_or(text);
    let parse = ruby_prism::parse_with_options(text, &opts);
    if parse.errors().next().is_some() {
        return None;
    }
    let root = parse.node();
    if parser.whitequark && parser.target < 3.3 {
        let mut check = ParenArgCheck {
            text,
            skips_blank_lines: parser.target >= 2.7,
            rejected: false,
        };
        check.visit(&root);
        if check.rejected {
            return None;
        }
    }
    let comments = comment_ranges(&parse);
    if utf8_values && non_ascii_value(text, &comments, &root) {
        return None;
    }
    let mut sig = Sig::new(text, comments, parser.whitequark);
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

/// Syntax that Prism accepts and the Parser gem below Ruby 3.3 does not: a
/// command's first argument in parentheses after a space (`foo (a)`,
/// Parser's `tLPAREN_ARG stmt rparen`, `rparen: opt_nl ')'`) holds one
/// statement and at most one newline token after it, so `foo (a; b)`,
/// `foo (a;)`, `foo (;)`, `foo (a<newline>b)` and `foo (a<newline>
/// <newline>)` are syntax errors there. Which newlines make a token follows
/// Parser's lexer: the one ending the statement's line (after a heredoc's
/// body, when that line opens one) does, and the lexer then skips (Ruby 2.7
/// and later) the lines made of whitespace, a comment or a `\` that the
/// leading-dot lookahead matches (`(c_space* w_space_comment '\n')+`);
/// after them it is in `expr_endarg`, where whitespace, `\` + newline and
/// comments are skipped, and anything but `)` (another newline, an
/// `=begin`) is an error.
struct ParenArgCheck<'a> {
    text: &'a [u8],
    /// Target Ruby 2.7 or later (the lookahead skips whitespace lines).
    skips_blank_lines: bool,
    rejected: bool,
}

impl ParenArgCheck<'_> {
    /// `selector_end`: where the command's name ends; `first`: its first
    /// argument.
    fn check(&mut self, selector_end: usize, first: Option<Node<'_>>) {
        let Some(paren) = first.and_then(|f| f.as_parentheses_node()) else {
            return;
        };
        let open = paren.opening_loc().start() as usize;
        let close = paren.closing_loc().start() as usize;
        let gap = &self.text[selector_end.min(open)..open];
        if gap.is_empty() || !gap.iter().all(|&c| c == b' ' || c == b'\t') {
            return;
        }
        let Some(body) = paren.body() else {
            // `foo ()` is a call without arguments; `foo (;)` an error.
            if self.semicolon(open + 1, close) {
                self.rejected = true;
            }
            return;
        };
        let (bs, be) = match body.as_statements_node() {
            Some(s) => {
                let stmts: Vec<Node<'_>> = s.body().iter().collect();
                if stmts.len() != 1 {
                    self.rejected = true;
                    return;
                }
                let l = stmts[0].location();
                (l.start() as usize, l.end() as usize)
            }
            None => {
                let l = body.location();
                (l.start() as usize, l.end() as usize)
            }
        };
        if self.semicolon(open + 1, bs.max(open + 1)) || self.after_statement(&body, be, close) {
            self.rejected = true;
        }
    }

    /// A `;` in `a..b` (outside comments).
    fn semicolon(&self, a: usize, b: usize) -> bool {
        let mut in_comment = false;
        self.text[a..b.max(a)].iter().any(|&c| {
            match c {
                b'#' => in_comment = true,
                b'\n' => in_comment = false,
                b';' if !in_comment => return true,
                _ => {}
            }
            false
        })
    }

    /// Whether the text between the statement's end `be` and the `)` at
    /// `close` makes Parser fail (see [`ParenArgCheck`]).
    fn after_statement(&self, body: &Node<'_>, be: usize, close: usize) -> bool {
        let t = &self.text[..close];
        let mut i = skip_trivia(t, be);
        match t.get(i) {
            Some(b'\n') => i += 1,
            Some(b';') => return true,
            _ => return false,
        }
        // The bodies of the heredocs opened on the statement's line.
        let mut heredocs = Heredocs { spans: vec![] };
        heredocs.visit(body);
        loop {
            let next = heredocs
                .spans
                .iter()
                .filter(|&&(o, cs, _)| o < i && cs >= i)
                .map(|&(_, _, ce)| ce)
                .max();
            match next {
                Some(end) if end > i => i = end,
                _ => break,
            }
        }
        if self.skips_blank_lines {
            while let Some(j) = lookahead_line(t, i) {
                i = j;
            }
        }
        i = skip_trivia(t, i);
        matches!(t.get(i), Some(b'\n' | b';' | b'='))
    }
}

/// Parser's `c_space` (`[ \t\r\f\v]`).
fn c_space(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\r' | 0x0c | 0x0b)
}

/// A `\` + newline at `i`: the index after it.
fn continuation(t: &[u8], i: usize) -> Option<usize> {
    if t.get(i) != Some(&b'\\') {
        return None;
    }
    match t.get(i + 1) {
        Some(b'\n') => Some(i + 2),
        Some(b'\r') if t.get(i + 2) == Some(&b'\n') => Some(i + 3),
        _ => None,
    }
}

/// Skips Parser's `w_space_comment`s (spaces, `\` + newline, a comment up
/// to its newline) from `i`.
fn skip_trivia(t: &[u8], mut i: usize) -> usize {
    loop {
        match t.get(i) {
            Some(&c) if c_space(c) => i += 1,
            Some(b'#') => {
                while t.get(i).is_some_and(|&c| c != b'\n') {
                    i += 1;
                }
            }
            Some(b'\\') => match continuation(t, i) {
                Some(j) => i = j,
                None => return i,
            },
            _ => return i,
        }
    }
}

/// One line of the leading-dot lookahead, `c_space* w_space_comment '\n'`
/// at `i`: the index after its newline.
fn lookahead_line(t: &[u8], i: usize) -> Option<usize> {
    let mut j = i;
    while t.get(j).is_some_and(|&c| c_space(c)) {
        j += 1;
    }
    match t.get(j) {
        Some(b'\n') if j > i => Some(j + 1),
        Some(b'#') => {
            while t.get(j).is_some_and(|&c| c != b'\n') {
                j += 1;
            }
            (j < t.len()).then_some(j + 1)
        }
        Some(b'\\') => {
            let k = continuation(t, j)?;
            (t.get(k) == Some(&b'\n')).then_some(k + 1)
        }
        _ => None,
    }
}

/// The heredocs under a node: (opening start, closing start, closing end).
struct Heredocs {
    spans: Vec<(usize, usize, usize)>,
}

impl Heredocs {
    fn add(&mut self, open: ruby_prism::Location<'_>, close: Option<ruby_prism::Location<'_>>) {
        if let Some(c) = close
            && open.as_slice().starts_with(b"<<")
        {
            self.spans
                .push((open.start() as usize, c.start() as usize, c.end() as usize));
        }
    }
}

impl<'pr> Visit<'pr> for Heredocs {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            self.add(o, node.closing_loc());
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            self.add(o, node.closing_loc());
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(node.opening_loc(), Some(node.closing_loc()));
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.add(node.opening_loc(), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

/// Whether a call's name is an identifier (the lexer then reads a `(`
/// after a space as `tLPAREN_ARG`).
fn identifier_name(name: &[u8]) -> bool {
    name.first()
        .is_some_and(|&c| c == b'_' || c.is_ascii_alphabetic() || c >= 0x80)
}

impl<'pr> Visit<'pr> for ParenArgCheck<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if node.opening_loc().is_none()
            && let Some(m) = node.message_loc()
            && identifier_name(m.as_slice())
        {
            let first = node.arguments().and_then(|a| a.arguments().iter().next());
            self.check(m.end() as usize, first);
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if node.lparen_loc().is_none() {
            let first = node.arguments().and_then(|a| a.arguments().iter().next());
            self.check(node.keyword_loc().end() as usize, first);
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        if node.lparen_loc().is_none() {
            let first = node.arguments().and_then(|a| a.arguments().iter().next());
            self.check(node.keyword_loc().end() as usize, first);
        }
        ruby_prism::visit_yield_node(self, node);
    }
}

/// Under `parser_whitequark`, `text` with the whitespace-only lines that
/// the Parser gem lets a leading-dot line skip turned into comments (their
/// first byte becomes `#`, so offsets stay put), for each leading `.`/`&.`
/// Prism rejects; `None` when nothing changes. The Parser gem continues a
/// call chain across non-empty lines of whitespace (space, tab, VT, FF, CR)
/// and comment lines, but not across an empty line (Ruby 2.7 and later
/// only).
pub fn whitequark_leading_dots(
    text: &[u8],
    parser: Parser,
    opts: &ruby_prism::ParseOptions,
) -> Option<Vec<u8>> {
    // Ruby 2.7's leading-dot lookahead; earlier Parser versions differ.
    if !parser.whitequark || parser.target < 2.7 {
        return None;
    }
    let mut out: Option<Vec<u8>> = None;
    loop {
        let cur = out.as_deref().unwrap_or(text);
        let parse = ruby_prism::parse_with_options(cur, opts);
        let dots: Vec<usize> = parse
            .errors()
            .map(|e| e.location().start() as usize)
            .collect();
        drop(parse);
        let mut next = cur.to_vec();
        let mut changed = false;
        for dot in dots {
            changed |= skip_whitespace_lines(&mut next, dot);
        }
        if !changed {
            return out;
        }
        out = Some(next);
    }
}

/// [`whitequark_leading_dots`] for one error at `dot`.
fn skip_whitespace_lines(text: &mut [u8], dot: usize) -> bool {
    let ws = |c: u8| matches!(c, b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r');
    let rest = &text[dot..];
    let leading =
        (rest.first() == Some(&b'.') && rest.get(1) != Some(&b'.')) || rest.starts_with(b"&.");
    if !leading {
        return false;
    }
    let mut line_start = text[..dot]
        .iter()
        .rposition(|&c| c == b'\n')
        .map_or(0, |i| i + 1);
    if line_start == 0 || !text[line_start..dot].iter().all(|&c| ws(c)) {
        return false;
    }
    let mut marked = vec![];
    let mut code = false;
    // The lines before, back to one with code.
    while line_start > 0 {
        let end = line_start - 1;
        let start = text[..end]
            .iter()
            .rposition(|&c| c == b'\n')
            .map_or(0, |i| i + 1);
        let line = &text[start..end];
        match line.iter().position(|&c| !ws(c)) {
            _ if line.is_empty() => return false,
            None => marked.push(start),
            Some(i) if line[i] == b'#' => {}
            // `=begin`...`=end` ends the chain for the Parser gem.
            Some(_) if line.starts_with(b"=end") => return false,
            Some(_) => {
                code = true;
                break;
            }
        }
        line_start = start;
    }
    if !code {
        return false;
    }
    for &m in &marked {
        text[m] = b'#';
    }
    !marked.is_empty()
}

/// Whether Parser's tree of `text` holds a non-ASCII string or symbol: a
/// non-ASCII byte outside comments (it ends up in a literal, an identifier
/// or a regexp's source), or a string, xstring or symbol whose escapes make
/// one (`"\xE3"`, `?\M-a`). A regexp's `str` parts keep its source,
/// escapes included, so only their bytes count.
fn non_ascii_value(text: &[u8], comments: &[(usize, usize)], root: &Node<'_>) -> bool {
    let mut cursor = 0;
    for &(s, e) in comments
        .iter()
        .chain(std::iter::once(&(text.len(), text.len())))
    {
        if s > cursor && !text[cursor..s].is_ascii() {
            return true;
        }
        cursor = cursor.max(e);
    }
    let mut v = NonAsciiValue {
        regexp: 0,
        found: false,
    };
    v.visit(root);
    v.found
}

struct NonAsciiValue {
    /// Depth inside interpolated regexps.
    regexp: usize,
    found: bool,
}

impl<'pr> Visit<'pr> for NonAsciiValue {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.regexp += 1;
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
        self.regexp -= 1;
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.regexp += 1;
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
        self.regexp -= 1;
    }
}

impl NonAsciiValue {
    fn check(&mut self, node: &Node<'_>) {
        let non_ascii = |v: &[u8]| !v.is_ascii();
        if let Some(s) = node.as_string_node() {
            self.found |= self.regexp == 0 && non_ascii(s.unescaped());
        } else if let Some(s) = node.as_x_string_node() {
            self.found |= non_ascii(s.unescaped());
        } else if let Some(s) = node.as_symbol_node() {
            self.found |= non_ascii(s.unescaped());
        }
    }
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
                cover_parens(&mut covered, o, cl, c.arguments().is_some());
            }
            CALL_KIND
        } else if let Some(y) = node.as_yield_node() {
            if let (Some(o), Some(cl)) = (y.lparen_loc(), y.rparen_loc()) {
                cover_parens(&mut covered, o, cl, y.arguments().is_some());
            }
            let mut h = DefaultHasher::new();
            std::mem::discriminant(&node).hash(&mut h);
            h.finish() | 2
        } else if node.as_numbered_parameters_node().is_some()
            || node.as_it_parameters_node().is_some()
        {
            // Located at the whole block: no own text (Parser's numblock
            // records only the count).
            covered.push((loc.start() as usize, loc.end() as usize));
            let mut h = DefaultHasher::new();
            std::mem::discriminant(&node).hash(&mut h);
            if let Some(n) = node.as_numbered_parameters_node() {
                n.maximum().hash(&mut h);
            }
            h.finish() | 2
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
            // Not the own text of the node whose range holds it (which a
            // correction can change: `foo(<<~A\n..A\n)` to `foo <<~A`).
            f.covered.push((s, e));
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

/// Leaves a call's (or `yield`'s) parentheses out of its own text: the
/// whole `(...)` when it has no arguments (`foo( )` and `foo` are the same
/// call), else only `(` and `)`, so that the commas between arguments
/// (the call's own text either way) still count.
fn cover_parens(
    covered: &mut Vec<(usize, usize)>,
    open: ruby_prism::Location<'_>,
    close: ruby_prism::Location<'_>,
    has_args: bool,
) {
    if has_args {
        covered.push((open.start() as usize, open.end() as usize));
        covered.push((close.start() as usize, close.end() as usize));
    } else {
        covered.push((open.start() as usize, close.end() as usize));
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
    // An interpolated heredoc: its parts are its children, its terminator
    // line is its own (outside its location too).
    let terminator = |open: ruby_prism::Location<'_>, close: ruby_prism::Location<'_>| {
        open.as_slice()
            .starts_with(b"<<")
            .then(|| (close.start() as usize, close.end() as usize))
    };
    if let Some(d) = node.as_interpolated_string_node()
        && let (Some(o), Some(c)) = (d.opening_loc(), d.closing_loc())
    {
        return (false, terminator(o, c));
    }
    if let Some(d) = node.as_interpolated_x_string_node() {
        return (false, terminator(d.opening_loc(), d.closing_loc()));
    }
    (
        node.as_symbol_node().is_some() || node.as_regular_expression_node().is_some(),
        None,
    )
}

#[cfg(test)]
mod tests {
    #[test]
    fn whitequark_leading_dots_cases() {
        let wq = super::Parser {
            version: ruby_prism::Version::CRuby3_3,
            whitequark: true,
            target: 2.7,
        };
        let opts = super::options(wq, false);
        let fix = |s: &str| {
            super::whitequark_leading_dots(s.as_bytes(), wq, &opts)
                .map(|v| String::from_utf8(v).unwrap())
        };
        assert_eq!(fix("foo\n \n.bar\n").as_deref(), Some("foo\n#\n.bar\n"));
        assert_eq!(
            fix("foo\n  \n# c\n\t\n  &.bar\n").as_deref(),
            Some("foo\n# \n# c\n#\n  &.bar\n")
        );
        assert_eq!(
            fix("foo\n  \n  .bar\n  \n  .baz\n").as_deref(),
            Some("foo\n# \n  .bar\n# \n  .baz\n")
        );
        assert_eq!(fix("foo\n \n\n.bar\n"), None);
        assert_eq!(fix("foo\n\n \n.bar\n"), None);
        assert_eq!(fix("foo\n \n..bar\n"), None);
        assert_eq!(fix(" \n.bar\n"), None);
        assert_eq!(fix("foo\n \n=begin\n=end\n.bar\n"), None);
        let prism = super::Parser {
            whitequark: false,
            ..wq
        };
        assert_eq!(
            super::whitequark_leading_dots(b"foo\n \n.bar\n", prism, &opts),
            None
        );
        let old = super::Parser { target: 2.6, ..wq };
        assert_eq!(
            super::whitequark_leading_dots(b"foo\n \n.bar\n", old, &opts),
            None
        );
    }

    use super::{Parser, signature_with};

    const P33: Parser = Parser {
        version: ruby_prism::Version::CRuby3_3,
        whitequark: true,
        target: 3.3,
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
        assert!(same_layout(
            "foo(\n  <<~A.x\n    a\n  A\n)\n",
            "foo \\\n  <<~A.x\n    a\n  A\n\n"
        ));
        assert!(same_layout(
            "foo(\n  1,\n  <<~A\n    #{a}\n  A\n)\n",
            "foo \\\n  1,\n  <<~A\n    #{a}\n  A\n\n"
        ));
        assert!(!same_layout(
            "foo(<<~A)\n  #{a}\nA\n",
            "foo(<<~A)\n  #{a}\nB\nA\n"
        ));
    }

    #[test]
    fn omitted_call_parentheses() {
        assert!(same_layout("x = bar(1, 2)\n", "x = bar 1, 2\n"));
        assert!(same_layout("foo(2.., 1)\n", "foo 2.., 1\n"));
        assert!(same_layout(
            "def m\n  yield(a, b)\nend\n",
            "def m\n  yield a, b\nend\n"
        ));
        assert!(same_layout("foo(\n  a,\n  b\n)\n", "foo \\\n  a,\n  b\n\n"));
        assert!(!same_layout("foo(a).b\n", "foo a.b\n"));
        assert!(!same_layout("puts(a) + 1\n", "puts a + 1\n"));
    }

    #[test]
    fn parser_rejects_multi_statement_paren_args() {
        let at = |target: f64, t: &str| {
            let p = Parser { target, ..P33 };
            signature_with(t.as_bytes(), p, false, false, true).is_some()
        };
        let wq = |t: &str| at(2.7, t);
        assert!(!wq("foo (a; b)\n"));
        assert!(!wq("foo (a;)\n"));
        assert!(!wq("foo (;)\n"));
        assert!(!wq("foo (a\nb)\n"));
        assert!(!wq("foo.bar (a; b), c\n"));
        assert!(wq("foo ()\n"));
        assert!(wq("foo (\n\n)\n"));
        assert!(wq("foo (a), (b; c)\n"));
        assert!(wq("foo x, (a; b)\n"));
        assert!(wq("foo (a # ;\n)\n"));
        assert!(wq("foo ((a; b))\n"));
        // At most one newline token after the statement.
        assert!(wq("foo (a\n)\n"));
        assert!(!wq("foo (a\n\n)\n"));
        assert!(!wq("foo (a # c\n\n)\n"));
        assert!(!wq("foo (a\n;)\n"));
        assert!(!wq("foo (a\n=begin\n=end\n)\n"));
        assert!(wq("foo (\n\na\n)\n"));
        assert!(wq("foo (a \\\n\n)\n"));
        assert!(wq("foo (a\n \n  \t\n)\n"));
        assert!(!wq("foo (a\n \n\n)\n"));
        assert!(wq("foo (a\n  # c\n#\n  )\n"));
        assert!(!wq("foo (a\n# c\n\n)\n"));
        assert!(wq("foo (a\n \\\n\n)\n"));
        assert!(wq("foo (a\n \\\n \\\n)\n"));
        assert!(!wq("foo (a\n \\\n \\\n\n)\n"));
        assert!(!wq("foo (a\n#\\\n\n)\n"));
        assert!(wq("foo (<<~A\n\n  x\nA\n)\n"));
        assert!(wq("foo (<<~A # c\nA\n \n)\n"));
        assert!(!wq("foo (<<~A\n  #{x}\nA\n\n)\n"));
        assert!(wq("foo (<<~A + <<~B\nA\n\nB\n)\n"));
        // Before 2.7 the lexer skips no line after the newline token.
        assert!(at(2.6, "foo (a\n)\n"));
        assert!(!at(2.6, "foo (a\n \n)\n"));
        assert!(!at(2.6, "foo (a\n# c\n)\n"));
        assert!(at(2.6, "foo (a\n  )\n"));
        // Parser's 3.3 grammar takes a `compstmt`.
        assert!(at(3.3, "foo (a; b)\n"));
        assert!(at(3.4, "foo (a\n\n)\n"));
        let prism = Parser {
            whitequark: false,
            target: 2.7,
            ..P33
        };
        assert!(signature_with(b"foo (a; b)\n", prism, false, false, true).is_some());
    }
}
