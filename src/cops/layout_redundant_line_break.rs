//! `Layout/RedundantLineBreak` (rubocop 1.92.3), on Prism.
//!
//! Upstream reports an expression (a call chain, an assignment, a `&&`/`||`
//! continued with a backslash) that spans lines but would fit on one, with
//! its mixins `CheckAssignment`, `CheckSingleLineSuitability` and
//! `ReparsedEquivalence`. The single-line candidate is
//! `to_single_line(node.source).strip`; the offense needs that exact
//! correction, applied to the file, to reparse to the same AST.
//!
//! # Parser's tree
//!
//! The callbacks and checks need Parser's node structure: which node is a
//! `send`, its parent (the cop climbs from a `send` through parent `send`s,
//! `and`/`or` and the blocks it is the send node of), and the descendants
//! `safe_to_split?` and `configured_to_not_be_inspected?` look at. [`Tree`]
//! rebuilds that from Prism in Parser's pre-order:
//!
//! * a call with a literal block is a `block` whose first child is the
//!   `send` (without the block); `super`/`zsuper` with a block and `->` are
//!   blocks too, whose first child is not a `send`;
//! * `a.b op= v`, `a[i] op= v` (and `||=`, `&&=`) are an `op_asgn` holding
//!   the `send` `a.b` / `a[i]`; `a.b, c = ...` targets are `send`s;
//!   `Foo::Bar op= v` holds a `casgn` (`Foo::Bar`), and so does a
//!   `Foo::Bar, x = ...` target;
//! * the call inside `/(?<x>.)/ =~ s` is not a `send` (`match_with_lvasgn`);
//! * `begin` nodes are parentheses, `#{}` and bodies of two or more
//!   statements (except in parentheses, `#{}` and `begin ... end`);
//! * an `in` guard (`in x if y`) is not an `if`;
//! * a literal's `str` nodes: a `"..."`, `?a`, `%w` element and every
//!   literal part of an interpolated string, symbol, regexp or backtick
//!   string; the value of a regexp or backtick literal without
//!   interpolation is one `str`. Prism's `unescaped` is the value Parser
//!   gives them (escapes kept in regexps).
//!
//! Nodes Parser has no counterpart for (`ArgumentsNode`, `BlockNode`,
//! `ElseNode`, `ImplicitNode`, `ShareableConstantNode`, single statements)
//! are left out, so parents are Parser's.
//!
//! # Reparsed equivalence
//!
//! `ReparsedEquivalence#corrections_verify?` reparses the innermost
//! `def`/`class`/`module`/`sclass` holding the node (the whole file when
//! there is none) with the correction applied and compares it with the
//! original, after the cop's `normalize_reparsed_ast` (string concatenation
//! folded) and `preprocess_reparsed_source` (`__LINE__` renamed). Here both
//! sides are Prism trees compared by [`shape`]: node types and every
//! non-location field, without what Parser's AST does not have (locations,
//! the newline and static-literal flags, `locals`, a call's flags other
//! than safe navigation, string encoding and frozen flags, integer bases,
//! `ShareableConstantNode`), with Parser's `send`/`block` split and the
//! same string folding. Where Parser builds different nodes for the same
//! Prism tree (a multi-line literal is a `dstr` of lines in Parser, one
//! `StringNode` in Prism) the folding merges them the same way.
//!
//! Upstream quirks reproduced: the corrected scope is cut out of the
//! corrected source by `raw_source.length`, which counts the CRs of CRLF
//! line endings that the corrected source (Parser's buffer) no longer has,
//! so in a CRLF file the fragment loses its last characters (one per CRLF
//! in the file) and an offense inside a method or class never verifies;
//! the original side is the scope's node from the file's parse unless the
//! fragment has `__LINE__`, so a fragment that parses differently on its
//! own (`x = 1; def x.foo`) never verifies either. In a file whose magic
//! comment names another encoding than UTF-8, a scope with a non-ASCII
//! literal never verifies (the fragment parses as UTF-8, and Parser's
//! strings in different encodings differ), and for a transcoded encoding
//! (ISO-8859-1, Shift_JIS, ...) neither does the whole file (the UTF-8
//! buffer is reparsed under the magic comment).

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, ParseResult, Visit};
use std::cell::OnceCell;
use std::collections::HashMap;

pub const COP_NAME: &str = "Layout/RedundantLineBreak";

const MSG: &str = "Redundant line break detected.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantLineBreak),
    notes: "0 diffs incl. -a/-A: spec corpus (67 offenses), 5 default repos (28,187 offenses), InspectBlocks/LineLength Max/disabled/SingleLineBlockChain/tab width variants, edge cases (CRLF, BOM, encodings, heredocs, __LINE__); reparsed equivalence on Prism trees",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantLineBreak;

struct Settings {
    /// `InspectBlocks`.
    inspect_blocks: bool,
    /// `max_line_length`: `Layout/LineLength`'s `Max` (120 when unset) when
    /// that cop is enabled.
    max_line_length: Option<i64>,
    /// `LineLengthHelp#tab_indentation_width`.
    tab_width: Option<i64>,
    /// `single_line_block_chain_enabled?`.
    single_line_block_chain: bool,
}

impl super::NativeCop for RedundantLineBreak {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // Ruby's `a || b` on configuration values.
        fn truthy(v: Option<&Value>) -> Option<&Value> {
            v.filter(|v| !matches!(v, Value::Nil | Value::Bool(false)))
        }
        fn int(v: &Value, what: &str) -> Result<i64, String> {
            match v {
                Value::Int(i) => Ok(*i),
                _ => Err(format!("unsupported {what}")),
            }
        }
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            let ll = config.for_cop_owned("Layout/LineLength");
            Some(match truthy(ll.get("Max")) {
                Some(v) => int(v, "Layout/LineLength Max")?,
                None => 120,
            })
        } else {
            None
        };
        // `config.for_cop('Layout/IndentationStyle')['IndentationWidth'] ||
        // configured_indentation_width`, the latter `cop_config['IndentationWidth']
        // || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
        let style = config.for_cop_owned("Layout/IndentationStyle");
        let width = config.for_cop_owned("Layout/IndentationWidth");
        let tab_width = match truthy(style.get("IndentationWidth"))
            .or_else(|| truthy(cop_config.get("IndentationWidth")))
            .or_else(|| truthy(width.get("Width")))
        {
            Some(v) => int(v, "indentation width")?,
            None => 2,
        };
        Ok(Box::new(Settings {
            inspect_blocks: truthy(cop_config.get("InspectBlocks")).is_some(),
            max_line_length,
            tab_width: Some(tab_width),
            single_line_block_chain: config.cop_enabled_in_config("Layout/SingleLineBlockChain"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = file.source;
        let tree = Tree::build(src, &file.parse.node());
        let mut comment_lines: Vec<usize> = file
            .parse
            .comments()
            .map(|c| src.line_index().line_of(c.location().start() as usize) + 1)
            .collect();
        comment_lines.sort_unstable();

        // Parser's buffer (`Buffer#source`), which corrections rewrite and
        // the reparse reads: CRLF as LF, re-encoded to UTF-8.
        let buffer = src.buffer_source();
        let (buf, map): (&[u8], Option<&[u32]>) = match &buffer {
            Some((b, m)) => (b, Some(m)),
            None => (&src.raw, None),
        };
        let foreign = src.encoding().name != "UTF-8";
        let transcoded =
            foreign && !src.encoding().is_binary() && map.is_some() && !src.raw.is_ascii();
        // Parser's values in a transcoded file are the UTF-8 characters the
        // file means: the original side parses the buffer without its
        // encoding comment.
        let ctx_buf = transcoded.then(|| without_encoding_comment(buf));
        let mut cop = Cop {
            settings: self,
            src,
            tree: &tree,
            comment_lines,
            verifier: Verifier {
                raw_chars: raw_length(src, buf),
                binary: src.encoding().is_binary(),
                buf,
                map,
                file_parse: file.parse,
                file_nodes: file.nodes(),
                ctx_src: ctx_buf.as_deref().unwrap_or(buf),
                buf_parse: OnceCell::new(),
                transcoded,
                foreign,
            },
            originals: HashMap::new(),
            ignored: vec![],
            offense_line_ranges: vec![],
            verified: HashMap::new(),
            offenses: vec![],
        };
        // `on_lvasgn`'s guard: `processed_source.buffer.source.end_with?("%\n\n")`.
        let percent_end = buf.ends_with(b"%\n\n");
        for i in 0..tree.nodes.len() {
            match tree.nodes[i].kind {
                Kind::Send { .. } => cop.on_send(i),
                Kind::Lvasgn if !percent_end => cop.check_assignment(i),
                Kind::Asgn => cop.check_assignment(i),
                _ => {}
            }
        }
        cop.offenses
    }
}

// ---------------------------------------------------------------------------
// The cop

struct Cop<'a, 'b> {
    settings: &'a Settings,
    src: &'a SourceFile,
    tree: &'a Tree,
    /// 1-based lines of `processed_source.comments`, sorted.
    comment_lines: Vec<usize>,
    verifier: Verifier<'a, 'b>,
    /// `@normalized_originals`, by scope range (`None` for the file).
    originals: Originals,
    /// `ignored_nodes`.
    ignored: Vec<usize>,
    /// `@offense_line_ranges` (1-based, inclusive).
    offense_line_ranges: Vec<(usize, usize)>,
    /// Memo of `verified_by_reparse([node])`: its result for a node never
    /// changes, and every `send` inside a node climbs back to it.
    verified: HashMap<usize, bool>,
    offenses: Vec<Offense>,
}

impl Cop<'_, '_> {
    /// `on_send`: climbs to "the whole expression".
    fn on_send(&mut self, i: usize) {
        let t = self.tree;
        let mut node = i;
        while let Some(parent) = t.parent(node) {
            let p = &t.nodes[parent];
            let climb = matches!(p.kind, Kind::Send { csend: false, .. })
                || self.convertible_block(node)
                || matches!(p.kind, Kind::AndOr { .. });
            if !climb {
                break;
            }
            node = parent;
        }
        if self.offense(node) && !self.part_of_ignored_node(node) {
            self.register_offense(node);
        }
    }

    /// `check_assignment`.
    fn check_assignment(&mut self, i: usize) {
        if self.offense(i) && !self.part_of_ignored_node(i) {
            self.register_offense(i);
        }
    }

    /// `convertible_block?`: the send node of a block, called with
    /// parentheses or without arguments.
    fn convertible_block(&self, node: usize) -> bool {
        let t = self.tree;
        let Some(parent) = t.parent(node) else {
            return false;
        };
        let Kind::Send { paren, args, .. } = t.nodes[node].kind else {
            return false;
        };
        t.nodes[parent].kind == Kind::Block && parent + 1 == node && (paren || !args)
    }

    /// `IgnoredNode#part_of_ignored_node?`.
    fn part_of_ignored_node(&self, i: usize) -> bool {
        let n = &self.tree.nodes[i];
        self.ignored.iter().any(|&j| {
            let ig = &self.tree.nodes[j];
            ig.b <= n.b && ig.e >= n.e
        })
    }

    /// `register_offense`.
    fn register_offense(&mut self, i: usize) {
        let line_range = self.joined_line_range(i);
        if self.too_long_as_single_line(line_range) {
            return;
        }
        let (b, e) = (self.tree.nodes[i].b, self.tree.nodes[i].e);
        // `node.source`: the buffer's bytes (raw bytes in a binary file).
        let (nb, ne) = (self.verifier.to_buf(b), self.verifier.to_buf(e));
        let replacement = strip(&to_single_line(&self.verifier.buf[nb..ne])).to_vec();
        let verified = match self.verified.get(&i) {
            Some(&v) => v,
            None => {
                let v = self
                    .verifier
                    .verifies(b, e, &replacement, &mut self.originals);
                self.verified.insert(i, v);
                v
            }
        };
        if !verified {
            return;
        }
        if !self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: b,
                end: e,
                correctable: true,
                edits: vec![Edit {
                    begin: b,
                    end: e,
                    replacement,
                    replacement_json: None,
                }],
                ..Offense::default()
            });
        }
        self.ignored.push(i);
        self.offense_line_ranges
            .retain(|r| !(line_range.0 <= r.0 && r.1 <= line_range.1));
        self.offense_line_ranges.push(line_range);
    }

    /// `joined_line_range`: offenses registered on a line the node shares
    /// get joined onto that line too.
    fn joined_line_range(&self, i: usize) -> (usize, usize) {
        let (first, last) = self.lines(i);
        let mut lo = first;
        let mut hi = last;
        for &(b, e) in &self.offense_line_ranges {
            if b <= last && first <= e {
                lo = lo.min(b);
                hi = hi.max(e);
            }
        }
        (lo, hi)
    }

    /// `offense?`.
    fn offense(&self, i: usize) -> bool {
        let (first, last) = self.lines(i);
        if !self.multiline(i) || !self.suitable_as_single_line(i, first, last) {
            return false;
        }
        match self.tree.nodes[i].kind {
            // `operator_keyword?`: `require_backslash?`.
            Kind::AndOr { op } => {
                let line0 = crate::cops::util::line0(self.src, op);
                self.src.line_text(line0).ends_with('\\')
            }
            Kind::Send { index_chained, .. } => {
                !index_chained && !self.configured_to_not_be_inspected(i)
            }
            _ => !self.configured_to_not_be_inspected(i),
        }
    }

    /// `CheckSingleLineSuitability#suitable_as_single_line?`.
    fn suitable_as_single_line(&self, i: usize, first: usize, last: usize) -> bool {
        !self.too_long_as_single_line((first, last))
            && !self.comment_within(first, last)
            && !self
                .tree
                .descendants(i)
                .any(|d| self.tree.nodes[d].bars_split)
    }

    /// `comment_within?`.
    fn comment_within(&self, first: usize, last: usize) -> bool {
        let k = self.comment_lines.partition_point(|&l| l < first);
        self.comment_lines.get(k).is_some_and(|&l| l <= last)
    }

    /// `too_long_as_single_line?`: the lines joined by `to_single_line`.
    fn too_long_as_single_line(&self, (first, last): (usize, usize)) -> bool {
        let Some(max) = self.settings.max_line_length else {
            return false;
        };
        let lines: Vec<_> = (first..=last)
            .filter(|&l| l <= self.src.line_count())
            .map(|l| self.src.line_bytes(l - 1))
            .collect();
        let line = to_single_line(&lines.join(&b'\n'));
        (self.line_length(&line) as i64) > max
    }

    /// `LineLengthHelp#line_length`: characters plus the indentation
    /// difference of leading tabs.
    fn line_length(&self, line: &[u8]) -> usize {
        // A binary file's lines are `ASCII-8BIT` strings: one byte, one
        // character.
        let len = if self.src.encoding().is_binary() {
            line.len()
        } else {
            String::from_utf8_lossy(line).chars().count()
        };
        let Some(width) = self.settings.tab_width else {
            return len;
        };
        let index = if !line.starts_with(b"\t") {
            0
        } else {
            line.iter().position(|&c| c != b'\t').unwrap_or(0)
        };
        (len as i64 + index as i64 * (width - 1)).max(0) as usize
    }

    /// `configured_to_not_be_inspected?`.
    fn configured_to_not_be_inspected(&self, i: usize) -> bool {
        let t = self.tree;
        // `other_cop_takes_precedence?`: a single-line block that is the
        // receiver or an argument of a call with a dot.
        if self.settings.single_line_block_chain
            && t.descendants(i).any(|d| {
                t.nodes[d].kind == Kind::Block
                    && !self.multiline(d)
                    && t.parent(d)
                        .is_some_and(|p| matches!(t.nodes[p].kind, Kind::Send { dot: true, .. }))
            })
        {
            return true;
        }
        if self.settings.inspect_blocks {
            return false;
        }
        t.nodes[i].kind == Kind::Block
            || t.descendants(i)
                .any(|d| t.nodes[d].kind == Kind::Block && self.multiline(d))
    }

    /// 1-based `first_line` / `last_line`.
    fn lines(&self, i: usize) -> (usize, usize) {
        let n = &self.tree.nodes[i];
        let idx = self.src.line_index();
        (idx.line_of(n.b) + 1, idx.line_of(n.e) + 1)
    }

    fn multiline(&self, i: usize) -> bool {
        self.tree.nodes[i].multiline
    }
}

/// Ruby's `String#strip`.
fn strip(s: &[u8]) -> &[u8] {
    let is_strip = |c: &u8| is_space(*c) || *c == 0;
    let start = s.iter().position(|c| !is_strip(c)).unwrap_or(s.len());
    let end = s
        .iter()
        .rposition(|c| !is_strip(c))
        .map_or(start, |i| i + 1);
    &s[start..end.max(start)]
}

/// Ruby's `\s`.
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `CheckSingleLineSuitability#to_single_line`.
fn to_single_line(source: &[u8]) -> Vec<u8> {
    use std::sync::LazyLock;
    static PATTERNS: LazyLock<[regex::bytes::Regex; 4]> = LazyLock::new(|| {
        let re = |p: &str| {
            regex::bytes::Regex::new(&format!("(?-u){}", p.replace("SP", r"[ \t\n\x0B\x0C\r]")))
                .unwrap()
        };
        [
            // Double quote, backslash, and then single quote.
            re(r#"" *\\\nSP*'"#),
            // Single quote, backslash, and then double quote.
            re(r#"' *\\\nSP*""#),
            // Double or single quote, backslash, then same quote.
            re(r#"" *\\\nSP*"|' *\\\nSP*'"#),
            // Any other line break, with or without backslash.
            re(r"SP*\\?\nSP*"),
        ]
    });
    let s = PATTERNS[0].replace_all(source, &b"\" + '"[..]);
    let s = PATTERNS[1].replace_all(&s, &b"' + \""[..]);
    let s = PATTERNS[2].replace_all(&s, &b""[..]);
    let s = join_method_chains(&s);
    PATTERNS[3].replace_all(&s, &b" "[..]).into_owned()
}

/// `gsub(/\n\s*(?=(&)?\.\w)/, '')`: extra space within method chaining.
fn join_method_chains(b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\n' {
            let mut j = i + 1;
            while j < b.len() && is_space(b[j]) {
                j += 1;
            }
            let k = if b.get(j) == Some(&b'&') { j + 1 } else { j };
            if b.get(k) == Some(&b'.')
                && b.get(k + 1)
                    .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                i = j;
                continue;
            }
            // `(&)?` may also match nothing.
            if b.get(j) == Some(&b'.')
                && b.get(j + 1)
                    .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
            {
                i = j;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

/// Byte offsets where the characters of `b` start, as Ruby counts them:
/// every byte in a binary string, and in a UTF-8 one each valid character
/// plus each byte of an invalid or incomplete sequence (`"\x82\xA0"` is
/// two).
fn char_starts(b: &[u8], binary: bool) -> impl Iterator<Item = usize> + '_ {
    let mut i = 0;
    std::iter::from_fn(move || {
        if i >= b.len() {
            return None;
        }
        let start = i;
        let step = if binary || b[i] < 0x80 {
            1
        } else {
            let n = match b[i] {
                0xC2..=0xDF => 2,
                0xE0..=0xEF => 3,
                0xF0..=0xF4 => 4,
                _ => 1,
            };
            match b.get(i..i + n).map(std::str::from_utf8) {
                Some(Ok(_)) => n,
                _ => 1,
            }
        };
        i += step;
        Some(start)
    })
}

/// `processed_source.raw_source.length`. Parser's `reencode_string`
/// retags the raw string with the encoding its magic comment names, so
/// the length is in characters of that encoding: those of the transcoded
/// buffer plus the CRs it drops from CRLFs, or bytes in a binary file.
fn raw_length(src: &SourceFile, buf: &[u8]) -> usize {
    let raw = &src.raw;
    if src.encoding().is_binary() {
        raw.len()
    } else if src.encoding().name == "UTF-8" {
        chars(raw, false)
    } else {
        chars(buf, false) + raw.windows(2).filter(|w| w == b"\r\n").count()
    }
}

/// Ruby's `String#length`.
fn chars(b: &[u8], binary: bool) -> usize {
    char_starts(b, binary).count()
}

/// Byte offset of the character offset `n` (see [`chars`]), clamped.
fn byte_of_char(b: &[u8], n: usize, binary: bool) -> usize {
    char_starts(b, binary).nth(n).unwrap_or(b.len())
}

// ---------------------------------------------------------------------------
// ReparsedEquivalence

struct Verifier<'a, 'b> {
    /// `processed_source.raw_source.length` (see [`raw_length`]).
    raw_chars: usize,
    /// Parser's buffer is binary, so its lengths and positions are bytes.
    binary: bool,
    /// Parser's buffer source.
    buf: &'b [u8],
    /// Raw offset of each byte of `buf`, when it differs from the raw source.
    map: Option<&'b [u32]>,
    file_parse: &'a ParseResult<'a>,
    /// The shared walk of `file_parse`.
    file_nodes: &'a super::nodes::NodeIndex<'a>,
    /// The source of the original side: `buf`, without its encoding
    /// comment when `transcoded`.
    ctx_src: &'b [u8],
    /// Prism's parse of `ctx_src`, when it differs from the raw source.
    buf_parse: OnceCell<ParseResult<'b>>,
    /// The buffer is the raw source transcoded to UTF-8. Reparsed with its
    /// magic comment it never matches the original where it has non-ASCII
    /// literals.
    transcoded: bool,
    /// The file's encoding is not UTF-8 (see [`shape::tagged`]).
    foreign: bool,
}

type Originals = HashMap<Option<(usize, usize)>, Option<shape::T>>;

impl<'a> Verifier<'a, '_> {
    fn to_buf(&self, raw: usize) -> usize {
        match self.map {
            Some(m) => m.partition_point(|&o| (o as usize) < raw),
            None => raw,
        }
    }

    /// The tree the original side comes from: Prism's parse of the buffer
    /// (CRLF as LF, as Parser's), offsets into `buf`.
    fn root(&self) -> Node<'_> {
        match self.map {
            Some(_) => self
                .buf_parse
                .get_or_init(|| ruby_prism::parse(self.ctx_src))
                .node(),
            None => self.file_parse.node(),
        }
    }

    /// [`ScopeFinder`] over the file's parse: the last scope in pre-order
    /// (entered through `Visit::visit`) whose range contains `b..e`.
    fn file_scope(&self, b: usize, e: usize) -> Option<Node<'a>> {
        use super::nodes::Kind as K;
        let nodes = self.file_nodes;
        [
            K::DefNode,
            K::ClassNode,
            K::ModuleNode,
            K::SingletonClassNode,
        ]
        .into_iter()
        .filter_map(|k| {
            nodes.ids_of(k).iter().rev().copied().find(|&id| {
                let loc = nodes.node(id).location();
                nodes.entered(id) && (loc.start() as usize) <= b && e <= loc.end() as usize
            })
        })
        .max()
        .map(|id| {
            // SAFETY: `Node` holds raw pointers and a `PhantomData` tied
            // to the parse result's lifetime and has no `Drop`; a bitwise
            // copy is another handle.
            unsafe { std::ptr::read(nodes.node(id)) }
        })
    }

    /// Whether the original side's strings carry the file's encoding.
    fn original_tagged(&self) -> bool {
        self.foreign && !self.transcoded
    }

    /// `verified_by_reparse([node], oversized: :verify)` with the cop's
    /// `apply_reparse_correction` (replace the node by `replacement`):
    /// `corrections_verify?` for the node's `reparse_scope`.
    fn verifies(&self, b: usize, e: usize, replacement: &[u8], originals: &mut Originals) -> bool {
        let (nb, ne) = (self.to_buf(b), self.to_buf(e));
        let buf = self.buf;
        let mut corrected = Vec::with_capacity(buf.len() + replacement.len());
        corrected.extend_from_slice(&buf[..nb]);
        corrected.extend_from_slice(replacement);
        corrected.extend_from_slice(&buf[ne..]);

        let scope = match self.map {
            // The file's own parse: its shared walk.
            None => self.file_scope(nb, ne),
            Some(_) => {
                let root = self.root();
                let mut finder = ScopeFinder {
                    range: (nb, ne),
                    scope: None,
                };
                finder.visit(&root);
                finder.scope
            }
        };
        match scope {
            Some(scope) => {
                let loc = scope.location();
                let (sb, se) = (loc.start() as usize, loc.end() as usize);
                // `corrected_scope_fragment`: the edits' length delta is
                // taken against `raw_source`, CRs of CRLFs included.
                let bin = self.binary;
                let delta = chars(&corrected, bin) as isize - self.raw_chars as isize;
                let from = chars(&buf[..sb], bin);
                let to = chars(&buf[..se], bin) as isize + delta;
                let fb = byte_of_char(&corrected, from, bin);
                let fe = if to <= from as isize {
                    fb
                } else {
                    byte_of_char(&corrected, to as usize, bin)
                };
                let original =
                    self.normalized_original(originals, &buf[sb..se], Some((sb, se)), Some(&scope));
                parses_equivalently(original, &corrected[fb..fe], false)
            }
            None => {
                let original = self.normalized_original(originals, self.ctx_src, None, None);
                parses_equivalently(original, &corrected, self.foreign)
            }
        }
    }

    /// `normalized_original`: the scope's node (or the file's AST), or a
    /// reparse of its preprocessed source when preprocessing changes it or
    /// it holds `__LINE__`.
    fn normalized_original(
        &self,
        originals: &mut Originals,
        source: &[u8],
        key: Option<(usize, usize)>,
        node: Option<&Node<'_>>,
    ) -> Option<shape::T> {
        let pre = preprocess(source);
        if pre.is_some() || contains(source, b"__LINE__") {
            let pre = pre.unwrap_or_else(|| source.to_vec());
            let reparsed = ruby_prism::parse(&pre);
            let tag = self.original_tagged() && key.is_none();
            return reparsed
                .is_success()
                .then(|| shape::tagged(tag, || shape::root(&reparsed)));
        }
        if let Some(t) = originals.get(&key) {
            return t.clone();
        }
        let t = Some(shape::tagged(self.original_tagged(), || match node {
            Some(n) => shape::of(n),
            None => shape::root_node(&self.root()),
        }));
        originals.insert(key, t.clone());
        t
    }
}

/// The source without its magic encoding comment (`coding: name` blanked
/// out on the first two lines), so that Prism reads it as UTF-8.
fn without_encoding_comment(buf: &[u8]) -> Vec<u8> {
    use std::sync::LazyLock;
    static CODING: LazyLock<regex::bytes::Regex> =
        LazyLock::new(|| regex::bytes::Regex::new(r"(?i-u)coding[:=][ \t]*[\w.-]+").unwrap());
    let mut out = buf.to_vec();
    let head = buf
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c == b'\n')
        .nth(1)
        .map_or(buf.len(), |(i, _)| i);
    if let Some(m) = CODING.find(&buf[..head]) {
        out[m.start()..m.end()].fill(b' ');
    }
    out
}

/// `parses_equivalently?` once the original side is normalized.
/// `tagged`: the corrected source keeps the file's magic comment.
fn parses_equivalently(original: Option<shape::T>, corrected: &[u8], tagged: bool) -> bool {
    let Some(original) = original else {
        return false;
    };
    let pre = preprocess(corrected);
    let rewritten = ruby_prism::parse(pre.as_deref().unwrap_or(corrected));
    rewritten.is_success() && shape::tagged(tagged, || shape::root(&rewritten)) == original
}

/// The cop's `preprocess_reparsed_source`: `gsub(/\b__LINE__\b/,
/// '__LINE0__')`; `None` when nothing changes.
fn preprocess(source: &[u8]) -> Option<Vec<u8>> {
    const KW: &[u8] = b"__LINE__";
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut out: Option<Vec<u8>> = None;
    let mut last = 0;
    let mut i = 0;
    while let Some(p) = find(&source[i..], KW) {
        let at = i + p;
        let end = at + KW.len();
        let before = at == 0 || !word(source[at - 1]);
        let after = end == source.len() || !word(source[end]);
        if before && after {
            let o = out.get_or_insert_with(|| Vec::with_capacity(source.len() + 8));
            o.extend_from_slice(&source[last..at]);
            o.extend_from_slice(b"__LINE0__");
            last = end;
        }
        i = at + 1;
    }
    if let Some(o) = out.as_mut() {
        o.extend_from_slice(&source[last..]);
    }
    out
}

fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    find(hay, needle).is_some()
}

/// `reparse_scope`: the innermost `def`/`defs`/`class`/`module`/`sclass`
/// whose range contains the node's.
struct ScopeFinder<'pr> {
    range: (usize, usize),
    scope: Option<Node<'pr>>,
}

impl<'pr> Visit<'pr> for ScopeFinder<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let is_scope = matches!(
            node,
            Node::DefNode { .. }
                | Node::ClassNode { .. }
                | Node::ModuleNode { .. }
                | Node::SingletonClassNode { .. }
        );
        if is_scope {
            let loc = node.location();
            if (loc.start() as usize) <= self.range.0 && self.range.1 <= loc.end() as usize {
                // Pre-order: a later scope containing the range is nested
                // in the earlier one.
                self.scope = Some(node);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Parser's tree

/// What the cop needs to know of a Parser node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Other,
    /// `send` / `csend` (`csend`), with `loc.dot` (`dot`), `parenthesized?`
    /// (`paren`), `arguments?` (`args`, a block pass included) and
    /// `index_access_call_chained?` (`index_chained`).
    Send {
        csend: bool,
        dot: bool,
        paren: bool,
        args: bool,
        index_chained: bool,
    },
    /// `block` / `numblock` / `itblock`; its send node, if any, is the next
    /// node.
    Block,
    /// `and` / `or`, with the start of `loc.operator`.
    AndOr {
        op: usize,
    },
    /// `lvasgn`, whose callback is the cop's own `on_lvasgn`.
    Lvasgn,
    /// The other assignments `CheckAssignment` handles: `ivasgn cvasgn
    /// gvasgn casgn masgn op_asgn or_asgn and_asgn`.
    Asgn,
}

#[derive(Debug)]
struct PNode {
    /// Expression range (raw bytes).
    b: usize,
    e: usize,
    parent: usize,
    /// One past the last node of this node's subtree.
    end: usize,
    kind: Kind,
    /// A descendant of this kind makes `safe_to_split?` false: `if case
    /// kwbegin def defs rescue ensure`, a heredoc or a `str` whose value has
    /// a newline, a multi-line `begin` or `sym`.
    bars_split: bool,
    /// `multiline?`; for a block, `BlockNode#multiline?`: its braces or
    /// `do`/`end` are on different lines.
    multiline: bool,
}

const NONE: usize = usize::MAX;

struct Tree {
    nodes: Vec<PNode>,
}

impl Tree {
    fn build(src: &SourceFile, root: &Node<'_>) -> Tree {
        let mut b = Builder {
            src,
            nodes: vec![],
            cur: NONE,
            stack: vec![],
        };
        b.visit(root);
        Tree { nodes: b.nodes }
    }

    fn parent(&self, i: usize) -> Option<usize> {
        let p = self.nodes[i].parent;
        (p != NONE).then_some(p)
    }

    /// `each_descendant`, in pre-order.
    fn descendants(&self, i: usize) -> std::ops::Range<usize> {
        i + 1..self.nodes[i].end
    }
}

/// What a Prism node contributes to Parser's tree.
enum Entry {
    /// No Parser node of its own.
    Transparent,
    Node {
        kind: Kind,
        bars_split: bool,
    },
}

/// The Prism node kinds whose children's Parser shape depends on them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Other,
    /// Its statements are the children of its own Parser node.
    OwnsStatements,
    /// An `in` clause, with the start of its pattern.
    In(usize),
}

struct Frame {
    pushed: Option<usize>,
    ctx: Option<Ctx>,
}

struct Builder<'s> {
    src: &'s SourceFile,
    nodes: Vec<PNode>,
    cur: usize,
    stack: Vec<Frame>,
}

impl Builder<'_> {
    fn push(&mut self, b: usize, e: usize, kind: Kind, bars_split: bool) -> usize {
        let i = self.nodes.len();
        self.nodes.push(PNode {
            b,
            e,
            parent: self.cur,
            end: i + 1,
            kind,
            bars_split,
            multiline: self.multiline(b, e),
        });
        self.cur = i;
        i
    }

    /// Makes node `i` a block delimited by `open` and `close`.
    fn set_block(
        &mut self,
        i: usize,
        open: ruby_prism::Location<'_>,
        close: ruby_prism::Location<'_>,
    ) {
        self.nodes[i].kind = Kind::Block;
        self.nodes[i].multiline = self.multiline(open.start() as usize, close.start() as usize);
    }

    fn pop(&mut self, i: usize) {
        self.nodes[i].end = self.nodes.len();
        self.cur = self.nodes[i].parent;
    }

    fn multiline(&self, b: usize, e: usize) -> bool {
        let idx = self.src.line_index();
        idx.line_of(b) != idx.line_of(e)
    }

    fn ctx(&self) -> Ctx {
        self.stack
            .iter()
            .rev()
            .find_map(|f| f.ctx)
            .unwrap_or(Ctx::Other)
    }

    fn enter(&mut self, node: &Node<'_>) {
        let loc = node.location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        let ctx = match node {
            Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. }
            | Node::BeginNode { .. } => Some(Ctx::OwnsStatements),
            Node::InNode { .. } => {
                let pattern = node.as_in_node().unwrap().pattern();
                Some(Ctx::In(pattern.location().start() as usize))
            }
            Node::StatementsNode { .. } => None,
            _ => Some(Ctx::Other),
        };
        let entry = self.entry(node, b, e);
        let pushed = match entry {
            Entry::Transparent => None,
            Entry::Node { kind, bars_split } => Some(self.push(b, e, kind, bars_split)),
        };
        self.stack.push(Frame { pushed, ctx });
    }

    fn leave(&mut self) {
        if let Some(Frame {
            pushed: Some(i), ..
        }) = self.stack.pop()
        {
            self.pop(i);
        }
    }

    fn entry(&self, node: &Node<'_>, b: usize, e: usize) -> Entry {
        let other = |bars_split| Entry::Node {
            kind: Kind::Other,
            bars_split,
        };
        let has_newline = |s: &[u8]| s.contains(&b'\n');
        match node {
            Node::BlockNode { .. }
            | Node::ElseNode { .. }
            | Node::ImplicitNode { .. }
            | Node::ShareableConstantNode { .. }
            | Node::StatementsNode { .. }
            | Node::ArgumentsNode { .. } => Entry::Transparent,
            Node::LocalVariableWriteNode { .. } => Entry::Node {
                kind: Kind::Lvasgn,
                bars_split: false,
            },
            Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::ConstantPathTargetNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. } => Entry::Node {
                kind: Kind::Asgn,
                bars_split: false,
            },
            // `a.b, c = ...`: `(send a :b=)`.
            Node::CallTargetNode { .. } => {
                let n = node.as_call_target_node().unwrap();
                Entry::Node {
                    kind: Kind::Send {
                        csend: n.is_safe_navigation(),
                        dot: true,
                        paren: false,
                        args: false,
                        index_chained: false,
                    },
                    bars_split: false,
                }
            }
            // `a[i], c = ...`: `(send a :[]= i)`.
            Node::IndexTargetNode { .. } => {
                let n = node.as_index_target_node().unwrap();
                Entry::Node {
                    kind: Kind::Send {
                        csend: n.is_safe_navigation(),
                        dot: false,
                        paren: false,
                        args: n.arguments().is_some() || n.block().is_some(),
                        index_chained: false,
                    },
                    bars_split: false,
                }
            }
            Node::AndNode { .. } => Entry::Node {
                kind: Kind::AndOr {
                    op: node.as_and_node().unwrap().operator_loc().start() as usize,
                },
                bars_split: false,
            },
            Node::OrNode { .. } => Entry::Node {
                kind: Kind::AndOr {
                    op: node.as_or_node().unwrap().operator_loc().start() as usize,
                },
                bars_split: false,
            },
            // An `in` guard is an `if_guard`.
            Node::IfNode { .. } | Node::UnlessNode { .. } => {
                other(!matches!(self.ctx(), Ctx::In(p) if p == b))
            }
            Node::CaseNode { .. } | Node::DefNode { .. } | Node::RescueModifierNode { .. } => {
                other(true)
            }
            // `kwbegin`, or the `rescue`/`ensure` of a body.
            Node::BeginNode { .. } => {
                let n = node.as_begin_node().unwrap();
                if n.begin_keyword_loc().is_some()
                    || n.rescue_clause().is_some()
                    || n.ensure_clause().is_some()
                {
                    other(true)
                } else {
                    Entry::Transparent
                }
            }
            Node::StringNode { .. } => {
                let n = node.as_string_node().unwrap();
                other(heredoc(n.opening_loc()) || has_newline(n.unescaped()))
            }
            Node::InterpolatedStringNode { .. } => other(heredoc(
                node.as_interpolated_string_node().unwrap().opening_loc(),
            )),
            Node::XStringNode { .. } => {
                other(has_newline(node.as_x_string_node().unwrap().unescaped()))
            }
            Node::RegularExpressionNode { .. } => other(has_newline(
                node.as_regular_expression_node().unwrap().unescaped(),
            )),
            Node::MatchLastLineNode { .. } => other(has_newline(
                node.as_match_last_line_node().unwrap().unescaped(),
            )),
            Node::SymbolNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. } => other(self.multiline(b, e)),
            _ => other(false),
        }
    }

    /// The `send` of a call: `send` or `csend` with its attributes.
    fn send_kind(call: &ruby_prism::CallNode<'_>) -> Kind {
        let csend = call.is_safe_navigation();
        let index = call.name().as_slice() == b"[]";
        let receiver_index = call
            .receiver()
            .and_then(|r| r.as_call_node())
            .is_some_and(|r| {
                !r.is_safe_navigation()
                    && r.name().as_slice() == b"[]"
                    && crate::cops::util::literal_block(&r).is_none()
            });
        Kind::Send {
            csend,
            dot: call.call_operator_loc().is_some(),
            paren: call.opening_loc().is_some_and(|l| l.as_slice() == b"("),
            args: crate::cops::util::has_parser_args(call),
            index_chained: !csend && index && receiver_index,
        }
    }

    /// The `send` target of `a.b op= v` (`receiver.b`).
    fn call_target(
        &mut self,
        safe: bool,
        receiver: Option<Node<'_>>,
        message: Option<ruby_prism::Location<'_>>,
        dot: bool,
    ) -> usize {
        let top = self.cur;
        let b = receiver
            .as_ref()
            .map_or(self.nodes[top].b, |r| r.location().start() as usize);
        let e = message.map_or(b, |m| m.end() as usize);
        self.push(
            b,
            e,
            Kind::Send {
                csend: safe,
                dot,
                paren: false,
                args: false,
                index_chained: false,
            },
            false,
        )
    }
}

fn heredoc(opening: Option<ruby_prism::Location<'_>>) -> bool {
    opening.is_some_and(|l| l.as_slice().starts_with(b"<<"))
}

macro_rules! call_write {
    ($name:ident, $ty:ident) => {
        fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
            let receiver = node.receiver();
            let i = self.call_target(
                node.is_safe_navigation(),
                receiver,
                node.message_loc(),
                node.call_operator_loc().is_some(),
            );
            if let Some(r) = node.receiver() {
                self.visit(&r);
            }
            self.pop(i);
            self.visit(&node.value());
        }
    };
}

macro_rules! index_write {
    ($name:ident, $ty:ident) => {
        fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
            let top = self.cur;
            let b = node
                .receiver()
                .map_or(self.nodes[top].b, |r| r.location().start() as usize);
            let receiver_index = node
                .receiver()
                .and_then(|r| r.as_call_node())
                .is_some_and(|r| {
                    !r.is_safe_navigation()
                        && r.name().as_slice() == b"[]"
                        && crate::cops::util::literal_block(&r).is_none()
                });
            let csend = node.is_safe_navigation();
            let i = self.push(
                b,
                node.closing_loc().end() as usize,
                Kind::Send {
                    csend,
                    dot: node.call_operator_loc().is_some(),
                    paren: false,
                    args: node.arguments().is_some() || node.block().is_some(),
                    index_chained: !csend && receiver_index,
                },
                false,
            );
            if let Some(r) = node.receiver() {
                self.visit(&r);
            }
            if let Some(a) = node.arguments() {
                self.visit_arguments_node(&a);
            }
            if let Some(blk) = node.block() {
                self.visit(&blk.as_node());
            }
            self.pop(i);
            self.visit(&node.value());
        }
    };
}

macro_rules! const_path_write {
    ($name:ident, $ty:ident) => {
        fn $name(&mut self, node: &ruby_prism::$ty<'pr>) {
            // `(op_asgn (casgn scope :Name) ...)`.
            let target = node.target();
            let loc = target.location();
            let i = self.push(loc.start() as usize, loc.end() as usize, Kind::Asgn, false);
            ruby_prism::visit_constant_path_node(self, &target);
            self.pop(i);
            self.visit(&node.value());
        }
    };
}

impl<'pr> Visit<'pr> for Builder<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.leave();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.enter(&node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.leave();
    }

    /// Two or more statements are a `begin`, except where they are the
    /// children of a `begin`/`kwbegin` already.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let body = node.body();
        let own = body.iter().count() >= 2 && self.ctx() != Ctx::OwnsStatements;
        let pushed = own.then(|| {
            let loc = node.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            let bars = self.multiline(b, e);
            self.push(b, e, Kind::Other, bars)
        });
        // Statements of a statement are not this one's.
        self.stack.push(Frame {
            pushed: None,
            ctx: Some(Ctx::Other),
        });
        ruby_prism::visit_statements_node(self, node);
        self.stack.pop();
        if let Some(i) = pushed {
            self.pop(i);
        }
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let top = self.cur;
        let kind = Builder::send_kind(node);
        match node.block() {
            Some(block) if block.as_block_node().is_some() => {
                // `(block (send ...) args body)`.
                let bn = block.as_block_node().unwrap();
                self.set_block(top, bn.opening_loc(), bn.closing_loc());
                let (b, e) = crate::cops::util::send_range(node);
                let i = self.push(b, e, kind, false);
                if let Some(r) = node.receiver() {
                    self.visit(&r);
                }
                if let Some(a) = node.arguments() {
                    self.visit_arguments_node(&a);
                }
                self.pop(i);
                self.visit(&block);
            }
            _ => {
                self.nodes[top].kind = kind;
                ruby_prism::visit_call_node(self, node);
            }
        }
    }

    /// `(block (super ...) args body)`.
    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        match node.block() {
            Some(block) if block.as_block_node().is_some() => {
                let top = self.cur;
                let bn = block.as_block_node().unwrap();
                self.set_block(top, bn.opening_loc(), bn.closing_loc());
                let b = self.nodes[top].b;
                let i = self.push(b, b, Kind::Other, false);
                if let Some(a) = node.arguments() {
                    self.visit_arguments_node(&a);
                }
                self.pop(i);
                self.visit(&block);
            }
            _ => ruby_prism::visit_super_node(self, node),
        }
    }

    /// `(block (zsuper) args body)`.
    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if let Some(block) = node.block() {
            let top = self.cur;
            self.set_block(top, block.opening_loc(), block.closing_loc());
            let b = self.nodes[top].b;
            let i = self.push(b, b, Kind::Other, false);
            self.pop(i);
            self.visit_block_node(&block);
        }
    }

    /// `(block (lambda) args body)`.
    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let top = self.cur;
        self.set_block(top, node.opening_loc(), node.closing_loc());
        let op = node.operator_loc();
        let i = self.push(op.start() as usize, op.end() as usize, Kind::Other, false);
        self.pop(i);
        ruby_prism::visit_lambda_node(self, node);
    }

    /// `(match_with_lvasgn regexp value)`: the `=~` is no `send`.
    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            self.visit_arguments_node(&a);
        }
    }

    call_write!(visit_call_operator_write_node, CallOperatorWriteNode);
    call_write!(visit_call_or_write_node, CallOrWriteNode);
    call_write!(visit_call_and_write_node, CallAndWriteNode);
    index_write!(visit_index_operator_write_node, IndexOperatorWriteNode);
    index_write!(visit_index_or_write_node, IndexOrWriteNode);
    index_write!(visit_index_and_write_node, IndexAndWriteNode);
    const_path_write!(
        visit_constant_path_operator_write_node,
        ConstantPathOperatorWriteNode
    );
    const_path_write!(visit_constant_path_or_write_node, ConstantPathOrWriteNode);
    const_path_write!(visit_constant_path_and_write_node, ConstantPathAndWriteNode);
}

// ---------------------------------------------------------------------------

/// Prism trees compared the way upstream compares Parser ASTs
/// (`Parser::AST::Node#==` after `normalize_reparsed_ast`): node types and
/// every field that is not a location (see the module docs for what is
/// left out), with the cop's `fold_string_concatenation`.
///
/// Generic over Prism's node types (from `config.json` of prism 2.1.0, one
/// table row per type: variant, cast, type number, kept flags, fields);
/// `CallNode`, string nodes and `ShareableConstantNode` are written out.
mod shape {
    use ruby_prism::{Integer, Node, NodeList, ParseResult};

    #[derive(Clone, PartialEq, Debug)]
    pub struct T {
        kind: u16,
        flags: u16,
        data: Vec<u8>,
        kids: Vec<T>,
    }

    /// An absent optional child.
    const NIL: u16 = u16::MAX;
    /// A node list.
    const LIST: u16 = u16::MAX - 1;
    /// Parser's `str`, with its value.
    const STR: u16 = u16::MAX - 2;
    /// Parser's `dstr`.
    const DSTR: u16 = u16::MAX - 3;
    /// Parser's `begin` of several top-level statements.
    const BEGIN: u16 = u16::MAX - 4;
    /// Parser's `send`/`csend` (`CallNode` without its literal block).
    const SEND: u16 = u16::MAX - 5;
    /// Parser's `block` around a `send`.
    const BLOCK: u16 = u16::MAX - 6;

    // Flags kept per node type: Parser's AST has none of
    // `PM_NODE_FLAG_NEWLINE` / `PM_NODE_FLAG_STATIC_LITERAL`, string
    // encodings and frozenness, integer bases, or call flags other than
    // safe navigation; a regexp's options are its `regopt`.
    const GENERIC: u16 = !0b11;
    const NONE: u16 = 0;
    const SAFE_NAV: u16 = 4;
    const REGEXP_OPTIONS: u16 = 0x3fc;

    impl T {
        fn new(kind: u16, flags: u16) -> T {
            T {
                kind,
                flags,
                data: vec![],
                kids: vec![],
            }
        }

        fn kid(&mut self, node: &Node<'_>) {
            self.kids.push(of(node));
        }

        fn opt(&mut self, node: Option<Node<'_>>) {
            self.kids.push(match node {
                Some(n) => of(&n),
                None => T::new(NIL, 0),
            });
        }

        fn list(&mut self, nodes: &NodeList<'_>) {
            let mut t = T::new(LIST, 0);
            t.kids = nodes.iter().map(|n| of(&n)).collect();
            self.kids.push(t);
        }

        fn bytes(&mut self, b: &[u8]) {
            self.data.extend_from_slice(&(b.len() as u32).to_le_bytes());
            self.data.extend_from_slice(b);
        }

        fn opt_bytes(&mut self, b: Option<&[u8]>) {
            match b {
                Some(b) => {
                    self.data.push(1);
                    self.bytes(b);
                }
                None => self.data.push(0),
            }
        }

        fn integer(&mut self, i: &Integer<'_>) {
            let (negative, digits) = i.to_u32_digits();
            self.data.push(u8::from(negative));
            self.data
                .extend_from_slice(&(digits.len() as u32).to_le_bytes());
            for d in digits {
                self.data.extend_from_slice(&d.to_le_bytes());
            }
        }

        /// A string field (`unescaped`, `filepath`), with its encoding tag.
        fn string(&mut self, b: &[u8]) {
            self.bytes(b);
            self.data.push(encoding_tag(b) as u8);
        }

        fn str(value: Vec<u8>) -> T {
            let mut t = T::new(STR, encoding_tag(&value));
            t.data = value;
            t
        }

        fn stringish(&self) -> bool {
            self.kind == STR || self.kind == DSTR
        }
    }

    thread_local! {
        static TAGGED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    /// Runs `f` with string values tagged as being in the file's
    /// (non-UTF-8) encoding: Parser's literals carry the encoding of the
    /// source they were parsed from, and two strings with non-ASCII
    /// characters in different encodings are never `==`. A fragment parsed
    /// on its own has no magic comment and is UTF-8.
    pub fn tagged<R>(tag: bool, f: impl FnOnce() -> R) -> R {
        let old = TAGGED.replace(tag);
        let r = f();
        TAGGED.set(old);
        r
    }

    fn encoding_tag(b: &[u8]) -> u16 {
        u16::from(!b.is_ascii() && TAGGED.get())
    }

    /// The parse's `ast`: nothing, the only statement, or a `begin`.
    pub fn root(parse: &ParseResult<'_>) -> T {
        root_node(&parse.node())
    }

    pub fn root_node(program: &Node<'_>) -> T {
        let body = program.as_program_node().unwrap().statements().body();
        let mut nodes: Vec<Node<'_>> = body.iter().collect();
        match nodes.len() {
            0 => T::new(NIL, 0),
            1 => of(&nodes.pop().unwrap()),
            _ => {
                let mut t = T::new(BEGIN, 0);
                t.kids = nodes.iter().map(of).collect();
                t
            }
        }
    }

    /// `merge_string_parts`: nested `dstr`s flattened, adjacent `str`s
    /// merged; one `str` left is that `str`, otherwise a `dstr`.
    fn merge_string_parts(parts: Vec<T>) -> T {
        let mut merged: Vec<T> = vec![];
        for part in parts
            .into_iter()
            .flat_map(|p| if p.kind == DSTR { p.kids } else { vec![p] })
        {
            match merged.last_mut() {
                Some(last) if last.kind == STR && part.kind == STR => {
                    last.data.extend_from_slice(&part.data);
                    last.flags |= part.flags;
                }
                _ => merged.push(part),
            }
        }
        if merged.len() == 1 && merged[0].kind == STR {
            return merged.pop().unwrap();
        }
        let mut t = T::new(DSTR, 0);
        t.kids = merged;
        t
    }

    /// A `send`: `(send receiver name args...)`, folded by
    /// `string_concatenation_parts` when it is a `+` of strings.
    fn send(call: &ruby_prism::CallNode<'_>) -> T {
        let mut t = T::new(SEND, call.flags() & SAFE_NAV);
        t.bytes(call.name().as_slice());
        t.opt(call.receiver());
        if let Some(args) = call.arguments() {
            for a in &args.arguments() {
                t.kid(&a);
            }
        }
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            t.kid(&b);
        }
        if !call.is_safe_navigation()
            && call.name().as_slice() == b"+"
            && t.kids.iter().all(T::stringish)
        {
            return merge_string_parts(t.kids);
        }
        t
    }

    pub fn of(node: &Node<'_>) -> T {
        macro_rules! field {
            ($t:ident, $n:ident, node, $f:ident) => {
                $t.kid(&$n.$f())
            };
            ($t:ident, $n:ident, typed, $f:ident) => {
                $t.kid(&$n.$f().as_node())
            };
            ($t:ident, $n:ident, opt, $f:ident) => {
                $t.opt($n.$f())
            };
            ($t:ident, $n:ident, opt_typed, $f:ident) => {
                $t.opt($n.$f().map(|x| x.as_node()))
            };
            ($t:ident, $n:ident, list, $f:ident) => {
                $t.list(&$n.$f())
            };
            ($t:ident, $n:ident, string, $f:ident) => {
                $t.string($n.$f())
            };
            ($t:ident, $n:ident, constant, $f:ident) => {
                $t.bytes($n.$f().as_slice())
            };
            ($t:ident, $n:ident, opt_constant, $f:ident) => {
                $t.opt_bytes($n.$f().map(|c| c.as_slice()))
            };
            ($t:ident, $n:ident, int, $f:ident) => {
                $t.integer(&$n.$f())
            };
            ($t:ident, $n:ident, small, $f:ident) => {
                $t.bytes(&u32::from($n.$f()).to_le_bytes())
            };
            ($t:ident, $n:ident, float, $f:ident) => {
                $t.bytes(&$n.$f().to_bits().to_le_bytes())
            };
        }
        macro_rules! table {
            ($($variant:ident $cast:ident $kind:literal $mask:ident [$($op:ident $f:ident),*])*) => {
                match node {
                    Node::CallNode { .. } => {
                        let call = node.as_call_node().unwrap();
                        match call.block().filter(|b| b.as_block_node().is_some()) {
                            Some(block) => {
                                let mut t = T::new(BLOCK, 0);
                                t.kids.push(send(&call));
                                t.kid(&block);
                                t
                            }
                            None => send(&call),
                        }
                    }
                    Node::StringNode { .. } => T::str(node.as_string_node().unwrap().unescaped().to_vec()),
                    // `__FILE__` is a `str` in Parser.
                    Node::SourceFileNode { .. } => T::str(node.as_source_file_node().unwrap().filepath().to_vec()),
                    Node::InterpolatedStringNode { .. } => {
                        let parts = node.as_interpolated_string_node().unwrap().parts();
                        merge_string_parts(parts.iter().map(|p| of(&p)).collect())
                    }
                    Node::ShareableConstantNode { .. } => of(&node.as_shareable_constant_node().unwrap().write()),
                    $(Node::$variant { .. } => {
                        let n = node.$cast().unwrap();
                        #[allow(unused_mut)]
                        let mut t = T::new($kind, n.flags() & $mask);
                        $(field!(t, n, $op, $f);)*
                        t
                    })*
                }
            };
        }
        table! {
            AliasGlobalVariableNode as_alias_global_variable_node 0 GENERIC [node new_name, node old_name]
            AliasMethodNode as_alias_method_node 1 GENERIC [node new_name, node old_name]
            AlternationPatternNode as_alternation_pattern_node 2 GENERIC [node left, node right]
            AndNode as_and_node 3 GENERIC [node left, node right]
            ArgumentsNode as_arguments_node 4 GENERIC [list arguments]
            ArrayNode as_array_node 5 GENERIC [list elements]
            ArrayPatternNode as_array_pattern_node 6 GENERIC [opt constant, list requireds, opt rest, list posts]
            AssocNode as_assoc_node 7 GENERIC [node key, node value]
            AssocSplatNode as_assoc_splat_node 8 GENERIC [opt value]
            BackReferenceReadNode as_back_reference_read_node 9 GENERIC [constant name]
            BeginNode as_begin_node 10 GENERIC [opt_typed statements, opt_typed rescue_clause, opt_typed else_clause, opt_typed ensure_clause]
            BlockArgumentNode as_block_argument_node 11 GENERIC [opt expression]
            BlockLocalVariableNode as_block_local_variable_node 12 GENERIC [constant name]
            BlockNode as_block_node 13 GENERIC [opt parameters, opt body]
            BlockParameterNode as_block_parameter_node 14 GENERIC [opt_constant name]
            BlockParametersNode as_block_parameters_node 15 GENERIC [opt_typed parameters, list locals]
            BreakNode as_break_node 16 GENERIC [opt_typed arguments]
            CallAndWriteNode as_call_and_write_node 17 SAFE_NAV [opt receiver, constant read_name, constant write_name, node value]
            CallOperatorWriteNode as_call_operator_write_node 19 SAFE_NAV [opt receiver, constant read_name, constant write_name, constant binary_operator, node value]
            CallOrWriteNode as_call_or_write_node 20 SAFE_NAV [opt receiver, constant read_name, constant write_name, node value]
            CallTargetNode as_call_target_node 21 SAFE_NAV [node receiver, constant name]
            CapturePatternNode as_capture_pattern_node 22 GENERIC [node value, typed target]
            CaseMatchNode as_case_match_node 23 GENERIC [opt predicate, list conditions, opt_typed else_clause]
            CaseNode as_case_node 24 GENERIC [opt predicate, list conditions, opt_typed else_clause]
            ClassNode as_class_node 25 GENERIC [node constant_path, opt superclass, opt body, constant name]
            ClassVariableAndWriteNode as_class_variable_and_write_node 26 GENERIC [constant name, node value]
            ClassVariableOperatorWriteNode as_class_variable_operator_write_node 27 GENERIC [constant name, node value, constant binary_operator]
            ClassVariableOrWriteNode as_class_variable_or_write_node 28 GENERIC [constant name, node value]
            ClassVariableReadNode as_class_variable_read_node 29 GENERIC [constant name]
            ClassVariableTargetNode as_class_variable_target_node 30 GENERIC [constant name]
            ClassVariableWriteNode as_class_variable_write_node 31 GENERIC [constant name, node value]
            ConstantAndWriteNode as_constant_and_write_node 32 GENERIC [constant name, node value]
            ConstantOperatorWriteNode as_constant_operator_write_node 33 GENERIC [constant name, node value, constant binary_operator]
            ConstantOrWriteNode as_constant_or_write_node 34 GENERIC [constant name, node value]
            ConstantPathAndWriteNode as_constant_path_and_write_node 35 GENERIC [typed target, node value]
            ConstantPathNode as_constant_path_node 36 GENERIC [opt parent, opt_constant name]
            ConstantPathOperatorWriteNode as_constant_path_operator_write_node 37 GENERIC [typed target, node value, constant binary_operator]
            ConstantPathOrWriteNode as_constant_path_or_write_node 38 GENERIC [typed target, node value]
            ConstantPathTargetNode as_constant_path_target_node 39 GENERIC [opt parent, opt_constant name]
            ConstantPathWriteNode as_constant_path_write_node 40 GENERIC [typed target, node value]
            ConstantReadNode as_constant_read_node 41 GENERIC [constant name]
            ConstantTargetNode as_constant_target_node 42 GENERIC [constant name]
            ConstantWriteNode as_constant_write_node 43 GENERIC [constant name, node value]
            DefNode as_def_node 44 GENERIC [constant name, opt receiver, opt_typed parameters, opt body]
            DefinedNode as_defined_node 45 GENERIC [node value]
            ElseNode as_else_node 46 GENERIC [opt_typed statements]
            EmbeddedStatementsNode as_embedded_statements_node 47 GENERIC [opt_typed statements]
            EmbeddedVariableNode as_embedded_variable_node 48 GENERIC [node variable]
            EnsureNode as_ensure_node 49 GENERIC [opt_typed statements]
            ErrorRecoveryNode as_error_recovery_node 50 GENERIC [opt unexpected]
            FalseNode as_false_node 51 GENERIC []
            FindPatternNode as_find_pattern_node 52 GENERIC [opt constant, typed left, list requireds, typed right]
            FlipFlopNode as_flip_flop_node 53 GENERIC [opt left, opt right]
            FloatNode as_float_node 54 GENERIC [float value]
            ForNode as_for_node 55 GENERIC [node index, node collection, opt_typed statements]
            ForwardingArgumentsNode as_forwarding_arguments_node 56 GENERIC []
            ForwardingParameterNode as_forwarding_parameter_node 57 GENERIC []
            ForwardingSuperNode as_forwarding_super_node 58 GENERIC [opt_typed block]
            GlobalVariableAndWriteNode as_global_variable_and_write_node 59 GENERIC [constant name, node value]
            GlobalVariableOperatorWriteNode as_global_variable_operator_write_node 60 GENERIC [constant name, node value, constant binary_operator]
            GlobalVariableOrWriteNode as_global_variable_or_write_node 61 GENERIC [constant name, node value]
            GlobalVariableReadNode as_global_variable_read_node 62 GENERIC [constant name]
            GlobalVariableTargetNode as_global_variable_target_node 63 GENERIC [constant name]
            GlobalVariableWriteNode as_global_variable_write_node 64 GENERIC [constant name, node value]
            HashNode as_hash_node 65 GENERIC [list elements]
            HashPatternNode as_hash_pattern_node 66 GENERIC [opt constant, list elements, opt rest]
            IfNode as_if_node 67 GENERIC [node predicate, opt_typed statements, opt subsequent]
            ImaginaryNode as_imaginary_node 68 GENERIC [node numeric]
            ImplicitNode as_implicit_node 69 GENERIC [node value]
            ImplicitRestNode as_implicit_rest_node 70 GENERIC []
            InNode as_in_node 71 GENERIC [node pattern, opt_typed statements]
            IndexAndWriteNode as_index_and_write_node 72 SAFE_NAV [opt receiver, opt_typed arguments, opt_typed block, node value]
            IndexOperatorWriteNode as_index_operator_write_node 73 SAFE_NAV [opt receiver, opt_typed arguments, opt_typed block, constant binary_operator, node value]
            IndexOrWriteNode as_index_or_write_node 74 SAFE_NAV [opt receiver, opt_typed arguments, opt_typed block, node value]
            IndexTargetNode as_index_target_node 75 SAFE_NAV [node receiver, opt_typed arguments, opt_typed block]
            InstanceVariableAndWriteNode as_instance_variable_and_write_node 76 GENERIC [constant name, node value]
            InstanceVariableOperatorWriteNode as_instance_variable_operator_write_node 77 GENERIC [constant name, node value, constant binary_operator]
            InstanceVariableOrWriteNode as_instance_variable_or_write_node 78 GENERIC [constant name, node value]
            InstanceVariableReadNode as_instance_variable_read_node 79 GENERIC [constant name]
            InstanceVariableTargetNode as_instance_variable_target_node 80 GENERIC [constant name]
            InstanceVariableWriteNode as_instance_variable_write_node 81 GENERIC [constant name, node value]
            IntegerNode as_integer_node 82 NONE [int value]
            InterpolatedMatchLastLineNode as_interpolated_match_last_line_node 83 REGEXP_OPTIONS [list parts]
            InterpolatedRegularExpressionNode as_interpolated_regular_expression_node 84 REGEXP_OPTIONS [list parts]
            InterpolatedSymbolNode as_interpolated_symbol_node 86 GENERIC [list parts]
            InterpolatedXStringNode as_interpolated_x_string_node 87 GENERIC [list parts]
            ItLocalVariableReadNode as_it_local_variable_read_node 88 GENERIC []
            ItParametersNode as_it_parameters_node 89 GENERIC []
            KeywordHashNode as_keyword_hash_node 90 GENERIC [list elements]
            KeywordRestParameterNode as_keyword_rest_parameter_node 91 GENERIC [opt_constant name]
            LambdaNode as_lambda_node 92 GENERIC [opt parameters, opt body]
            LocalVariableAndWriteNode as_local_variable_and_write_node 93 GENERIC [node value, constant name, small depth]
            LocalVariableOperatorWriteNode as_local_variable_operator_write_node 94 GENERIC [node value, constant name, constant binary_operator, small depth]
            LocalVariableOrWriteNode as_local_variable_or_write_node 95 GENERIC [node value, constant name, small depth]
            LocalVariableReadNode as_local_variable_read_node 96 GENERIC [constant name, small depth]
            LocalVariableTargetNode as_local_variable_target_node 97 GENERIC [constant name, small depth]
            LocalVariableWriteNode as_local_variable_write_node 98 GENERIC [constant name, small depth, node value]
            MatchLastLineNode as_match_last_line_node 99 REGEXP_OPTIONS [string unescaped]
            MatchPredicateNode as_match_predicate_node 100 GENERIC [node value, node pattern]
            MatchRequiredNode as_match_required_node 101 GENERIC [node value, node pattern]
            MatchWriteNode as_match_write_node 102 GENERIC [typed call, list targets]
            ModuleNode as_module_node 103 GENERIC [node constant_path, opt body, constant name]
            MultiTargetNode as_multi_target_node 104 GENERIC [list lefts, opt rest, list rights]
            MultiWriteNode as_multi_write_node 105 GENERIC [list lefts, opt rest, list rights, node value]
            NextNode as_next_node 106 GENERIC [opt_typed arguments]
            NilNode as_nil_node 107 GENERIC []
            NoBlockParameterNode as_no_block_parameter_node 108 GENERIC []
            NoKeywordsParameterNode as_no_keywords_parameter_node 109 GENERIC []
            NumberedParametersNode as_numbered_parameters_node 110 GENERIC [small maximum]
            NumberedReferenceReadNode as_numbered_reference_read_node 111 GENERIC [small number]
            OptionalKeywordParameterNode as_optional_keyword_parameter_node 112 GENERIC [constant name, node value]
            OptionalParameterNode as_optional_parameter_node 113 GENERIC [constant name, node value]
            OrNode as_or_node 114 GENERIC [node left, node right]
            ParametersNode as_parameters_node 115 GENERIC [list requireds, list optionals, opt rest, list posts, list keywords, opt keyword_rest, opt block]
            ParenthesesNode as_parentheses_node 116 GENERIC [opt body]
            PinnedExpressionNode as_pinned_expression_node 117 GENERIC [node expression]
            PinnedVariableNode as_pinned_variable_node 118 GENERIC [node variable]
            PostExecutionNode as_post_execution_node 119 GENERIC [opt_typed statements]
            PreExecutionNode as_pre_execution_node 120 GENERIC [opt_typed statements]
            ProgramNode as_program_node 121 GENERIC [typed statements]
            RangeNode as_range_node 122 GENERIC [opt left, opt right]
            RationalNode as_rational_node 123 NONE [int numerator, int denominator]
            RedoNode as_redo_node 124 GENERIC []
            RegularExpressionNode as_regular_expression_node 125 REGEXP_OPTIONS [string unescaped]
            RequiredKeywordParameterNode as_required_keyword_parameter_node 126 GENERIC [constant name]
            RequiredParameterNode as_required_parameter_node 127 GENERIC [constant name]
            RescueModifierNode as_rescue_modifier_node 128 GENERIC [node expression, node rescue_expression]
            RescueNode as_rescue_node 129 GENERIC [list exceptions, opt reference, opt_typed statements, opt_typed subsequent]
            RestParameterNode as_rest_parameter_node 130 GENERIC [opt_constant name]
            RetryNode as_retry_node 131 GENERIC []
            ReturnNode as_return_node 132 GENERIC [opt_typed arguments]
            SelfNode as_self_node 133 GENERIC []
            SingletonClassNode as_singleton_class_node 135 GENERIC [node expression, opt body]
            SourceEncodingNode as_source_encoding_node 136 GENERIC []
            SourceLineNode as_source_line_node 138 GENERIC []
            SplatNode as_splat_node 139 GENERIC [opt expression]
            StatementsNode as_statements_node 140 GENERIC [list body]
            SuperNode as_super_node 142 GENERIC [opt_typed arguments, opt block]
            SymbolNode as_symbol_node 143 NONE [string unescaped]
            TrueNode as_true_node 144 GENERIC []
            UndefNode as_undef_node 145 GENERIC [list names]
            UnlessNode as_unless_node 146 GENERIC [node predicate, opt_typed statements, opt_typed else_clause]
            UntilNode as_until_node 147 GENERIC [node predicate, opt_typed statements]
            WhenNode as_when_node 148 GENERIC [list conditions, opt_typed statements]
            WhileNode as_while_node 149 GENERIC [node predicate, opt_typed statements]
            XStringNode as_x_string_node 150 NONE [string unescaped]
            YieldNode as_yield_node 151 GENERIC [opt_typed arguments]
        }
    }
}
