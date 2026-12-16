//! `Bundler/DuplicatedGroup`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) searches the whole AST, in pre-order, for
//! `(send nil? :group ...)` and groups the matches by a key: the nearest
//! ancestor `block` (not `numblock`/`itblock`) whose method is `source`,
//! `git`, `platforms` or `path` contributes `"#{method}#{first_argument
//! source}"`, followed by the group's attributes, sorted and joined with no
//! separator. Every group after the first of a key is reported, on the first
//! line of its `send`, from the send's column to its `last_column` (a range
//! that can be empty or run past the first line), with `Gem group `<args
//! sources joined by ", ">` already defined on line <first's line> of the
//! Gemfile.`. No configuration, no autocorrect; the department severity
//! (the `Severity: warning` of `default.yml` is applied by the runner).
//!
//! An attribute is, per Parser argument:
//!
//! * a `hash` (braced, or keyword arguments, which rubocop-ast builds as
//!   `hash`): its `pair` sources (not `kwsplat`s), sorted and joined by ", ";
//! * a node that responds to `value`: `str`/`sym` give their contents,
//!   `int`/`float`/`rational`/`complex` Ruby's `to_s` of the number, `dstr`
//!   the join of its children's values (a `begin` or a variable gives its
//!   source), and `xstr` the `to_s` of its first child node (an s-expression);
//! * anything else: its source.
//!
//! Parser shapes over Prism:
//!
//! * The `send`s are receiver-less `CallNode`s named `group`; their Parser
//!   arguments are Prism's plus a `&blk`, and their range excludes a
//!   literal block (`send_range`).
//! * The ancestor `block`s are `CallNode`s with a literal `BlockNode`: the
//!   call's receiver and arguments are inside Parser's `block` too, and so
//!   is the group's own block. Numbered-parameter blocks are `numblock`s
//!   from target Ruby 2.7, `it` blocks `itblock`s from 3.4.
//! * `__FILE__` is a `str` of the file path, `__LINE__` an `int`; `- 1` (a
//!   sign, a space and a number) is one `int` under parser_whitequark and a
//!   `-@` send under parser_prism.
//! * Multi-line strings and heredocs are `dstr`s of one `str` per line in
//!   Parser; their joined value equals Prism's unescaped content.
//!
//! An `xstr`'s value is its first child's `to_s` (Parser's s-expression):
//! the `str` of its first line (escapes read by parsing that line alone;
//! in a `<<~` heredoc dedented as Parser's `Dedenter` does, and dropped
//! when that empties it before an interpolation),
//! an interpolated variable, or the `begin` of an interpolation (an
//! interpolated back reference, `#$&`, is a `gvar` below target Ruby 3.3).
//! `Walker::sexp` renders the common node kinds exactly. Not reproduced
//! (no corpus hits): a child holding another kind (a block with
//! parameters, `unless`, a heredoc, a quoted symbol, ...) is keyed by
//! `ParserEq`'s equality serialization instead, so it can only match an
//! `xstr` whose child has the same Parser node and also takes that path;
//! a first line that does not parse alone is keyed by its source.

use super::bundler_gem_comment::gem_declaration::utf8_bytes;
use super::style_string_literals::line_chunks;
use super::util::{
    BlockKind, ParserEq, block_kind, column, literal_block, offense, parser_args, send_range,
    signed_numeric,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::Quote;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Bundler/DuplicatedGroup";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicatedGroup),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only; fixtures for Include \
            (Gemfile, gems.rb, *.gemfile, other .rb), source/git/platforms/path keys, \
            block/numblock/itblock at TargetRubyVersion 2.6/3.4, cbase/csend receivers, \
            disable directive, CRLF, magic encoding, hash/kwargs/kwsplat/&blk args, numerics \
            (signed, rational, complex, under parser_whitequark and parser_prism), \
            __FILE__/__LINE__, heredocs, dstr, and xstr first-child s-expressions \
            (multi-line, escapes, <<~ dedent with tabs/blank lines/continuations/interpolation, interpolated variables, back-refs below/at 3.3, sends, \
            blocks, if/unless, literals). No autocorrect upstream.",
};

pub struct DuplicatedGroup;

struct Cfg {
    /// Target Ruby 2.7+: numbered-parameter blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby 3.4+: `it` blocks are `itblock`s.
    itblock: bool,
    /// Target Ruby before 3.3: parser_whitequark lexes an interpolated
    /// back reference (`"#$&"`) as a `gvar`.
    embedded_back_ref_gvar: bool,
}

impl super::NativeCop for DuplicatedGroup {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
            embedded_back_ref_gvar: ruby < 3.3,
        }))
    }
}

/// One `group` send, in search order.
struct Group {
    key: Vec<u8>,
    begin: usize,
    end: usize,
    line: usize,
    name: Quote,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let mut w = Walker {
            cfg: self,
            file,
            path: file.path.as_os_str().as_bytes(),
            fold_signed: file.config.parser_engine() == "parser_whitequark",
            sources: vec![],
            groups: vec![],
            scan: std::cell::OnceCell::new(),
        };
        w.visit(&file.parse.node());

        // `group_by` keeps the keys in first-occurrence order.
        let mut keys: Vec<(&[u8], Vec<usize>)> = vec![];
        for (i, g) in w.groups.iter().enumerate() {
            match keys.iter_mut().find(|(k, _)| *k == g.key.as_slice()) {
                Some((_, v)) => v.push(i),
                None => keys.push((&g.key, vec![i])),
            }
        }
        let mut offenses = vec![];
        for (_, idx) in keys.iter().filter(|(_, v)| v.len() > 1) {
            let first = w.groups[idx[0]].line;
            for &i in &idx[1..] {
                let g = &w.groups[i];
                let msg = format!(
                    "Gem group `{}` already defined on line {} of the Gemfile.",
                    g.name.text, first
                );
                let mut o = offense(COP_NAME, Severity::Convention, msg, g.begin, g.end, None);
                o.message_state = g.name.state(State::FORMATTED_BINARY);
                offenses.push(o);
            }
        }
        offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    path: &'a [u8],
    fold_signed: bool,
    /// Keys of the enclosing `source`/`git`/`platforms`/`path` blocks.
    sources: Vec<Vec<u8>>,
    groups: Vec<Group>,
    /// The source for byte scans (newlines, backslashes, indentation),
    /// with multibyte characters' bytes masked so that a Shift_JIS trail
    /// byte `0x5C` is not read as a backslash. Built on first use.
    scan: std::cell::OnceCell<Vec<u8>>,
}

const SOURCE_BLOCK_NAMES: [&[u8]; 4] = [b"source", b"git", b"platforms", b"path"];

impl Walker<'_, '_> {
    /// [`Walker::scan`]: the raw source, or for a multibyte encoding a
    /// copy with each multibyte character's bytes as `0x80`.
    fn scan(&self) -> &[u8] {
        self.scan.get_or_init(|| {
            let src = self.file.source;
            let mut out = src.raw.to_vec();
            let mut i = 0;
            while i < out.len() {
                let len = src.char_len_at(&src.raw, i);
                if len > 1 {
                    out[i..i + len].fill(0x80);
                }
                i += len;
            }
            out
        })
    }

    fn src(&self, node: &Node<'_>) -> &[u8] {
        let l = node.location();
        &self.file.source.raw[l.start() as usize..l.end() as usize]
    }

    /// The `source_key` a qualifying ancestor block gives, if this call is
    /// one.
    fn source_key(&self, call: &CallNode<'_>) -> Option<Vec<u8>> {
        let block = literal_block(call)?;
        let is_block = match block_kind(&block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        };
        let name = call.name().as_slice();
        if !is_block || !SOURCE_BLOCK_NAMES.contains(&name) {
            return None;
        }
        let mut key = name.to_vec();
        if let Some(a) = parser_args(call.arguments(), call.block()).first() {
            key.extend_from_slice(self.src(a));
        }
        Some(key)
    }

    fn record(&mut self, call: &CallNode<'_>) {
        let args = parser_args(call.arguments(), call.block());
        let mut attrs: Vec<Vec<u8>> = args.iter().map(|a| self.attribute(a)).collect();
        attrs.sort();
        let mut key = self.sources.last().cloned().unwrap_or_default();
        for a in attrs {
            key.extend_from_slice(&a);
        }
        // `node.arguments.map(&:source).join(', ')`
        let quotes: Vec<Quote> = args
            .iter()
            .map(|a| {
                let l = a.location();
                self.file.source.quote(l.start() as usize, l.end() as usize)
            })
            .collect();
        let name = Quote {
            text: quotes
                .iter()
                .map(|q| q.text.as_str())
                .collect::<Vec<_>>()
                .join(", "),
            binary: quotes.iter().any(|q| q.binary),
        };

        let src = self.file.source;
        let idx = src.line_index();
        let (begin, end) = send_range(call);
        let col = column(src, begin);
        let last_col = column(src, end);
        // `source_range(buffer, first_line, column...last_column)`.
        let len = last_col.saturating_sub(col);
        let end = super::util::byte_at_char(src, idx.char_offset(begin) + len);
        self.groups.push(Group {
            key,
            begin,
            end,
            line: idx.line_of(begin) + 1,
            name,
        });
    }

    /// `group_attributes` for one argument.
    fn attribute(&self, node: &Node<'_>) -> Vec<u8> {
        let elements = if let Some(h) = node.as_hash_node() {
            Some(h.elements())
        } else {
            node.as_keyword_hash_node().map(|h| h.elements())
        };
        if let Some(elements) = elements {
            let mut pairs: Vec<&[u8]> = elements
                .iter()
                .filter(|e| e.as_assoc_node().is_some())
                .map(|e| self.src(&e))
                .collect();
            pairs.sort();
            return pairs.join(&b", "[..]);
        }
        self.value(node).unwrap_or_else(|| self.src(node).to_vec())
    }

    /// The `to_s` key of a heredoc `xstr`'s first `str` child, the line
    /// `chunk` of its `body`: the chunk's segments (split at line
    /// continuations) are unescaped one by one as a plain heredoc, and a
    /// `<<~` heredoc's are then dedented the way Parser's `Dedenter` does
    /// it, on the value with the continuations (`\\\n`) still in it. A
    /// segment that does not parse alone keys the chunk by its source.
    fn heredoc_first_str(
        &self,
        open: &[u8],
        body: (usize, usize),
        interpolations: &[(usize, usize)],
        chunk: (usize, usize),
    ) -> Vec<u8> {
        let raw = self.scan();
        let squiggly = open.starts_with(b"<<~");
        let mut segments = vec![];
        for (b, e) in continued_segments(raw, chunk.0, chunk.1) {
            let Some(v) = unescape_heredoc(&self.text(b, e)) else {
                return [&b"\0"[..], &crlf_to_lf(&self.text(chunk.0, chunk.1))].concat();
            };
            segments.push(v);
        }
        let v = match squiggly
            .then(|| dedent_level(raw, body.0, body.1, interpolations))
            .flatten()
        {
            Some(level) => dedent(&segments.join(&b"\\\n"[..]), level),
            None => segments.concat(),
        };
        format!("(str {})", ruby_inspect(&v)).into_bytes()
    }

    /// The value of the first line of a literal's content `begin..end` (the
    /// first `str` child Parser makes of it), in a literal delimited by
    /// `open`/`close`. Escapes are read by parsing that line alone as such a
    /// literal; `None` when that does not parse.
    fn first_line_value(
        &self,
        begin: usize,
        end: usize,
        open: &[u8],
        close: &[u8],
    ) -> Option<Vec<u8>> {
        let (s, e) = *line_chunks(self.scan(), begin, end, true).first()?;
        // Parsed even without escapes: the value has Parser's CRLF to LF.
        let text = self.text(s, e);
        let lit = [open, &text, close].concat();
        match literal_value(&lit) {
            Some(v) => Some(v),
            // Without escapes the line is its value (a lone `(` in `%x(`).
            None if !text.contains(&b'\\') => Some(crlf_to_lf(&text)),
            None => None,
        }
    }

    /// Whether Parser reads this source transcoded to UTF-8 (neither UTF-8
    /// nor binary): a literal non-ASCII character changes bytes, a byte
    /// from an escape does not.
    fn transcoded(&self) -> bool {
        let enc = self.file.source.encoding();
        !enc.is_binary() && !enc.name.eq_ignore_ascii_case("UTF-8")
    }

    /// Source `begin..end` as Parser's UTF-8 buffer holds it (CRLF kept).
    fn text(&self, begin: usize, end: usize) -> Vec<u8> {
        let raw = &self.file.source.raw[begin..end];
        if self.transcoded() && !raw.is_ascii() {
            return self.file.source.decode_bytes(raw).into_owned().into_bytes();
        }
        raw.to_vec()
    }

    /// A literal's Parser value: Prism's `unescaped` unless the source is
    /// transcoded and it is not ASCII, then the value of the literal's
    /// source as Parser's buffer holds it, re-parsed alone (`snippet`).
    fn literal(
        &self,
        unescaped: &[u8],
        snippet: impl FnOnce() -> Option<Vec<u8>>,
    ) -> Option<Vec<u8>> {
        if !self.transcoded() || unescaped.is_ascii() {
            return Some(unescaped.to_vec());
        }
        literal_value(&snippet()?)
    }

    /// For a `<<~` heredoc with interpolation in a transcoded source, with a
    /// non-ASCII string part: its string parts' values, from the heredoc's
    /// source as Parser's buffer holds it, re-parsed alone (Prism dedents
    /// as Parser does). `None` when not needed (Prism's values are
    /// Parser's) or when the re-read does not line up.
    fn squiggly_parts(&self, n: &ruby_prism::InterpolatedStringNode<'_>) -> Option<Vec<Vec<u8>>> {
        let open = n.opening_loc()?;
        if !open.as_slice().starts_with(b"<<~")
            || !self.transcoded()
            || n.parts()
                .iter()
                .all(|p| p.as_string_node().is_none_or(|s| s.unescaped().is_ascii()))
        {
            return None;
        }
        let raw = self.scan();
        let first = n.parts().iter().next()?.location().start() as usize;
        let body = raw[..first]
            .iter()
            .rposition(|b| *b == b'\n')
            .map_or(0, |i| i + 1);
        let close = n.closing_loc()?;
        let (cs, ce) = (close.start() as usize, close.end() as usize);
        let lit = [
            self.text(open.start() as usize, open.end() as usize),
            b"\n".to_vec(),
            self.text(body, cs),
            self.text(cs, ce),
        ]
        .concat();
        let parsed = ruby_prism::parse(&lit);
        if parsed.errors().count() > 0 {
            return None;
        }
        let stmts = parsed.node().as_program_node()?.statements();
        let again = stmts.body().iter().next()?.as_interpolated_string_node()?;
        let kinds = |l: ruby_prism::NodeList<'_>| -> Vec<bool> {
            l.iter().map(|p| p.as_string_node().is_some()).collect()
        };
        if kinds(again.parts()) != kinds(n.parts()) {
            return None;
        }
        Some(
            again
                .parts()
                .iter()
                .filter_map(|p| p.as_string_node().map(|s| s.unescaped().to_vec()))
                .collect(),
        )
    }

    /// The source of a string literal (a heredoc's opening, body and
    /// closing) as Parser's buffer holds it; `None` for a string part.
    fn string_snippet(&self, n: &ruby_prism::StringNode<'_>) -> Option<Vec<u8>> {
        let open = n.opening_loc()?;
        if open.as_slice().starts_with(b"<<") {
            let (c, close) = (n.content_loc(), n.closing_loc()?);
            let at = |l: ruby_prism::Location<'_>| self.text(l.start() as usize, l.end() as usize);
            return Some([at(open), b"\n".to_vec(), at(c), at(close)].concat());
        }
        let l = n.location();
        Some(self.text(l.start() as usize, l.end() as usize))
    }

    /// `to_s` of an interpolated `xstr`'s first child: its first line's
    /// `str`, an interpolated variable, or the `begin` of an interpolation.
    /// A first line that does not parse alone is keyed by its source, and
    /// an interpolation [`Walker::sexp`] cannot render by its Parser node
    /// equality serialization (`ParserEq`), each after a NUL no rendered
    /// key holds.
    fn interpolated_xstr_first_child(
        &self,
        n: &ruby_prism::InterpolatedXStringNode<'_>,
    ) -> Option<Vec<u8>> {
        let fallback = |b: usize, e: usize| {
            let mut k = b"\0".to_vec();
            k.extend_from_slice(&crlf_to_lf(&self.text(b, e)));
            Some(k)
        };
        let open = n.opening_loc().as_slice();
        let mut parts = n.parts().iter().peekable();
        if open.starts_with(b"<<") {
            let parts_list: Vec<Node<'_>> = n.parts().iter().collect();
            let body = (
                parts_list.first()?.location().start() as usize,
                parts_list.last()?.location().end() as usize,
            );
            // Parser's first `str` is the first line (with its
            // continuations) of the string parts before the first
            // interpolation, which Prism may split further.
            let strings: Vec<_> = parts_list
                .iter()
                .map_while(|p| p.as_string_node())
                .collect();
            if !strings.is_empty() {
                // Up to the interpolation: Prism's string parts can leave
                // out the indentation before it.
                let e = match parts_list.get(strings.len()) {
                    Some(p) => p.location().start() as usize,
                    None => body.1,
                };
                let (cb, ce) = *line_chunks(self.scan(), body.0, e, true).first()?;
                let interpolations: Vec<(usize, usize)> = parts_list
                    .iter()
                    .filter(|p| p.as_string_node().is_none())
                    .map(|p| (p.location().start() as usize, p.location().end() as usize))
                    .collect();
                let key = self.heredoc_first_str(open, body, &interpolations, (cb, ce));
                // `<<~`: a string before an interpolation that dedents to
                // nothing is dropped, and the interpolation comes first.
                if key != b"(str \"\")" || ce < e || strings.len() == parts_list.len() {
                    return Some(key);
                }
                for _ in 0..strings.len() {
                    parts.next();
                }
            }
        }
        let part = parts.next()?;
        if let Some(s) = part.as_string_node() {
            let l = s.location();
            let (b, e) = (l.start() as usize, l.end() as usize);
            let Some(line) =
                self.first_line_value(b, e, n.opening_loc().as_slice(), n.closing_loc().as_slice())
            else {
                let (cb, ce) = *line_chunks(self.scan(), b, e, true).first()?;
                return fallback(cb, ce);
            };
            return Some(format!("(str {})", ruby_inspect(&line)).into_bytes());
        }
        let enc = self.file.source.encoding();
        let eq = ParserEq {
            src: &self.file.source.raw,
            file_path: Some(self.path),
            fold_signed_numeric: self.fold_signed,
            stale_heredoc_hash: false,
            legacy_static_regexp: false,
            it_blocks: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
        };
        if let Some(v) = part.as_embedded_variable_node() {
            let var = v.variable();
            if self.cfg.embedded_back_ref_gvar
                && let Some(b) = var.as_back_reference_read_node()
            {
                let s = std::str::from_utf8(b.name().as_slice()).ok()?;
                return Some(format!("(gvar :{s})").into_bytes());
            }
            return Some(match self.sexp(&var, 0) {
                Some(r) => r.into_bytes(),
                None => [&b"\0"[..], &eq.sexp(&var)].concat(),
            });
        }
        let e = part.as_embedded_statements_node()?;
        let body = e.statements().map(|s| s.body());
        if let Some(r) = self.begin_sexp(body, 0) {
            return Some(r.into_bytes());
        }
        let mut k = b"\0(begin".to_vec();
        for st in e.statements().iter().flat_map(|s| s.body().iter()) {
            k.push(b' ');
            k.extend_from_slice(&eq.sexp(&st));
        }
        k.push(b')');
        Some(k)
    }

    /// Whether literal content `begin..end` is one Parser string token.
    fn one_line(&self, begin: usize, end: usize, interpolating: bool) -> bool {
        line_chunks(self.scan(), begin, end, interpolating).len() == 1
    }

    /// Parser's `(begin ...)` of statements, at `indent`.
    fn begin_sexp(&self, body: Option<ruby_prism::NodeList<'_>>, indent: usize) -> Option<String> {
        let mut out = format!("{}(begin", "  ".repeat(indent));
        for st in body.iter().flat_map(|b| b.iter()) {
            out.push('\n');
            out.push_str(&self.sexp(&st, indent + 1)?);
        }
        out.push(')');
        Some(out)
    }

    /// A body as Parser makes it: `nil` when empty, the node alone, or a
    /// `begin` of several (`Err` for the atom `nil`).
    fn body_sexp(&self, body: Option<Node<'_>>, indent: usize) -> Option<Result<String, ()>> {
        let Some(body) = body else {
            return Some(Err(()));
        };
        let Some(stmts) = body.as_statements_node() else {
            return self.sexp(&body, indent).map(Ok);
        };
        let list = stmts.body();
        match list.iter().count() {
            0 => Some(Err(())),
            1 => self.sexp(&list.iter().next()?, indent).map(Ok),
            _ => self.begin_sexp(Some(list), indent).map(Ok),
        }
    }

    /// Parser's `to_s` (`to_sexp(indent)`) of a node, for variables,
    /// constants, sends without block arguments or splats, blocks without
    /// parameters, `if`, `and`/`or`, parentheses, keyword literals,
    /// integers, floats, single-line strings, interpolated strings, symbols,
    /// arrays and braced hashes; `None` for anything else.
    fn sexp(&self, node: &Node<'_>, indent: usize) -> Option<String> {
        let ind = "  ".repeat(indent);
        let atom = |ty: &str, a: String| Some(format!("{ind}({ty} {a})"));
        let leaf = |ty: &str| Some(format!("{ind}({ty})"));
        let with = |ty: &str, items: Vec<Option<Result<String, String>>>| {
            let mut out = format!("{ind}({ty}");
            for it in items {
                match it? {
                    Ok(child) => {
                        out.push('\n');
                        out.push_str(&child);
                    }
                    Err(a) => {
                        out.push(' ');
                        out.push_str(&a);
                    }
                }
            }
            out.push(')');
            Some(out)
        };
        let child = |n: &Node<'_>| Some(Ok(self.sexp(n, indent + 1)?));
        let nil_or = |r: Option<Result<String, ()>>| Some(r?.map_err(|()| "nil".to_string()));
        if let Some(n) = node.as_local_variable_read_node() {
            let name = n.name().as_slice();
            if name.first() == Some(&b'_') && name.get(1).is_some_and(u8::is_ascii_digit) {
                return None;
            }
            return atom("lvar", sym_inspect(name)?);
        }
        if let Some(n) = node.as_instance_variable_read_node() {
            return atom("ivar", sym_inspect(n.name().as_slice())?);
        }
        if let Some(n) = node.as_class_variable_read_node() {
            return atom("cvar", sym_inspect(n.name().as_slice())?);
        }
        if let Some(n) = node.as_global_variable_read_node() {
            return atom("gvar", sym_inspect(n.name().as_slice())?);
        }
        if let Some(n) = node.as_back_reference_read_node() {
            let s = std::str::from_utf8(n.name().as_slice()).ok()?;
            return atom("back-ref", format!(":{s}"));
        }
        if let Some(n) = node.as_numbered_reference_read_node() {
            return atom("nth-ref", n.number().to_string());
        }
        if let Some(n) = node.as_constant_read_node() {
            return with(
                "const",
                vec![
                    Some(Err("nil".into())),
                    Some(Err(sym_inspect(n.name().as_slice())?)),
                ],
            );
        }
        if let Some(n) = node.as_constant_path_node() {
            let scope = match n.parent() {
                Some(p) => child(&p),
                None => Some(Ok(format!("{}  (cbase)", ind))),
            };
            let name = sym_inspect(n.name()?.as_slice())?;
            return with("const", vec![scope, Some(Err(name))]);
        }
        if let Some(c) = node.as_call_node() {
            let name = c.name().as_slice();
            if self.fold_signed
                && let Some(num) = signed_numeric(&c)
            {
                let (ty, v) = numeric_sexp(&num, name == b"-@")?;
                return atom(ty, v);
            }
            let mut items = vec![match c.receiver() {
                Some(r) => child(&r),
                None => Some(Err("nil".into())),
            }];
            items.push(Some(Err(sym_inspect(name)?)));
            for a in c.arguments().iter().flat_map(|a| a.arguments().iter()) {
                if a.as_splat_node().is_some() || a.as_forwarding_arguments_node().is_some() {
                    return None;
                }
                items.push(child(&a));
            }
            let ty = if c.is_safe_navigation() {
                "csend"
            } else {
                "send"
            };
            let Some(block) = c.block() else {
                return with(ty, items);
            };
            let b = block.as_block_node()?;
            if b.parameters().is_some() {
                return None;
            }
            let send = with(ty, items)?;
            let send = format!("  {}", send.replace('\n', "\n  "));
            let body = self.body_sexp(b.body(), indent + 1);
            return with(
                "block",
                vec![
                    Some(Ok(send)),
                    Some(Ok(format!("{ind}  (args)"))),
                    nil_or(body),
                ],
            );
        }
        if let Some(n) = node.as_if_node() {
            if n.if_keyword_loc().is_none() && !n.location().as_slice().contains(&b'?') {
                return None;
            }
            let then = self.body_sexp(n.statements().map(|s| s.as_node()), indent + 1);
            let els = match n.subsequent() {
                None => Some(Err(())),
                Some(s) => match s.as_else_node() {
                    Some(e) => self.body_sexp(e.statements().map(|s| s.as_node()), indent + 1),
                    None => self.sexp(&s, indent + 1).map(Ok),
                },
            };
            return with("if", vec![child(&n.predicate()), nil_or(then), nil_or(els)]);
        }
        if let Some(n) = node.as_unless_node() {
            let then = self.body_sexp(n.statements().map(|s| s.as_node()), indent + 1);
            let els = match n.else_clause() {
                None => Some(Err(())),
                Some(e) => self.body_sexp(e.statements().map(|s| s.as_node()), indent + 1),
            };
            return with("if", vec![child(&n.predicate()), nil_or(els), nil_or(then)]);
        }
        if let Some(n) = node.as_and_node() {
            return with("and", vec![child(&n.left()), child(&n.right())]);
        }
        if let Some(n) = node.as_or_node() {
            return with("or", vec![child(&n.left()), child(&n.right())]);
        }
        if let Some(n) = node.as_parentheses_node() {
            let body = match n.body() {
                None => None,
                Some(b) => match b.as_statements_node() {
                    Some(s) => Some(s.body()),
                    None => return with("begin", vec![child(&b)]),
                },
            };
            return self.begin_sexp(body, indent);
        }
        if node.as_self_node().is_some() {
            return leaf("self");
        }
        if node.as_nil_node().is_some() {
            return leaf("nil");
        }
        if node.as_true_node().is_some() {
            return leaf("true");
        }
        if node.as_false_node().is_some() {
            return leaf("false");
        }
        if let Some((ty, v)) = numeric_sexp(node, false) {
            return atom(ty, v);
        }
        if node.as_source_file_node().is_some() {
            return atom("str", str_inspect(self.path)?);
        }
        if let Some(n) = node.as_string_node() {
            // Parser's `str` holds one source line (a heredoc's body);
            // more make a `dstr`.
            let c = n.content_loc();
            let interp = interpolating(n.opening_loc().map(|o| o.as_slice()));
            if !self.one_line(c.start() as usize, c.end() as usize, interp) {
                // A `dstr` of each line's value, read by parsing the line
                // alone in the literal's delimiters.
                let (open, close) = (n.opening_loc()?, n.closing_loc()?);
                if open.as_slice().starts_with(b"<<") {
                    return None;
                }
                let mut items = vec![];
                for (b, e) in line_chunks(self.scan(), c.start() as usize, c.end() as usize, interp)
                {
                    let text = self.text(b, e);
                    let lit = [open.as_slice(), &text, close.as_slice()].concat();
                    let v = match literal_value(&lit) {
                        Some(v) => v,
                        None if !text.contains(&b'\\') => crlf_to_lf(&text),
                        None => return None,
                    };
                    items.push(Some(Ok(format!("{ind}  (str {})", str_inspect(&v)?))));
                }
                return with("dstr", items);
            }
            let v = self.literal(n.unescaped(), || self.string_snippet(&n))?;
            return atom("str", str_inspect(&v)?);
        }
        if let Some(n) = node.as_symbol_node() {
            return atom("sym", sym_inspect(n.unescaped())?);
        }
        if let Some(n) = node.as_interpolated_string_node() {
            // An adjacent literal (`"a" "b#{c}"`) has no opening; a string
            // part spanning lines is several `str`s.
            if n.opening_loc().is_none()
                || n.parts().iter().any(|p| {
                    p.as_string_node().is_some_and(|s| {
                        let l = s.location();
                        s.opening_loc().is_some()
                            || !self.one_line(l.start() as usize, l.end() as usize, true)
                    })
                })
            {
                return None;
            }
            let mut items = vec![];
            for p in n.parts().iter() {
                items.push(if let Some(e) = p.as_embedded_statements_node() {
                    self.begin_sexp(e.statements().map(|s| s.body()), indent + 1)
                        .map(Ok)
                } else if let Some(v) = p.as_embedded_variable_node() {
                    child(&v.variable())
                } else {
                    child(&p)
                });
            }
            return with("dstr", items);
        }
        if let Some(n) = node.as_array_node() {
            let mut items = vec![];
            for e in n.elements().iter() {
                if e.as_splat_node().is_some() {
                    return None;
                }
                items.push(child(&e));
            }
            return with("array", items);
        }
        let hash_elements = match node.as_hash_node() {
            Some(h) => Some(h.elements()),
            None => node.as_keyword_hash_node().map(|h| h.elements()),
        };
        if let Some(elements) = hash_elements {
            let mut items = vec![];
            for e in elements.iter() {
                let a = e.as_assoc_node()?;
                if a.value().as_implicit_node().is_some() {
                    return None;
                }
                items.push(child(&e));
            }
            return with("hash", items);
        }
        if let Some(a) = node.as_assoc_node() {
            return with("pair", vec![child(&a.key()), child(&a.value())]);
        }
        None
    }

    /// `node.value.to_s` for nodes that respond to `value`.
    fn value(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        // Values as Parser's UTF-8 buffer holds them.
        let decoded = |v: &[u8], forced: bool| utf8_bytes(self.file.source, v, forced);
        if let Some(n) = node.as_string_node() {
            let forced = n.is_forced_utf8_encoding();
            return Some(
                self.literal(n.unescaped(), || self.string_snippet(&n))
                    .unwrap_or_else(|| decoded(n.unescaped(), forced)),
            );
        }
        if let Some(n) = node.as_symbol_node() {
            let l = n.location();
            let snippet = || Some(self.text(l.start() as usize, l.end() as usize));
            return Some(
                self.literal(n.unescaped(), snippet)
                    .unwrap_or_else(|| decoded(n.unescaped(), n.is_forced_utf8_encoding())),
            );
        }
        if let Some(n) = node.as_interpolated_string_node() {
            let mut out = vec![];
            let open = n.opening_loc().map(|o| o.as_slice());
            let close = n.closing_loc().map(|o| o.as_slice());
            let squiggly = self.squiggly_parts(&n);
            let mut string_index = 0;
            for p in n.parts().iter() {
                // A string part is re-read in the parent's delimiters (a
                // heredoc's as a plain heredoc; a `<<~` heredoc's from the
                // whole heredoc re-read, for the dedent).
                if let Some(s) = p.as_string_node()
                    && s.opening_loc().is_none()
                {
                    let l = s.location();
                    let text = || self.text(l.start() as usize, l.end() as usize);
                    string_index += 1;
                    let v = match (open, close) {
                        (Some(o), _) if o.starts_with(b"<<~") => squiggly
                            .as_ref()
                            .and_then(|values| values.get(string_index - 1).cloned()),
                        (Some(o), _) if o.starts_with(b"<<") => {
                            if self.transcoded() && !s.unescaped().is_ascii() {
                                unescape_heredoc(&text())
                            } else {
                                Some(s.unescaped().to_vec())
                            }
                        }
                        (Some(o), Some(c)) => {
                            self.literal(s.unescaped(), || Some([o, &text(), c].concat()))
                        }
                        _ => None,
                    };
                    let forced = s.is_forced_utf8_encoding();
                    out.extend_from_slice(&v.unwrap_or_else(|| decoded(s.unescaped(), forced)));
                    continue;
                }
                match self.value(&p) {
                    Some(v) => out.extend_from_slice(&v),
                    None => {
                        let p = p.as_embedded_variable_node().map_or(p, |v| v.variable());
                        out.extend_from_slice(self.src(&p));
                    }
                }
            }
            return Some(out);
        }
        if let Some(n) = node.as_x_string_node() {
            let open = n.opening_loc();
            if open.as_slice().starts_with(b"<<") {
                let c = n.content_loc();
                let (b, e) = (c.start() as usize, c.end() as usize);
                if b == e {
                    return Some(vec![]);
                }
                let (cb, ce) = *line_chunks(self.scan(), b, e, true).first()?;
                return Some(self.heredoc_first_str(open.as_slice(), (b, e), &[], (cb, ce)));
            }
            let l = n.location();
            let snippet = || Some(self.text(l.start() as usize, l.end() as usize));
            let v = &self
                .literal(n.unescaped(), snippet)
                .unwrap_or_else(|| decoded(n.unescaped(), n.is_forced_utf8_encoding()))[..];
            let single_line = !n.location().as_slice().contains(&b'\n');
            if v.is_empty() {
                return Some(vec![]);
            }
            if single_line {
                return Some(format!("(str {})", ruby_inspect(v)).into_bytes());
            }
            let c = n.content_loc();
            let (open, close) = (n.opening_loc(), n.closing_loc());
            let line = self.first_line_value(
                c.start() as usize,
                c.end() as usize,
                open.as_slice(),
                close.as_slice(),
            )?;
            return Some(format!("(str {})", ruby_inspect(&line)).into_bytes());
        }
        if let Some(n) = node.as_interpolated_x_string_node() {
            return self.interpolated_xstr_first_child(&n);
        }
        if node.as_source_file_node().is_some() {
            return Some(self.path.to_vec());
        }
        if node.as_source_line_node().is_some() {
            let line = self
                .file
                .source
                .line_index()
                .line_of(node.location().start() as usize)
                + 1;
            return Some(line.to_string().into_bytes());
        }
        if let Some(c) = node.as_call_node()
            && self.fold_signed
            && let Some(num) = signed_numeric(&c)
        {
            return numeric(&num, c.name().as_slice() == b"-@").map(String::into_bytes);
        }
        numeric(node, false).map(String::into_bytes)
    }
}

/// Ruby's `to_s` of a numeric literal's value, negated if `neg`.
fn numeric(node: &Node<'_>, neg: bool) -> Option<String> {
    if let Some(n) = node.as_integer_node() {
        return Some(int_to_s(&n.value(), neg));
    }
    if let Some(n) = node.as_float_node() {
        return Some(float_to_s(if neg { -n.value() } else { n.value() }));
    }
    if let Some(n) = node.as_rational_node() {
        return Some(format!(
            "{}/{}",
            int_to_s(&n.numerator(), neg),
            int_to_s(&n.denominator(), false)
        ));
    }
    if let Some(n) = node.as_imaginary_node() {
        // `Complex(0, imag).to_s`.
        let imag = numeric(&n.numeric(), neg)?;
        let (sign, abs) = match imag.strip_prefix('-') {
            Some(a) => ('-', a.to_string()),
            None => ('+', imag),
        };
        let star = if abs == "Infinity" || abs == "NaN" {
            "*"
        } else {
            ""
        };
        return Some(format!("0{sign}{abs}{star}i"));
    }
    None
}

/// The value of a lone string, symbol or command literal's source; `None` if it
/// does not parse as one.
fn literal_value(lit: &[u8]) -> Option<Vec<u8>> {
    let parsed = ruby_prism::parse(lit);
    if parsed.errors().count() > 0 {
        return None;
    }
    let stmts = parsed.node().as_program_node()?.statements();
    let mut body = stmts.body().iter();
    let first = body.next()?;
    if body.next().is_some() {
        return None;
    }
    if let Some(x) = first.as_x_string_node() {
        return Some(x.unescaped().to_vec());
    }
    if let Some(x) = first.as_symbol_node() {
        return Some(x.unescaped().to_vec());
    }
    Some(first.as_string_node()?.unescaped().to_vec())
}

/// Source text as Parser's buffer holds it, with CRLF as LF.
fn crlf_to_lf(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut i = 0;
    while i < text.len() {
        if text[i] == b'\r' && text.get(i + 1) == Some(&b'\n') {
            i += 1;
            continue;
        }
        out.push(text[i]);
        i += 1;
    }
    out
}

/// The pieces of `begin..end` between line continuations (a newline or
/// CRLF after an odd number of backslashes), without them.
fn continued_segments(src: &[u8], begin: usize, end: usize) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut start = begin;
    for i in begin..end {
        if src[i] != b'\n' {
            continue;
        }
        // Parser sees `\r\n` as `\n`.
        let j = if i > start && src[i - 1] == b'\r' {
            i - 1
        } else {
            i
        };
        let slashes = src[start..j]
            .iter()
            .rev()
            .take_while(|b| **b == b'\\')
            .count();
        if slashes % 2 == 1 {
            out.push((start, j - 1));
            start = i + 1;
        }
    }
    out.push((start, end));
    out
}

/// The value of raw heredoc body text, read as a plain backtick heredoc's
/// (escapes, no dedent); `None` if it does not parse.
fn unescape_heredoc(text: &[u8]) -> Option<Vec<u8>> {
    const DELIM: &[u8] = b"RN_DUPLICATED_GROUP_EOS";
    let newline = text.ends_with(b"\n");
    let mut lit = b"<<`".to_vec();
    lit.extend_from_slice(DELIM);
    lit.extend_from_slice(b"`\n");
    lit.extend_from_slice(text);
    if !newline {
        // A sentinel keeps a final `\r` from pairing with the newline.
        lit.extend_from_slice(b"\x01\n");
    }
    lit.extend_from_slice(DELIM);
    lit.push(b'\n');
    let parsed = ruby_prism::parse(&lit);
    if parsed.errors().count() > 0 {
        return None;
    }
    let stmts = parsed.node().as_program_node()?.statements();
    let first = stmts.body().iter().next()?;
    let mut v = first.as_x_string_node()?.unescaped().to_vec();
    if !newline {
        v.truncate(v.len().checked_sub(2)?);
    }
    Some(v)
}

/// Parser's `<<~` indentation level of a heredoc body (`infer_indent_level`
/// on each line): the least indentation (a tab to the next multiple of 8)
/// of a line with a non-blank character; a line after a line continuation
/// or starting inside an interpolation (`begin..end` ranges of
/// `interpolations`) is not measured. `None` without such a line.
fn dedent_level(
    src: &[u8],
    begin: usize,
    end: usize,
    interpolations: &[(usize, usize)],
) -> Option<usize> {
    let mut level: Option<usize> = None;
    let mut continued = false;
    let mut line_start = begin;
    for line in src[begin..end].split_inclusive(|b| *b == b'\n') {
        let start = line_start;
        line_start += line.len();
        // A line that starts inside an interpolation is Ruby code, which
        // the lexer does not measure.
        let in_code = interpolations.iter().any(|&(b, e)| b < start && start < e);
        let measured = !continued && !in_code;
        let mut text = line.strip_suffix(b"\n").unwrap_or(line);
        // Parser sees `\r\n` as `\n`.
        let eol = match text.strip_suffix(b"\r") {
            Some(t) if line.ends_with(b"\n") => t,
            _ => text,
        };
        continued =
            line.ends_with(b"\n") && eol.iter().rev().take_while(|b| **b == b'\\').count() % 2 == 1;
        while let Some(t) = text.strip_suffix(b"\r") {
            text = t;
        }
        if !measured {
            continue;
        }
        let mut indent = 0;
        for &c in text {
            match c {
                b' ' => indent += 1,
                b'\t' => indent += 8 - indent % 8,
                _ => {
                    level = Some(level.map_or(indent, |l| l.min(indent)));
                    break;
                }
            }
        }
    }
    level
}

/// `Parser::Lexer::Dedenter#dedent` of a value at a line's beginning: each
/// piece between `\\\n`s (as Ruby's `split` gives them) loses up to
/// `level` columns of leading spaces and tabs, and the pieces are joined.
fn dedent(v: &[u8], level: usize) -> Vec<u8> {
    let sep = b"\\\n";
    let mut pieces: Vec<&[u8]> = vec![];
    let mut rest = v;
    while let Some(i) = rest.windows(2).position(|w| w == sep) {
        pieces.push(&rest[..i]);
        rest = &rest[i + 2..];
    }
    pieces.push(rest);
    while pieces.last().is_some_and(|p| p.is_empty()) {
        pieces.pop();
    }
    if pieces.len() == 1 {
        pieces = vec![v];
    }
    let mut out = vec![];
    for p in pieces {
        let mut left = level as isize;
        let mut remove = 0;
        for &c in p {
            if left <= 0 {
                break;
            }
            match c {
                b' ' => {
                    remove += 1;
                    left -= 1;
                }
                b'\t' => {
                    if 8 * (remove / 8 + 1) > level {
                        break;
                    }
                    remove += 1;
                    left -= 8;
                }
                _ => break,
            }
        }
        out.extend_from_slice(&p[remove..]);
    }
    out
}

/// Whether a string literal with this opening interpolates (reads
/// escapes such as a line continuation).
fn interpolating(opening: Option<&[u8]>) -> bool {
    let Some(o) = opening else {
        return true;
    };
    let o = o.strip_prefix(b"<<").map_or(o, |h| {
        h.strip_prefix(b"~").or(h.strip_prefix(b"-")).unwrap_or(h)
    });
    !(o.starts_with(b"'") || o.starts_with(b"%q") || o.starts_with(b"%w"))
}

/// A numeric literal's Parser type and `inspect`ed value, negated if `neg`.
fn numeric_sexp(node: &Node<'_>, neg: bool) -> Option<(&'static str, String)> {
    let v = numeric(node, neg)?;
    Some(if node.as_integer_node().is_some() {
        ("int", v)
    } else if node.as_float_node().is_some() {
        ("float", v)
    } else if node.as_rational_node().is_some() {
        ("rational", format!("({v})"))
    } else {
        ("complex", format!("({v})"))
    })
}

/// `Integer#to_s` of Prism's integer, negated if `negate`.
fn int_to_s(v: &ruby_prism::Integer<'_>, negate: bool) -> String {
    let (neg, digits) = v.to_u32_digits();
    let mut limbs: Vec<u32> = digits.to_vec();
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return "0".to_string();
    }
    // Repeated division by 10^9, least significant chunk first.
    let mut chunks = vec![];
    while !limbs.is_empty() {
        let mut rem: u64 = 0;
        for l in limbs.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*l);
            *l = (cur / 1_000_000_000) as u32;
            rem = cur % 1_000_000_000;
        }
        chunks.push(rem as u32);
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
    }
    let mut s = String::new();
    if neg != negate {
        s.push('-');
    }
    s.push_str(&chunks.last().unwrap().to_string());
    for c in chunks.iter().rev().skip(1) {
        s.push_str(&format!("{c:09}"));
    }
    s
}

/// `Float#to_s`.
fn float_to_s(f: f64) -> String {
    if f.is_nan() {
        return "NaN".to_string();
    }
    if f.is_infinite() {
        return if f < 0.0 { "-Infinity" } else { "Infinity" }.to_string();
    }
    let sign = if f.is_sign_negative() { "-" } else { "" };
    if f == 0.0 {
        return format!("{sign}0.0");
    }
    // Shortest round-trip digits and the decimal exponent.
    let e = format!("{:e}", f.abs());
    let (mant, exp) = e.split_once('e').expect("exponent");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let decpt: i64 = exp.parse::<i64>().expect("exponent") + 1;
    let n = digits.len() as i64;
    if decpt > 0 && decpt < 16 {
        if n <= decpt {
            format!("{sign}{digits}{}.0", "0".repeat((decpt - n) as usize))
        } else {
            let (a, b) = digits.split_at(decpt as usize);
            format!("{sign}{a}.{b}")
        }
    } else if decpt <= 0 && decpt > -4 {
        format!("{sign}0.{}{digits}", "0".repeat((-decpt) as usize))
    } else {
        let (a, b) = digits.split_at(1);
        let b = if b.is_empty() { "0" } else { b };
        let x = decpt - 1;
        let xs = if x < 0 { '-' } else { '+' };
        format!("{sign}{a}.{b}e{xs}{:02}", x.abs())
    }
}

/// `Symbol#inspect` of an identifier-like name (with an `@`, `@@` or `$`
/// sigil, or a `?`, `!` or `=` suffix) or an operator method name; `None`
/// for names Ruby would quote.
fn sym_inspect(b: &[u8]) -> Option<String> {
    const OPS: [&str; 30] = [
        "+", "-", "*", "/", "%", "**", "==", "!=", "===", "=~", "!~", "<", "<=", ">", ">=", "<=>",
        "<<", ">>", "&", "|", "^", "~", "!", "[]", "[]=", "+@", "-@", "`", "call", "=",
    ];
    let s = std::str::from_utf8(b).ok()?;
    if OPS.contains(&s) && s != "=" {
        return Some(format!(":{s}"));
    }
    let (sigil, rest) = if let Some(r) = s.strip_prefix("@@") {
        (true, r)
    } else if let Some(r) = s.strip_prefix(['@', '$']) {
        (true, r)
    } else {
        (false, s)
    };
    let ident = if sigil {
        rest
    } else {
        rest.strip_suffix(['?', '!', '=']).unwrap_or(rest)
    };
    let simple = !ident.is_empty()
        && !ident.starts_with(|c: char| c.is_ascii_digit())
        && ident.chars().all(|c| c == '_' || c.is_alphanumeric());
    simple.then(|| format!(":{s}"))
}

/// [`ruby_inspect`], as an `Option` for the renderer.
fn str_inspect(v: &[u8]) -> Option<String> {
    Some(ruby_inspect(v))
}

/// `String#inspect`-style rendering of a value, losslessly: valid UTF-8
/// characters as Ruby shows printable ones (other characters as they are,
/// which only matters for equality), invalid bytes as `\xHH`. Distinct
/// values never render alike.
fn ruby_inspect(v: &[u8]) -> String {
    let mut out = String::from("\"");
    for chunk in v.utf8_chunks() {
        let mut chars = chunk.valid().chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                '\x0c' => out.push_str("\\f"),
                '\x0b' => out.push_str("\\v"),
                '\x08' => out.push_str("\\b"),
                '\x07' => out.push_str("\\a"),
                '\x1b' => out.push_str("\\e"),
                '\x7f' => out.push_str("\\x7F"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04X}", c as u32)),
                c => out.push(c),
            }
        }
        // A `#` before an invalid byte stays as it is, like Ruby's.
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{b:02X}"));
        }
    }
    out.push('"');
    out
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.receiver().is_none() && node.name().as_slice() == b"group" {
            self.record(node);
        }
        match self.source_key(node) {
            Some(key) => {
                self.sources.push(key);
                ruby_prism::visit_call_node(self, node);
                self.sources.pop();
            }
            None => ruby_prism::visit_call_node(self, node),
        }
    }
}
