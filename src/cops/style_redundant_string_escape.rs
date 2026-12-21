//! `Style/RedundantStringEscape`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_str` on every Parser `str` and scans
//! its source (a heredoc `str`: its body) for `\\.`. Whether an escape is
//! allowed depends only on the literal that owns the `str`, so this port
//! works per literal and scans the content of every Prism `StringNode` part
//! with that literal's context:
//!
//! * Parser splits multi-line literals into a `dstr` of per-line `str`s;
//!   the parts defer to their `dstr` for quotes and delimiters, so the
//!   split changes nothing (the scan never pairs a `\` across a part
//!   boundary, since `.` does not match a newline).
//! * A heredoc is a `str` (`node.heredoc?`, so an escaped space is allowed)
//!   only when its body is one Parser line (a `\`-newline continuation
//!   joins lines) without interpolation; otherwise its `str` parts are
//!   not `heredoc?` and `\ ` is reported (upstream quirk). Prism may split a
//!   heredoc Parser keeps whole, so this is decided from the source.
//! * `str` children of `regexp`/`xstr` are skipped; `str` children of a
//!   `dsym`, or of a `dstr` without `loc.begin` (adjacent literals), make
//!   `delimiter?` true for every character, so nothing is reported there.
//! * `'`, `%q`, `%w`, quoted heredocs and any literal whose opening ends or
//!   closing starts with `'` (`%Q'...'`, `%W'...'`) report nothing
//!   (`single_quoted?` is `delimiter?(node, "'")`).
//! * The 3-/4-/5-character windows `allowed_escape?` looks at may reach
//!   past the literal; they are read from the whole buffer, as upstream's
//!   `resize`/`adjust` do.
//!
//! Offsets are worked out in Parser's buffer (UTF-8, CRLF as LF) and mapped
//! back to raw bytes.

use super::nodes::{Id, Kind, NodeIndex};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArrayNode, InterpolatedStringNode, NodeList, StringNode};

pub const COP_NAME: &str = "Style/RedundantStringEscape";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantStringEscape),
    status: super::Status::Verified,
    notes: "0 diffs (offenses, -a/-A) on spec corpus and full repo corpus (src and default variants); hand-written edge cases (adjacent/multi-line/percent/heredoc/dsym/regexp/xstr/%w/%W/%I literals, nested interpolation, Unicode, CRLF, ISO-8859-1, binary-encoded non-ASCII escapes in default and JSON formatters) match upstream at Ruby 2.7 and 3.4 targets.",
};

pub struct RedundantStringEscape;

impl super::NativeCop for RedundantStringEscape {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        let owned = file.source.buffer_source();
        let (buf, map): (&[u8], Option<&[u32]>) = match &owned {
            Some((b, m)) => (b, Some(m)),
            None => (raw, None),
        };
        let mut v = Checker {
            raw,
            buf,
            map,
            binary: file.source.encoding().is_binary(),
            offenses: vec![],
        };
        // Every scan is of a `StringNode`, in walk order; its owner decides
        // the context.
        let nodes = file.nodes();
        let mut cache = None;
        for (id, n) in nodes.of(Kind::StringNode) {
            let s = n.as_string_node().expect("a StringNode");
            match v.owner_ctx(nodes, id, &s, &mut cache) {
                Err(()) => v.standalone(&s),
                Ok(Some(ctx)) => {
                    let c = s.content_loc();
                    v.scan(c.start() as usize, c.end() as usize, ctx);
                }
                Ok(None) => {}
            }
        }
        v.offenses
    }
}

/// What the literal owning a `str` allows.
#[derive(Clone, Copy)]
struct Ctx {
    /// `[loc.begin.source[-1], loc.end.source[0]]` of the delimiting node;
    /// `None` for heredocs (`delimiter?` is false there).
    delims: Option<(u8, u8)>,
    /// `\ ` is allowed: a `%W` element, or a heredoc that is a Parser `str`.
    space_ok: bool,
}

struct Checker<'a> {
    raw: &'a [u8],
    /// Parser's buffer source.
    buf: &'a [u8],
    /// Raw offset of every buffer byte (plus the end), when `buf` is not `raw`.
    map: Option<&'a [u32]>,
    binary: bool,
    offenses: Vec<Offense>,
}

/// The delimiters of a literal, or `None` when one is `'` (the literal is
/// then `single_quoted?` and nothing in it is reported).
fn delims(open: &[u8], close: &[u8]) -> Option<(u8, u8)> {
    let (&o, &c) = (open.last()?, close.first()?);
    if o == b'\'' || c == b'\'' {
        return None;
    }
    Some((o, c))
}

/// Whether a heredoc's body (`begin..end`, no interpolation) is one Parser
/// `str`: one line, with `\`-newline continuations joining lines.
fn single_line_body(src: &[u8], begin: usize, end: usize) -> bool {
    super::style_string_literals::line_chunks(src, begin, end, true).len() == 1
}

impl<'a> Checker<'a> {
    fn to_buf(&self, raw: usize) -> usize {
        match self.map {
            None => raw,
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
        }
    }

    fn to_raw(&self, buf: usize) -> usize {
        match self.map {
            None => buf,
            Some(m) => m[buf] as usize,
        }
    }

    /// The character at buffer offset `i` and its length in bytes.
    fn char_at(&self, i: usize) -> (char, usize) {
        let b = self.buf[i];
        if b < 0x80 {
            return (b as char, 1);
        }
        if self.binary {
            return ('\u{FFFD}', 1);
        }
        let len = match b {
            0xC0..=0xDF => 2,
            0xE0..=0xEF => 3,
            0xF0..=0xF7 => 4,
            _ => 1,
        };
        let end = (i + len).min(self.buf.len());
        match std::str::from_utf8(&self.buf[i..end]) {
            Ok(s) => (s.chars().next().unwrap_or('\u{FFFD}'), end - i),
            Err(_) => ('\u{FFFD}', 1),
        }
    }

    fn char_after(&self, i: usize) -> Option<(char, usize)> {
        (i < self.buf.len()).then(|| self.char_at(i))
    }

    /// `each_match_range(range, /(\\.)/)` over the raw range `begin..end`.
    fn scan(&mut self, begin: usize, end: usize, ctx: Ctx) {
        let (b, e) = (self.to_buf(begin), self.to_buf(end));
        let mut i = b;
        while i < e {
            let (c, len) = self.char_at(i);
            if c == '\\' && i + len < e {
                let j = i + len;
                let (c2, l2) = self.char_at(j);
                if c2 != '\n' {
                    if !self.allowed_escape(i, c2, j + l2, ctx) {
                        self.add(i, j + l2, c2);
                    }
                    i = j + l2;
                    continue;
                }
            }
            i += len;
        }
    }

    /// `allowed_escape?` for the escape of `c` at buffer offset `pos`, the
    /// character after it starting at `next`.
    fn allowed_escape(&self, pos: usize, c: char, next: usize, ctx: Ctx) -> bool {
        let alnum = if self.binary {
            c.is_ascii_alphanumeric()
        } else {
            crate::unicode::is_alnum(c)
        };
        if c == '\\' || alnum {
            return true;
        }
        if c == ' ' && ctx.space_ok {
            return true;
        }
        // disabling_interpolation?
        let n2 = self.char_after(next);
        if c == '#' && matches!(n2, Some(('{' | '$' | '@', _))) {
            return true;
        }
        if matches!(c, '{' | '$' | '@')
            && pos >= 2
            && self.buf[pos - 1] == b'#'
            && self.buf[pos - 2] != b'\\'
        {
            return true;
        }
        if c == '#'
            && n2.is_some_and(|(n, l)| {
                n == '\\' && matches!(self.char_after(next + l), Some(('{', _)))
            })
        {
            return true;
        }
        // delimiter?
        ctx.delims
            .is_some_and(|(o, cl)| c == o as char || c == cl as char)
    }

    fn add(&mut self, b: usize, e: usize, c: char) {
        let (begin, end) = (self.to_raw(b), self.to_raw(e));
        let bs_end = self.to_raw(b + 1);
        // `format(MSG, char: range.source[-1])`: in a binary source a
        // non-ASCII character is one raw byte, and `format` of a binary
        // string returns one flagged 7-bit (see `src/rstring.rs`).
        let (ch, message_state) = if self.binary && self.buf[b + 1] >= 0x80 {
            (
                crate::rstring::spell(&self.buf[b + 1..e]),
                Some(crate::rstring::State::FORMATTED_BINARY),
            )
        } else {
            (c.to_string(), None)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Redundant escape of {ch} inside string literal."),
            message_state,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end: bs_end,
                replacement: Vec::new(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    /// A `StringNode` that is a literal of its own (not a part).
    fn standalone(&mut self, node: &StringNode<'_>) {
        let Some(open) = node.opening_loc() else {
            return;
        };
        let open = open.as_slice();
        if open.starts_with(b"?") {
            return;
        }
        let content = node.content_loc();
        let (cb, ce) = (content.start() as usize, content.end() as usize);
        if open.starts_with(b"<<") {
            if open.ends_with(b"'") {
                return;
            }
            let ctx = Ctx {
                delims: None,
                space_ok: single_line_body(self.raw, cb, ce),
            };
            self.scan(cb, ce, ctx);
            return;
        }
        if open.starts_with(b"%q") {
            return;
        }
        let close = node.closing_loc().map_or(&[][..], |c| c.as_slice());
        let Some(d) = delims(open, close) else {
            return;
        };
        let loc = node.location();
        let ctx = Ctx {
            delims: Some(d),
            space_ok: false,
        };
        self.scan(loc.start() as usize, loc.end() as usize, ctx);
    }

    /// The context an `InterpolatedStringNode` gives its opening-less
    /// `str` parts; `inherited` is the context of a `%W` element
    /// (`Some(None)` when nothing in it is reported).
    fn dstr_ctx(
        &self,
        node: &InterpolatedStringNode<'_>,
        inherited: Option<Option<Ctx>>,
    ) -> Option<Ctx> {
        let parts = node.parts();
        match node.opening_loc() {
            Some(open) => {
                let open = open.as_slice();
                if open.starts_with(b"<<") {
                    if open.ends_with(b"'") {
                        None
                    } else {
                        Some(Ctx {
                            delims: None,
                            space_ok: self.heredoc_is_str(&parts),
                        })
                    }
                } else {
                    let close = node.closing_loc().map_or(&[][..], |c| c.as_slice());
                    delims(open, close).map(|d| Ctx {
                        delims: Some(d),
                        space_ok: false,
                    })
                }
            }
            // Adjacent literals: a `dstr` without `loc.begin`.
            None => inherited.flatten(),
        }
    }

    /// Whether an interpolated heredoc (by Prism) is a Parser `str`.
    fn heredoc_is_str(&self, parts: &NodeList<'_>) -> bool {
        let (mut first, mut last) = (None, 0);
        for part in parts.iter() {
            let Some(s) = part.as_string_node() else {
                return false;
            };
            let c = s.content_loc();
            first.get_or_insert(c.start() as usize);
            last = c.end() as usize;
        }
        first.is_some_and(|f| single_line_body(self.raw, f, last))
    }

    /// The context a `%w`/`%W` array gives its opening-less elements
    /// (`Some(None)` for `%w`), or `None` for any other array.
    fn array_ctx(node: &ArrayNode<'_>) -> Option<Option<Ctx>> {
        let open = node.opening_loc().map(|o| o.as_slice());
        let percent_w = open.is_some_and(|o| o.starts_with(b"%W"));
        if !percent_w && !open.is_some_and(|o| o.starts_with(b"%w")) {
            return None;
        }
        Some(if percent_w {
            let close = node.closing_loc().map_or(&[][..], |c| c.as_slice());
            delims(open.unwrap_or_default(), close).map(|d| Ctx {
                delims: Some(d),
                space_ok: true,
            })
        } else {
            None
        })
    }

    /// The context of the literal owning `str` node `id`, as the old walk's
    /// `visit_*` that reached it gave it: `Err(())` when the `str` is a
    /// literal of its own, `Ok(None)` when it is not checked. `cache` keeps
    /// the last `dstr`'s context.
    fn owner_ctx(
        &self,
        nodes: &NodeIndex<'_>,
        id: Id,
        s: &StringNode<'_>,
        cache: &mut Option<(Id, Option<Ctx>)>,
    ) -> Result<Option<Ctx>, ()> {
        let Some(p) = nodes.parent(id) else {
            return Err(());
        };
        match nodes.kind(p) {
            // The `str` parts of these are not checked.
            Kind::InterpolatedSymbolNode
            | Kind::InterpolatedRegularExpressionNode
            | Kind::InterpolatedMatchLastLineNode
            | Kind::InterpolatedXStringNode => Ok(None),
            Kind::InterpolatedStringNode if s.opening_loc().is_none() => {
                if let Some((cid, ctx)) = *cache
                    && cid == p
                {
                    return Ok(ctx);
                }
                let d = nodes.node(p).as_interpolated_string_node().expect("a dstr");
                // A `%w`/`%W` element without `loc.begin` inherits the
                // array's context.
                let inherited = if d.opening_loc().is_none() {
                    nodes
                        .parent_node(p)
                        .and_then(|a| a.as_array_node())
                        .and_then(|a| Self::array_ctx(&a))
                } else {
                    None
                };
                let ctx = self.dstr_ctx(&d, inherited);
                *cache = Some((p, ctx));
                Ok(ctx)
            }
            Kind::ArrayNode if s.opening_loc().is_none() => {
                match Self::array_ctx(&nodes.node(p).as_array_node().expect("an array")) {
                    Some(ctx) => Ok(ctx),
                    None => Err(()),
                }
            }
            _ => Err(()),
        }
    }
}
