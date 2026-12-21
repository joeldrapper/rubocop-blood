//! `Lint/DuplicateRegexpCharacterClassElement`, on Prism's AST with a native
//! model of the `regexp_parser` gem (2.13.4) tree that upstream walks.
//!
//! Upstream (rubocop 1.92.3) parses each `regexp` node's source (the
//! children's sources joined, `#{...}` blanked to spaces of the same width,
//! `#@var` kept as `@var`) with `Regexp::Parser.parse(str, options:)`; any
//! error gives no tree and no offenses (`/.../e` and `/.../s` too:
//! `RegexpNode#options` raises `KeyError` on them). For every expression of
//! type `:set` except intersections (character sets *and* ranges, whose two
//! ends are compared too), each direct child whose `to_s` repeats an earlier
//! child's is an offense at `origin + ts ... + full_length` (character
//! offsets from the end of the opening delimiter), corrected by removing
//! it. Children overlapping an interpolation are skipped.
//!
//! Whether `Regexp::Parser.parse` raises outside sets (conditionals, group
//! names, quantifier targets...) is `Lint/OutOfRangeRegexpRef`'s
//! `capture_counts`; [`rp`] reproduces the scanner and the parts of the
//! parser that decide the set trees, plus the errors that one leaves out
//! (unknown `\p{...}` names, relative references to missing groups). It was
//! checked against the gem on ~600k random patterns. Quirks kept: `options`
//! is always passed, so the scanner's encoding is always BINARY
//! (`\xE3\x81\x82` is three hex escapes); control/meta escapes raise when
//! the pattern's *last* byte is non-ASCII; a quantified `\u{a b}` shifts
//! every later offset by 3 (offenses can land past the regexp); `#@var`
//! shifts later offsets back by one; a set holding `&&` has the
//! intersection as its only child.
//!
//! The scanner works on the pattern's bytes and counts positions in
//! characters of their UTF-8 reading ([`rp::Units`]), while Parser counts a
//! binary-encoded file's positions in bytes. So in such a file elements
//! compare as bytes (`\xFF` and `\xFE` differ), offsets after a multi-byte
//! character drift left (`[éé]` reports and removes the second byte of the
//! first `é`), a lone non-UTF-8 byte outside a set is a scan error, and so
//! is a quantified literal run that is not UTF-8.

use super::nodes::Kind;
use super::util::{column, line0};
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Lint/DuplicateRegexpCharacterClassElement";
pub const COP: super::Cop = super::Cop {
    native: Some(&DuplicateRegexpCharacterClassElement),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (11 offenses), 5 repos own + default config (98+98), rubocop spec suite (18); \
            autocorrect -a/-A 0 diffs on the repos and the spec mini corpus. No options. regexp_parser 2.13.4's \
            set trees and errors reproduced natively (with OutOfRangeRegexpRef's `capture_counts` for errors outside \
            sets), 0 mismatches against the gem on ~600k random UTF-8 patterns and ~550k with non-UTF-8 bytes \
            (binary-encoded files: byte identity, byte positions, corrections checked -a/-A); the IndexError \
            upstream raises when a shifted offset runs past the end of the file is reproduced. \
            Verify pass (2026-12-05): copdiff spec corpus + 5 repos 207/207 0 diffs; difftest spec suite 18 and repos \
            0 diffs, -a/-A 0 diffs; ~30 edge files (interpolation, #@var, \\h \\p{} \\u \\x octal \\c \\M-, nested, &&, \
            ranges, POSIX, /x comments, %r, flags incl. e/s, binary/Latin-1/SJIS/EUC-JP, BOM, CRLF) plus 3000 random \
            patterns 0 diffs with -a/-A at TargetRubyVersion 2.7. At 3.4 the same edge files and fuzz corpus are 0 diffs incl. -a/-A since the syntax gate sends \
            char-type-next-to-`-` classes (`/[\\d-a]/`, Onigmo rejects them) to the bridge (#391).",
};

const MSG: &str = "Duplicate element inside regexp character class";

pub struct DuplicateRegexpCharacterClassElement;

impl super::NativeCop for DuplicateRegexpCharacterClassElement {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let ids = nodes.ids_of_any(&[
            Kind::RegularExpressionNode,
            Kind::MatchLastLineNode,
            Kind::InterpolatedRegularExpressionNode,
            Kind::InterpolatedMatchLastLineNode,
        ]);
        if ids.is_empty() {
            return vec![];
        }
        let buffer = file.source.buffer_source();
        let (buf, map): (&[u8], Option<&[u32]>) = match &buffer {
            Some((b, m)) => (b, Some(m)),
            None => (&file.source.raw, None),
        };
        let mut v = Checker {
            file,
            buf,
            map,
            locations: vec![],
            offenses: vec![],
        };
        for id in ids {
            v.on_regexp(nodes.node(id));
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Parser's `Buffer#source` (UTF-8, LF line ends), with the raw offset
    /// of each of its bytes when it differs from the raw source.
    buf: &'a [u8],
    map: Option<&'a [u32]>,
    /// `current_offense_locations`, as character ranges.
    locations: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A part of the regexp body: an interpolation (`#{}`) or `#@var`, at raw
/// byte offsets.
enum Part {
    Blank(usize, usize),
    Var(usize),
}

impl Checker<'_, '_> {
    fn to_buf(&self, raw: usize) -> usize {
        match self.map {
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
            None => raw,
        }
    }

    fn to_raw(&self, b: usize) -> usize {
        match self.map {
            Some(m) => m[b.min(m.len() - 1)] as usize,
            None => b,
        }
    }

    /// `on_regexp` for the regexp starting at `start` whose body runs from
    /// `open_end` to `close_start` (raw byte offsets).
    fn check(
        &mut self,
        start: usize,
        open_end: usize,
        close_start: usize,
        parts: &[Part],
        extended: bool,
    ) {
        let origin = self.to_buf(open_end);
        let close = self.to_buf(close_start);
        let body = &self.buf[origin..close];
        // Parser's characters: bytes in a binary file, else UTF-8
        // characters (the buffer is UTF-8 then).
        let binary = self.file.source.encoding().is_binary();
        let mut starts: Vec<usize> = if binary {
            (0..body.len()).collect()
        } else {
            match std::str::from_utf8(body) {
                Ok(t) => t.char_indices().map(|(b, _)| b).collect(),
                Err(_) => return,
            }
        };
        let n = starts.len();
        starts.push(body.len());
        let char_at = |b: usize| starts.partition_point(|&s| s < b);
        let mut blank = vec![false; n];
        let mut drop = vec![false; n];
        let mut interps: Vec<(usize, usize)> = vec![];
        for p in parts {
            match *p {
                Part::Blank(b, e) => {
                    let (b, e) = (self.to_buf(b) - origin, self.to_buf(e) - origin);
                    let (cb, ce) = (char_at(b), char_at(e));
                    for x in blank.iter_mut().take(ce).skip(cb) {
                        *x = true;
                    }
                    interps.push((cb, ce));
                }
                Part::Var(b) => {
                    // Parser's `ivar`/`gvar`/... child leaves out the `#`.
                    drop[char_at(self.to_buf(b) - origin)] = true;
                }
            }
        }
        // `with_interpolations_blanked`: one space per character of an
        // interpolation (per byte in a binary file).
        let mut pattern: Vec<u8> = Vec::with_capacity(body.len());
        for ci in 0..n {
            if drop[ci] {
                continue;
            }
            if blank[ci] {
                pattern.push(b' ');
            } else {
                pattern.extend_from_slice(&body[starts[ci]..starts[ci + 1]]);
            }
        }
        let units = rp::Units::new(&pattern);
        // `Regexp::Parser.parse` raising leaves no tree. The errors outside
        // character sets (conditionals, group names and the like) are the
        // ones `Lint/OutOfRangeRegexpRef` already reproduces.
        let source: String = units.chars.iter().collect();
        if super::lint_out_of_range_regexp_ref::capture_counts(&source, extended).is_none() {
            return;
        }
        let Some(groups) = rp::set_children(&units, extended) else {
            return;
        };
        let raw_len = self.file.source.raw.len();
        let lines = self.file.source.line_index();
        let origin_char = lines.char_offset(open_end);
        let size = lines.char_offset(raw_len);
        // Character offsets from the origin -> buffer byte offsets; `None`
        // past the end of the buffer (shifted offsets can run past the
        // regexp).
        let char_to_buf = |c: usize| -> Option<usize> {
            if c <= n {
                return Some(origin + starts[c]);
            }
            let rest = &self.buf[close..];
            if binary {
                return (c - n <= rest.len()).then_some(close + c - n);
            }
            String::from_utf8_lossy(rest)
                .char_indices()
                .map(|(b, _)| b)
                .chain(std::iter::once(rest.len()))
                .nth(c - n)
                .map(|b| close + b)
        };
        for group in groups {
            let mut seen: Vec<&[u8]> = vec![];
            for el in &group {
                if interps.iter().any(|&(b, e)| el.ts < e && b < el.te) {
                    continue;
                }
                if seen.contains(&el.text.as_slice()) {
                    let range = (origin_char + el.ts, origin_char + el.te);
                    if !self.locations.contains(&range) {
                        self.locations.push(range);
                        let begin = char_to_buf(el.ts).map_or(raw_len, |b| self.to_raw(b));
                        if range.1 > size {
                            // `corrector.remove` raises `IndexError` before
                            // the offense is added, ending this `on_regexp`.
                            if self.file.enabled_lines(COP_NAME, begin, raw_len) {
                                self.file.cop_error(super::CopError {
                                    cop: COP_NAME,
                                    line: Some(line0(self.file.source, start) as u64 + 1),
                                    column: Some(column(self.file.source, start) as u64),
                                    class: "IndexError".into(),
                                    message: format!(
                                        "The range {}...{} is outside the bounds of the source",
                                        range.0, range.1
                                    ),
                                });
                                return;
                            }
                            // A disabled offense: no corrector runs.
                            self.offenses.push(Offense {
                                cop_name: COP_NAME.into(),
                                severity: Severity::Warning,
                                message: MSG.into(),
                                begin,
                                end: raw_len,
                                ..Default::default()
                            });
                        } else {
                            let end = char_to_buf(el.te).map_or(raw_len, |b| self.to_raw(b));
                            self.offenses.push(Offense {
                                cop_name: COP_NAME.into(),
                                severity: Severity::Warning,
                                message: MSG.into(),
                                begin,
                                end,
                                correctable: true,
                                edits: vec![Edit {
                                    begin,
                                    end,
                                    replacement: vec![],
                                    replacement_json: None,
                                }],
                                ..Default::default()
                            });
                        }
                    }
                }
                seen.push(&el.text);
            }
        }
    }

    fn interpolated(
        &mut self,
        start: usize,
        open: usize,
        close: usize,
        parts: ruby_prism::NodeList<'_>,
        x: bool,
    ) {
        let mut ps = vec![];
        for p in parts.iter() {
            if let Some(e) = p.as_embedded_statements_node() {
                let l = e.location();
                ps.push(Part::Blank(l.start() as usize, l.end() as usize));
            } else if let Some(e) = p.as_embedded_variable_node() {
                ps.push(Part::Var(e.operator_loc().start() as usize));
            }
        }
        self.check(start, open, close, &ps, x);
    }
}

/// `RegexpNode#options` raises `KeyError` on the `e` and `s` flags, inside
/// the `rescue` that leaves the regexp without a tree.
macro_rules! no_tree {
    ($node:expr) => {
        $node.is_euc_jp() || $node.is_windows_31j()
    };
}

impl Checker<'_, '_> {
    /// `on_regexp` for each regexp kind.
    fn on_regexp(&mut self, node: &ruby_prism::Node<'_>) {
        if let Some(node) = node.as_regular_expression_node() {
            if !no_tree!(node) {
                self.check(
                    node.location().start() as usize,
                    node.opening_loc().end() as usize,
                    node.closing_loc().start() as usize,
                    &[],
                    node.is_extended(),
                );
            }
        } else if let Some(node) = node.as_match_last_line_node() {
            if !no_tree!(node) {
                self.check(
                    node.location().start() as usize,
                    node.opening_loc().end() as usize,
                    node.closing_loc().start() as usize,
                    &[],
                    node.is_extended(),
                );
            }
        } else if let Some(node) = node.as_interpolated_regular_expression_node() {
            if !no_tree!(node) {
                self.interpolated(
                    node.location().start() as usize,
                    node.opening_loc().end() as usize,
                    node.closing_loc().start() as usize,
                    node.parts(),
                    node.is_extended(),
                );
            }
        } else if let Some(node) = node.as_interpolated_match_last_line_node()
            && !no_tree!(node)
        {
            self.interpolated(
                node.location().start() as usize,
                node.opening_loc().end() as usize,
                node.closing_loc().start() as usize,
                node.parts(),
                node.is_extended(),
            );
        }
    }
}

/// A model of `regexp_parser` 2.13.4's scanner and parser, as far as
/// character sets go.
mod rp {
    /// A direct child of a set or range: the bytes of its `to_s` (which
    /// `Set#include?` compares) and char offsets (`ts`, `ts +
    /// full_length`), shifts included.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Elem {
        pub text: Vec<u8>,
        pub ts: usize,
        pub te: usize,
    }

    /// A pattern's bytes as `regexp_parser`'s scanner splits them into
    /// characters. The scanner works on bytes whatever the string's
    /// encoding: it takes an ASCII byte, or a lead byte `C2`-`DF`, `E0`-`EF`
    /// or `F0`-`F4` with 1, 2 or 3 continuation bytes, as one character;
    /// any other byte is a character of its own. Positions count those as
    /// Ruby's `String#length` does on the UTF-8 text: 1 for a valid UTF-8
    /// sequence, else one per byte. Text that is not UTF-8 only occurs in
    /// binary-encoded files.
    pub struct Units {
        /// One per unit, what the scanner looks at: the character, or
        /// U+FFFD for a unit that is not UTF-8 (only ASCII characters steer
        /// the scanner, and any non-ASCII one stands for those the same
        /// way). The unit's identity is its bytes.
        pub chars: Vec<char>,
        /// One per unit: 0 valid UTF-8, 1 a lone byte (the main scanner
        /// raises on it outside sets), 2 a multi-byte sequence that is not
        /// UTF-8.
        pub bad: Vec<u8>,
        /// The position of each unit, plus the end.
        pub pos: Vec<usize>,
        /// Where each unit starts in `bytes`, plus the end.
        starts: Vec<usize>,
        bytes: Vec<u8>,
        /// The pattern's last byte is ASCII.
        pub last_ascii: bool,
    }

    impl Units {
        pub fn new(b: &[u8]) -> Units {
            let mut u = Units {
                chars: vec![],
                bad: vec![],
                pos: vec![0],
                starts: vec![0],
                bytes: b.to_vec(),
                last_ascii: b.last().is_none_or(u8::is_ascii),
            };
            let mut i = 0;
            while i < b.len() {
                let lead = b[i];
                let tails = match lead {
                    0xC2..=0xDF => 1,
                    0xE0..=0xEF => 2,
                    0xF0..=0xF4 => 3,
                    _ => 0,
                };
                let len = if lead >= 0x80
                    && tails > 0
                    && b.len() > i + tails
                    && b[i + 1..=i + tails]
                        .iter()
                        .all(|&t| (0x80..=0xBF).contains(&t))
                {
                    tails + 1
                } else {
                    1
                };
                let (c, bad, width) = match std::str::from_utf8(&b[i..i + len]) {
                    Ok(t) => (t.chars().next().unwrap_or('\u{FFFD}'), 0, 1),
                    Err(_) => ('\u{FFFD}', if len == 1 { 1 } else { 2 }, len),
                };
                u.chars.push(c);
                u.bad.push(bad);
                u.pos.push(u.pos[u.pos.len() - 1] + width);
                i += len;
                u.starts.push(i);
            }
            u
        }

        /// The bytes of the units `b..e`.
        fn text(&self, b: usize, e: usize) -> &[u8] {
            &self.bytes[self.starts[b]..self.starts[e]]
        }

        /// Whether any of the units `b..e` is not UTF-8.
        fn any_bad(&self, b: usize, e: usize) -> bool {
            self.bad[b.min(self.bad.len())..e.min(self.bad.len())]
                .iter()
                .any(|&x| x != 0)
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Tok {
        Open,
        Close,
        Negate,
        Range,
        Intersection,
        Other,
    }

    enum Kind {
        Set {
            negated: bool,
        },
        Range,
        Inter {
            seqs: Vec<Vec<usize>>,
        },
        /// The token's bytes and `String#length`.
        Leaf(Vec<u8>, usize),
    }

    struct N {
        kind: Kind,
        ts: usize,
        children: Vec<usize>,
    }

    struct Tree {
        nodes: Vec<N>,
        nesting: Vec<usize>,
        roots: Vec<usize>,
    }

    impl Tree {
        fn add(&mut self, id: usize) {
            match self.nesting.last() {
                None => self.roots.push(id),
                Some(&cur) => match &mut self.nodes[cur].kind {
                    Kind::Inter { seqs } => seqs.last_mut().unwrap().push(id),
                    _ => self.nodes[cur].children.push(id),
                },
            }
        }
        fn new_node(&mut self, kind: Kind, ts: usize) -> usize {
            self.nodes.push(N {
                kind,
                ts,
                children: vec![],
            });
            self.nodes.len() - 1
        }
        fn cur(&self) -> usize {
            *self.nesting.last().unwrap()
        }
        fn token(&mut self, tok: Tok, text: &[u8], width: usize, ts: usize) -> Option<()> {
            match tok {
                Tok::Open => {
                    let id = self.new_node(Kind::Set { negated: false }, ts);
                    self.add(id);
                    self.nesting.push(id);
                }
                Tok::Close => {
                    while matches!(self.nodes[self.cur()].kind, Kind::Inter { .. }) {
                        self.nesting.pop();
                    }
                    self.nesting.pop();
                }
                Tok::Negate => {
                    let cur = self.cur();
                    if let Kind::Set { negated } = &mut self.nodes[cur].kind {
                        *negated = true;
                    }
                }
                Tok::Range => {
                    let cur = self.cur();
                    let head = match &mut self.nodes[cur].kind {
                        Kind::Inter { seqs } => seqs.last_mut().unwrap().pop(),
                        _ => self.nodes[cur].children.pop(),
                    }?;
                    let hts = self.nodes[head].ts;
                    let id = self.new_node(Kind::Range, hts);
                    self.nodes[id].children.push(head);
                    self.add(id);
                    self.nesting.push(id);
                }
                Tok::Intersection => {
                    let cur = self.cur();
                    if !matches!(self.nodes[cur].kind, Kind::Inter { .. }) {
                        let moved = std::mem::take(&mut self.nodes[cur].children);
                        let id = self.new_node(Kind::Inter { seqs: vec![moved] }, ts);
                        self.add(id);
                        self.nesting.push(id);
                    }
                    let cur = self.cur();
                    if let Kind::Inter { seqs } = &mut self.nodes[cur].kind {
                        seqs.push(vec![]);
                    }
                }
                Tok::Other => {
                    let id = self.new_node(Kind::Leaf(text.to_vec(), width), ts);
                    self.add(id);
                }
            }
            // close_completed_character_set_range
            if let Some(&cur) = self.nesting.last()
                && matches!(self.nodes[cur].kind, Kind::Range)
                && self.nodes[cur].children.len() == 2
            {
                self.nesting.pop();
            }
            Some(())
        }
        /// Appends the node's `to_s` to `out`; returns its `String#length`.
        fn to_s(&self, id: usize, out: &mut Vec<u8>) -> usize {
            let n = &self.nodes[id];
            match &n.kind {
                Kind::Leaf(t, w) => {
                    out.extend_from_slice(t);
                    *w
                }
                Kind::Set { negated } => {
                    out.push(b'[');
                    let mut w = 2;
                    if *negated {
                        out.push(b'^');
                        w += 1;
                    }
                    for &c in &n.children {
                        w += self.to_s(c, out);
                    }
                    out.push(b']');
                    w
                }
                Kind::Range => {
                    let mut w = 0;
                    for (i, &c) in n.children.iter().enumerate() {
                        if i > 0 {
                            out.push(b'-');
                            w += 1;
                        }
                        w += self.to_s(c, out);
                    }
                    w
                }
                Kind::Inter { seqs } => {
                    let mut w = 0;
                    for (i, s) in seqs.iter().enumerate() {
                        if i > 0 {
                            out.extend_from_slice(b"&&");
                            w += 2;
                        }
                        for &c in s {
                            w += self.to_s(c, out);
                        }
                    }
                    w
                }
            }
        }
        fn ts_of(&self, id: usize) -> usize {
            let n = &self.nodes[id];
            match &n.kind {
                Kind::Range => n.children.first().map_or(n.ts, |&c| self.ts_of(c)),
                Kind::Inter { seqs } => seqs
                    .iter()
                    .flatten()
                    .next()
                    .map_or(n.ts, |&c| self.ts_of(c)),
                _ => n.ts,
            }
        }
        fn elem(&self, id: usize) -> Elem {
            let mut text = vec![];
            let width = self.to_s(id, &mut text);
            let ts = self.ts_of(id);
            Elem {
                text,
                ts,
                te: ts + width,
            }
        }
        fn groups(&self) -> Vec<Vec<Elem>> {
            let mut out = vec![];
            for n in &self.nodes {
                if matches!(n.kind, Kind::Set { .. } | Kind::Range) {
                    out.push(n.children.iter().map(|&c| self.elem(c)).collect());
                }
            }
            out
        }
    }

    const POSIX: &[&str] = &[
        "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print", "punct",
        "space", "upper", "word", "xdigit",
    ];

    /// The normalized property names `regexp_parser` 2.13.4 knows
    /// (`SHORT_PROP_MAP`/`LONG_PROP_MAP` keys) whose token its current
    /// syntax (`Regexp::Syntax::V3_2_0`) implements.
    const PROPERTIES: &str = concat!(
        "adlam adlm age=1.1 age=10.0 age=11.0 age=12.0 age=12.1 age=13.0 age=14.0 age=15.0 ",
        "age=2.0 age=2.1 age=3.0 age=3.1 age=3.2 age=4.0 age=4.1 age=5.0 age=5.1 age=5.2 age=6.0 ",
        "age=6.1 age=6.2 age=6.3 age=7.0 age=8.0 age=9.0 aghb ahex ahom alnum alpha alphabetic ",
        "anatolianhieroglyphs any arab arabic armenian armi armn ascii asciihexdigit assigned ",
        "avestan avst bali balinese bamu bamum bass bassavah batak batk beng bengali bhaiksuki ",
        "bhks bidic bidicontrol blank bopo bopomofo brah brahmi brai braille bugi buginese buhd ",
        "buhid c cakm canadianaboriginal cans cari carian cased casedletter caseignorable ",
        "caucasianalbanian cc cf chakma cham changeswhencasefolded changeswhencasemapped ",
        "changeswhenlowercased changeswhentitlecased changeswhenuppercased cher cherokee ",
        "chorasmian chrs ci closepunctuation cn cntrl co combiningmark common ",
        "connectorpunctuation control copt coptic cpmn cprt cs cuneiform currencysymbol cwcf ",
        "cwcm cwl cwt cwu cypriot cyprominoan cyrillic cyrl dash dashpunctuation decimalnumber ",
        "defaultignorablecodepoint dep deprecated deseret deva devanagari di dia diacritic diak ",
        "digit divesakuru dogr dogra dsrt dupl duployan ebase ecomp egyp egyptianhieroglyphs ",
        "elba elbasan elym elymaic emod emoji emojicomponent emojimodifier emojimodifierbase ",
        "emojipresentation enclosingmark epres ethi ethiopic ext extendedpictographic extender ",
        "extpict finalpunctuation format geor georgian glag glagolitic gong gonm goth gothic ",
        "gran grantha graph graphemebase graphemeclusterbreak=control graphemeclusterbreak=cr ",
        "graphemeclusterbreak=extend graphemeclusterbreak=l graphemeclusterbreak=lf ",
        "graphemeclusterbreak=lv graphemeclusterbreak=lvt graphemeclusterbreak=prepend ",
        "graphemeclusterbreak=regionalindicator graphemeclusterbreak=spacingmark ",
        "graphemeclusterbreak=t graphemeclusterbreak=v graphemeclusterbreak=zwj graphemeextend ",
        "graphemelink grbase greek grek grext grlink gujarati gujr gunjalagondi gurmukhi guru ",
        "han hang hangul hani hanifirohingya hano hanunoo hatr hatran hebr hebrew hex hexdigit ",
        "hira hiragana hluw hmng hmnp hung hyphen idc idcontinue ideo ideographic ids idsb ",
        "idsbinaryoperator idst idstart idstrinaryoperator imperialaramaic inadlam ",
        "inaegeannumbers inahom inalchemicalsymbols inalphabeticpresentationforms ",
        "inanatolianhieroglyphs inancientgreekmusicalnotation inancientgreeknumbers ",
        "inancientsymbols inarabic inarabicextendeda inarabicextendedb inarabicextendedc ",
        "inarabicmathematicalalphabeticsymbols inarabicpresentationformsa ",
        "inarabicpresentationformsb inarabicsupplement inarmenian inarrows inavestan inbalinese ",
        "inbamum inbamumsupplement inbasiclatin inbassavah inbatak inbengali inbhaiksuki ",
        "inblockelements inbopomofo inbopomofoextended inboxdrawing inbrahmi inbraillepatterns ",
        "inbuginese inbuhid inbyzantinemusicalsymbols incarian incaucasianalbanian inchakma ",
        "incham incherokee incherokeesupplement inchesssymbols inchorasmian incjkcompatibility ",
        "incjkcompatibilityforms incjkcompatibilityideographs ",
        "incjkcompatibilityideographssupplement incjkradicalssupplement incjkstrokes ",
        "incjksymbolsandpunctuation incjkunifiedideographs incjkunifiedideographsextensiona ",
        "incjkunifiedideographsextensionb incjkunifiedideographsextensionc ",
        "incjkunifiedideographsextensiond incjkunifiedideographsextensione ",
        "incjkunifiedideographsextensionf incjkunifiedideographsextensiong ",
        "incjkunifiedideographsextensionh incombiningdiacriticalmarks ",
        "incombiningdiacriticalmarksextended incombiningdiacriticalmarksforsymbols ",
        "incombiningdiacriticalmarkssupplement incombininghalfmarks incommonindicnumberforms ",
        "incontrolpictures incoptic incopticepactnumbers incountingrodnumerals incuneiform ",
        "incuneiformnumbersandpunctuation incurrencysymbols incypriotsyllabary incyprominoan ",
        "incyrillic incyrillicextendeda incyrillicextendedb incyrillicextendedc ",
        "incyrillicextendedd incyrillicsupplement indeseret indevanagari indevanagariextended ",
        "indevanagariextendeda indingbats indivesakuru indogra indominotiles induployan ",
        "inearlydynasticcuneiform inegyptianhieroglyphformatcontrols inegyptianhieroglyphs ",
        "inelbasan inelymaic inemoticons inenclosedalphanumerics ",
        "inenclosedalphanumericsupplement inenclosedcjklettersandmonths ",
        "inenclosedideographicsupplement inethiopic inethiopicextended inethiopicextendeda ",
        "inethiopicextendedb inethiopicsupplement ingeneralpunctuation ingeometricshapes ",
        "ingeometricshapesextended ingeorgian ingeorgianextended ingeorgiansupplement ",
        "inglagolitic inglagoliticsupplement ingothic ingrantha ingreekandcoptic ingreekextended ",
        "ingujarati ingunjalagondi ingurmukhi inhalfwidthandfullwidthforms ",
        "inhangulcompatibilityjamo inhanguljamo inhanguljamoextendeda inhanguljamoextendedb ",
        "inhangulsyllables inhanifirohingya inhanunoo inhatran inhebrew inherited ",
        "inhighprivateusesurrogates inhighsurrogates inhiragana ",
        "inideographicdescriptioncharacters inideographicsymbolsandpunctuation inimperialaramaic ",
        "inindicsiyaqnumbers ininscriptionalpahlavi ininscriptionalparthian inipaextensions ",
        "initialpunctuation injavanese inkaithi inkaktoviknumerals inkanaextendeda ",
        "inkanaextendedb inkanasupplement inkanbun inkangxiradicals inkannada inkatakana ",
        "inkatakanaphoneticextensions inkawi inkayahli inkharoshthi inkhitansmallscript inkhmer ",
        "inkhmersymbols inkhojki inkhudawadi inlao inlatin1supplement inlatinextendeda ",
        "inlatinextendedadditional inlatinextendedb inlatinextendedc inlatinextendedd ",
        "inlatinextendede inlatinextendedf inlatinextendedg inlepcha inletterlikesymbols inlimbu ",
        "inlineara inlinearbideograms inlinearbsyllabary inlisu inlisusupplement inlowsurrogates ",
        "inlycian inlydian inmahajani inmahjongtiles inmakasar inmalayalam inmandaic ",
        "inmanichaean inmarchen inmasaramgondi inmathematicalalphanumericsymbols ",
        "inmathematicaloperators inmayannumerals inmedefaidrin inmeeteimayek ",
        "inmeeteimayekextensions inmendekikakui inmeroiticcursive inmeroitichieroglyphs inmiao ",
        "inmiscellaneousmathematicalsymbolsa inmiscellaneousmathematicalsymbolsb ",
        "inmiscellaneoussymbols inmiscellaneoussymbolsandarrows ",
        "inmiscellaneoussymbolsandpictographs inmiscellaneoustechnical inmodi ",
        "inmodifiertoneletters inmongolian inmongoliansupplement inmro inmultani ",
        "inmusicalsymbols inmyanmar inmyanmarextendeda inmyanmarextendedb innabataean ",
        "innagmundari innandinagari innewa innewtailue innko innoblock innumberforms innushu ",
        "innyiakengpuachuehmong inogham inolchiki inoldhungarian inolditalic inoldnortharabian ",
        "inoldpermic inoldpersian inoldsogdian inoldsoutharabian inoldturkic inolduyghur ",
        "inopticalcharacterrecognition inoriya inornamentaldingbats inosage inosmanya ",
        "inottomansiyaqnumbers inpahawhhmong inpalmyrene inpaucinhau inphagspa inphaistosdisc ",
        "inphoenician inphoneticextensions inphoneticextensionssupplement inplayingcards ",
        "inprivateusearea inpsalterpahlavi inrejang inruminumeralsymbols inrunic insamaritan ",
        "insaurashtra inscriptionalpahlavi inscriptionalparthian insharada inshavian ",
        "inshorthandformatcontrols insiddham insinhala insinhalaarchaicnumbers ",
        "insmallformvariants insmallkanaextension insogdian insorasompeng insoyombo ",
        "inspacingmodifierletters inspecials insundanese insundanesesupplement ",
        "insuperscriptsandsubscripts insupplementalarrowsa insupplementalarrowsb ",
        "insupplementalarrowsc insupplementalmathematicaloperators insupplementalpunctuation ",
        "insupplementalsymbolsandpictographs insupplementaryprivateuseareaa ",
        "insupplementaryprivateuseareab insuttonsignwriting insylotinagri ",
        "insymbolsandpictographsextendeda insymbolsforlegacycomputing insyriac ",
        "insyriacsupplement intagalog intagbanwa intags intaile intaitham intaiviet ",
        "intaixuanjingsymbols intakri intamil intamilsupplement intangsa intangut ",
        "intangutcomponents intangutsupplement intelugu inthaana inthai intibetan intifinagh ",
        "intirhuta intoto intransportandmapsymbols inugaritic ",
        "inunifiedcanadianaboriginalsyllabics inunifiedcanadianaboriginalsyllabicsextended ",
        "inunifiedcanadianaboriginalsyllabicsextendeda invai invariationselectors ",
        "invariationselectorssupplement invedicextensions inverticalforms invithkuqi inwancho ",
        "inwarangciti inyezidi inyijinghexagramsymbols inyiradicals inyisyllables ",
        "inzanabazarsquare inznamennymusicalnotation ital java javanese joinc joincontrol kaithi ",
        "kali kana kannada katakana kawi kayahli khar kharoshthi khitansmallscript khmer khmr ",
        "khoj khojki khudawadi kits knda kthi l lana lao laoo latin latn lc lepc lepcha letter ",
        "letternumber limb limbu lina linb lineara linearb lineseparator lisu ll lm lo loe ",
        "logicalorderexception lower lowercase lowercaseletter lt lu lyci lycian lydi lydian m ",
        "mahajani mahj maka makasar malayalam mand mandaic mani manichaean marc marchen mark ",
        "masaramgondi math mathsymbol mc me medefaidrin medf meeteimayek mend mendekikakui merc ",
        "mero meroiticcursive meroitichieroglyphs miao mlym mn modi modifierletter ",
        "modifiersymbol mong mongolian mro mroo mtei mult multani myanmar mymr n nabataean nagm ",
        "nagmundari nand nandinagari narb nbat nchar nd newa newtailue nko nkoo nl no ",
        "noncharactercodepoint nonspacingmark nshu number nushu nyiakengpuachuehmong oalpha odi ",
        "ogam ogham ogrext oidc oids olchiki olck oldhungarian olditalic oldnortharabian ",
        "oldpermic oldpersian oldsogdian oldsoutharabian oldturkic olduyghur olower omath ",
        "openpunctuation oriya orkh orya osage osge osma osmanya other otheralphabetic ",
        "otherdefaultignorablecodepoint othergraphemeextend otheridcontinue otheridstart ",
        "otherletter otherlowercase othermath othernumber otherpunctuation othersymbol ",
        "otheruppercase ougr oupper p pahawhhmong palm palmyrene paragraphseparator patsyn ",
        "patternsyntax patternwhitespace patws pauc paucinhau pc pcm pd pe perm pf phag phagspa ",
        "phli phlp phnx phoenician pi plrd po prependedconcatenationmark print privateuse prti ",
        "ps psalterpahlavi punct punctuation qaac qaai qmark quotationmark radical ",
        "regionalindicator rejang ri rjng rohg runic runr s samaritan samr sarb saur saurashtra ",
        "sc sd sentenceterminal separator sgnw sharada shavian shaw shrd sidd siddham ",
        "signwriting sind sinh sinhala sk sm so softdotted sogd sogdian sogo sora sorasompeng ",
        "soyo soyombo space spaceseparator spacingmark sterm sund sundanese surrogate sylo ",
        "sylotinagri symbol syrc syriac tagalog tagb tagbanwa taile taitham taiviet takr takri ",
        "tale talu tamil taml tang tangsa tangut tavt telu telugu term terminalpunctuation tfng ",
        "tglg thaa thaana thai tibetan tibt tifinagh tirh tirhuta titlecaseletter tnsa toto ugar ",
        "ugaritic uideo unassigned unifiedideograph unknown upper uppercase uppercaseletter vai ",
        "vaii variationselector vith vithkuqi vs wancho wara warangciti wcho whitespace word ",
        "wspace xdigit xidc xidcontinue xids xidstart xpeo xposixpunct xsux yezi yezidi yi yiii ",
        "z zanabazarsquare zanb zinh zl zp zs zyyy zzzz ",
    );

    /// How far back the `\\k<...>`/`\\g<...>` reference with `inner` between
    /// its delimiters points (0 when it is not relative), or `None` when the
    /// scanner rejects it.
    fn relative_back(kind: char, inner: &str) -> Option<usize> {
        let b = inner.as_bytes();
        let is_digit = |c: &u8| c.is_ascii_digit();
        // `0*[1-9]\d*` at the start: its end.
        let number = |from: usize| -> Option<usize> {
            let mut k = from;
            while b.get(k) == Some(&b'0') {
                k += 1;
            }
            if !b.get(k).is_some_and(|c| (b'1'..=b'9').contains(c)) {
                return None;
            }
            while b.get(k).is_some_and(is_digit) {
                k += 1;
            }
            Some(k)
        };
        // `-?\d+`'s first match, as `to_i` (only its sign and size matter).
        let back = || -> usize {
            if b[0] != b'-' {
                return 0;
            }
            inner[1..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .fold(0usize, |n, d| {
                    n.saturating_mul(10).saturating_add((d - b'0') as usize)
                })
        };
        let first = b[0];
        // What follows the first character (`.` stops at a newline).
        let rest = &inner[inner.chars().next()?.len_utf8()..];
        if kind == 'k' {
            let name_start = !first.is_ascii_digit() && first != b'-';
            if name_start && !rest.contains(['+', '-']) {
                return Some(0);
            }
            if number(0) == Some(b.len()) {
                return Some(0);
            }
            if first == b'-' && number(1) == Some(b.len()) {
                return Some(back());
            }
            // `[+-]\d+` at the end.
            let rec = |from: usize| {
                b.get(from).is_some_and(|c| matches!(c, b'+' | b'-'))
                    && b.len() > from + 1
                    && b[from + 1..].iter().all(is_digit)
            };
            if name_start && !rest.contains('\n') {
                let last = inner.rfind(['+', '-']).unwrap_or(0);
                if last > 0 && rec(last) {
                    return Some(0);
                }
            }
            let from = usize::from(first == b'-');
            if number(from).is_some_and(rec) {
                return Some(back());
            }
            None
        } else {
            if !first.is_ascii_digit() && first != b'+' && first != b'-' && !rest.contains('\n') {
                return Some(0);
            }
            if inner == "0" || number(0) == Some(b.len()) {
                return Some(0);
            }
            if matches!(first, b'+' | b'-') && number(1).is_some() {
                return Some(back());
            }
            None
        }
    }

    fn is_space(c: char) -> bool {
        matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r')
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Target {
        /// No non-decorative expression yet: a quantifier raises.
        None,
        Some,
        /// An options switch (`(?x)`), which a quantifier can't take.
        Switch,
    }

    struct Frame {
        /// The last non-decorative expression of the current sequence.
        target: Target,
        /// The group is an options switch.
        switch: bool,
    }

    impl Frame {
        fn new(switch: bool) -> Frame {
            Frame {
                target: Target::None,
                switch,
            }
        }
    }

    struct Scanner<'a> {
        s: &'a [char],
        u: &'a Units,
        /// The literal run being scanned holds a unit that is not UTF-8:
        /// a quantifier on it makes the lexer's `break_literal_run` raise.
        run_bad: bool,
        i: usize,
        shift: usize,
        last_ascii: bool,
        free_spacing: bool,
        spacing_stack: Vec<(bool, i64)>,
        group_depth: i64,
        conditional_stack: Vec<i64>,
        captures: usize,
        frames: Vec<Frame>,
        tree: Tree,
        /// Last scanner token was a codepoint list with a space.
        prev_cp_list_space: bool,
        set_depth: usize,
        /// Type of the previous token inside a set.
        prev_set: Tok,
        prev_was_open: bool,
    }

    /// The direct children of every set and range in the parsed tree, or
    /// `None` when `Regexp::Parser.parse` raises. `last_byte_ascii`: the
    /// pattern's last byte is ASCII (see `emit_meta_control_sequence`).
    pub fn set_children(u: &Units, extended: bool) -> Option<Vec<Vec<Elem>>> {
        let mut sc = Scanner {
            s: &u.chars,
            u,
            run_bad: false,
            i: 0,
            shift: 0,
            last_ascii: u.last_ascii,
            free_spacing: extended,
            spacing_stack: vec![(extended, 0)],
            group_depth: 0,
            conditional_stack: vec![],
            captures: 0,
            frames: vec![Frame::new(false)],
            tree: Tree {
                nodes: vec![],
                nesting: vec![],
                roots: vec![],
            },
            prev_cp_list_space: false,
            set_depth: 0,
            prev_set: Tok::Other,
            prev_was_open: false,
        };
        sc.main()?;
        if sc.group_depth > 0 || sc.set_depth > 0 {
            return None;
        }
        Some(sc.tree.groups())
    }

    impl Scanner<'_> {
        fn at(&self, k: usize) -> Option<char> {
            self.s.get(k).copied()
        }
        fn target(&mut self) {
            self.frames.last_mut().unwrap().target = Target::Some;
        }
        fn quantifier(&mut self) -> Option<()> {
            if self.frames.last().unwrap().target != Target::Some || self.run_bad {
                return None;
            }
            if self.prev_cp_list_space {
                self.shift += 3;
            }
            self.prev_cp_list_space = false;
            Some(())
        }
        fn main(&mut self) -> Option<()> {
            while let Some(c) = self.at(self.i) {
                let start = self.i;
                let mut cp_list_space = false;
                let mut literal = false;
                match c {
                    '[' => {
                        self.target();
                        self.i += 1;
                        self.set(start)?;
                    }
                    '\\' => {
                        self.target();
                        cp_list_space = self.main_escape()?;
                    }
                    '(' => self.group_open()?,
                    ')' => {
                        self.i += 1;
                        self.group_depth -= 1;
                        if self.conditional_stack.last() == Some(&(self.group_depth + 1)) {
                            self.conditional_stack.pop();
                        } else if self.group_depth >= 0 {
                            if self.spacing_stack.len() > 1
                                && self.spacing_stack.last().unwrap().1 == self.group_depth + 1
                            {
                                self.spacing_stack.pop();
                                self.free_spacing = self.spacing_stack.last().unwrap().0;
                            }
                        } else {
                            return None;
                        }
                        let closed = self.frames.pop()?;
                        self.frames.last_mut()?.target = if closed.switch {
                            Target::Switch
                        } else {
                            Target::Some
                        };
                    }
                    '|' => {
                        self.i += 1;
                        self.frames.last_mut().unwrap().target = Target::None;
                    }
                    '?' | '*' | '+' => {
                        self.i += 1;
                        if matches!(self.at(self.i), Some('?' | '+')) {
                            self.i += 1;
                        }
                        self.quantifier()?;
                        continue;
                    }
                    '{' => {
                        if let Some(end) = self.interval(start) {
                            self.i = end;
                            self.quantifier()?;
                            continue;
                        }
                        self.i += 1;
                        self.target();
                        literal = true;
                    }
                    '#' if self.free_spacing => {
                        while let Some(c) = self.at(self.i) {
                            self.i += 1;
                            if c == '\n' {
                                break;
                            }
                        }
                    }
                    c if is_space(c) && self.free_spacing => {
                        while self.at(self.i).is_some_and(is_space) {
                            self.i += 1;
                        }
                    }
                    _ => {
                        match self.u.bad[start] {
                            // A lone byte is a scan error outside sets.
                            1 => return None,
                            2 => self.run_bad = true,
                            _ => {}
                        }
                        self.i += 1;
                        self.target();
                        literal = !matches!(c, '.' | '^' | '$');
                    }
                }
                if !literal {
                    self.run_bad = false;
                }
                self.prev_cp_list_space = cp_list_space;
            }
            Some(())
        }

        fn interval(&self, start: usize) -> Option<usize> {
            let mut k = start + 1;
            let d1 = self.digits(&mut k);
            let mut comma = false;
            if self.at(k) == Some(',') {
                comma = true;
                k += 1;
            }
            let d2 = if comma { self.digits(&mut k) } else { 0 };
            if self.at(k) != Some('}') || (d1 == 0 && d2 == 0) {
                return None;
            }
            k += 1;
            if self.at(k) == Some('?') {
                k += 1;
            }
            Some(k)
        }

        fn digits(&self, k: &mut usize) -> usize {
            let st = *k;
            while self.at(*k).is_some_and(|c| c.is_ascii_digit()) {
                *k += 1;
            }
            *k - st
        }

        fn group_open(&mut self) -> Option<()> {
            let s = self.s;
            let i = self.i;
            self.group_depth += 1;
            if self.at(i + 1) != Some('?') {
                self.i += 1;
                self.captures += 1;
                self.frames.push(Frame::new(false));
                return Some(());
            }
            match self.at(i + 2) {
                Some('#') => {
                    // Comment: up to the first `)`.
                    let mut k = i + 3;
                    while self.at(k).is_some_and(|c| c != ')') {
                        k += 1;
                    }
                    self.at(k)?;
                    self.i = k + 1;
                    self.group_depth -= 1;
                }
                Some('(') => {
                    // Conditional: `(?(cond)`.
                    let mut k = i + 3;
                    while self.at(k).is_some_and(|c| c != ')') {
                        k += 1;
                    }
                    self.at(k)?;
                    let cond: String = s[i + 3..k].iter().collect();
                    // Bytes that are not UTF-8 make its regexps raise
                    // `ArgumentError`, in names as in references.
                    if !cond.chars().any(|c| c != '0') || self.u.any_bad(i + 3, k) {
                        return None;
                    }
                    self.conditional_stack.push(self.group_depth);
                    self.i = k + 1;
                    self.frames.push(Frame::new(false));
                }
                Some(':' | '>' | '~' | '=' | '!') => {
                    self.i = i + 3;
                    self.frames.push(Frame::new(false));
                }
                Some('<') if matches!(self.at(i + 3), Some('=' | '!')) => {
                    self.i = i + 4;
                    self.frames.push(Frame::new(false));
                }
                Some(q @ ('<' | '\'')) => {
                    let close = if q == '<' { '>' } else { '\'' };
                    let mut k = i + 3;
                    while self.at(k).is_some_and(|c| c != close) {
                        k += 1;
                    }
                    self.at(k)?;
                    if k == i + 3 || self.u.any_bad(i + 3, k) {
                        return None;
                    }
                    self.i = k + 1;
                    self.captures += 1;
                    self.frames.push(Frame::new(false));
                }
                _ => {
                    // Options: `(?` [^!#'():<=>~]+ `:`?, a switch without
                    // the `:` (whatever follows, even a `#`, is scanned
                    // after it).
                    let mut k = i + 2;
                    while self.at(k).is_some_and(|c| !"!#'():<=>~".contains(c)) {
                        k += 1;
                    }
                    let local = self.at(k) == Some(':');
                    let body: String = s[i + 2..k].iter().collect();
                    if body.is_empty() || body.chars().any(|c| !"-mixdau".contains(c)) {
                        return None;
                    }
                    if let Some(p) = body.find('-')
                        && body[p..].chars().any(|c| "dau".contains(c))
                    {
                        return None;
                    }
                    let positive: String =
                        body.chars().take_while(|c| "mixdau".contains(*c)).collect();
                    let negative = body.rsplit('-').next().filter(|_| body.contains('-'));
                    if positive.contains('x') {
                        self.free_spacing = true;
                    }
                    if negative.is_some_and(|n| n.contains('x')) {
                        self.free_spacing = false;
                    }
                    if local {
                        self.spacing_stack
                            .push((self.free_spacing, self.group_depth));
                        self.i = k + 1;
                    } else {
                        self.spacing_stack.last_mut().unwrap().0 = self.free_spacing;
                        self.i = k;
                    }
                    self.frames.push(Frame::new(!local));
                }
            }
            Some(())
        }

        /// An escape outside sets; returns whether it was a codepoint list
        /// with a space.
        fn main_escape(&mut self) -> Option<bool> {
            let i = self.i;
            let c = self.at(i + 1)?;
            match c {
                'k' | 'g' if matches!(self.at(i + 2), Some('<' | '\'')) => {
                    let close = if self.at(i + 2) == Some('<') {
                        '>'
                    } else {
                        '\''
                    };
                    let mut k = i + 3;
                    while self.at(k).is_some_and(|c| c != close) {
                        k += 1;
                    }
                    if self.at(k).is_none() || k == i + 3 || self.u.any_bad(i + 3, k) {
                        return None;
                    }
                    let inner: String = self.s[i + 3..k].iter().collect();
                    let back = relative_back(c, &inner)?;
                    // `assign_effective_number`: a relative reference must
                    // land on a group opened before it.
                    if back > self.captures {
                        return None;
                    }
                    self.i = k + 1;
                    Some(false)
                }
                _ => self.escape(i, false),
            }
        }

        /// The generic escape sequence at `i` (the backslash); inside sets
        /// it also emits the token.
        fn escape(&mut self, i: usize, in_set: bool) -> Option<bool> {
            let c = self.at(i + 1)?;
            let mut end = i + 2;
            let mut cp_space = false;
            match c {
                'p' | 'P' if self.at(i + 2) == Some('{') => {
                    // The `unicode_property` machine: `{`, `^`?, then name
                    // characters up to `}`. Any other character leaves a
                    // literal `\p`; the end of the pattern raises.
                    let mut k = i + 3;
                    if self.at(k) == Some('^') {
                        k += 1;
                    }
                    let body_start = k;
                    while let Some(c) = self.at(k) {
                        if c.is_ascii_alphanumeric()
                            || is_space(c)
                            || matches!(c, '_' | '-' | '.' | '=')
                        {
                            k += 1;
                        } else {
                            break;
                        }
                    }
                    match self.at(k) {
                        None => return None,
                        Some('}') if k > body_start => {
                            let name: String = self.s[i + 3..k]
                                .iter()
                                .filter(|c| !matches!(c, '^' | '_' | '-') && !is_space(**c))
                                .map(|c| c.to_ascii_lowercase())
                                .collect();
                            if !PROPERTIES.split_whitespace().any(|p| p == name) {
                                return None;
                            }
                            end = k + 1;
                        }
                        Some(_) => {}
                    }
                }
                'u' => {
                    if self.at(i + 2) == Some('{') {
                        let mut k = i + 3;
                        let mut groups = 0;
                        loop {
                            let st = k;
                            while self.at(k).is_some_and(|c| c.is_ascii_hexdigit()) {
                                k += 1;
                            }
                            if k == st || k - st > 6 {
                                return None;
                            }
                            groups += 1;
                            match self.at(k) {
                                Some('}') => break,
                                Some(c) if is_space(c) => k += 1,
                                _ => return None,
                            }
                        }
                        cp_space = groups > 1;
                        end = k + 1;
                    } else {
                        for k in i + 2..i + 6 {
                            if !self.at(k)?.is_ascii_hexdigit() {
                                return None;
                            }
                        }
                        end = i + 6;
                    }
                }
                'x' => match self.at(i + 2) {
                    Some(h) if h.is_ascii_hexdigit() => {
                        end = if self.at(i + 3).is_some_and(|h| h.is_ascii_hexdigit()) {
                            i + 4
                        } else {
                            i + 3
                        };
                    }
                    _ => return None,
                },
                'c' | 'C' | 'M' => {
                    let mut k = i + 1;
                    let meta = c == 'M';
                    let adv = |k: &mut usize, s: &Self, lead: char| -> Option<()> {
                        match lead {
                            'c' => *k += 1,
                            _ => {
                                if s.at(*k + 1) != Some('-') {
                                    return None;
                                }
                                *k += 2;
                            }
                        }
                        Some(())
                    };
                    adv(&mut k, self, c)?;
                    if meta {
                        if self.at(k) == Some('\\')
                            && (self.at(k + 1) == Some('c')
                                || (self.at(k + 1) == Some('C') && self.at(k + 2) == Some('-')))
                        {
                            k += 1;
                            let l = self.at(k).unwrap();
                            adv(&mut k, self, l)?;
                        }
                    } else if self.at(k) == Some('\\')
                        && self.at(k + 1) == Some('M')
                        && self.at(k + 2) == Some('-')
                    {
                        k += 3;
                    }
                    if self.at(k) == Some('\\') && self.at(k + 1).is_some() {
                        k += 1;
                    }
                    // Ragel's `any` is one byte: a non-ASCII character
                    // leaves a stray continuation byte, a scan error.
                    if !self.at(k)?.is_ascii() || !self.last_ascii {
                        return None;
                    }
                    end = k + 1;
                }
                _ => {}
            }
            if in_set {
                self.leaf(i, end);
            }
            self.i = end;
            Some(cp_space)
        }

        fn leaf(&mut self, b: usize, e: usize) {
            let u = self.u;
            self.token(Tok::Other, u.text(b, e), u.pos[e] - u.pos[b], b);
        }

        /// A set token of ASCII `text` at unit `b`.
        fn set_token(&mut self, tok: Tok, text: &str, b: usize) {
            self.token(tok, text.as_bytes(), text.len(), b);
        }

        fn token(&mut self, tok: Tok, text: &[u8], width: usize, b: usize) {
            let ts = self.u.pos[b] + self.shift;
            self.tree.token(tok, text, width, ts);
            self.prev_was_open = tok == Tok::Open;
            self.prev_set = tok;
        }

        /// Scans a set whose `[` is at `start` (already consumed).
        fn set(&mut self, start: usize) -> Option<()> {
            self.set_depth += 1;
            self.set_token(Tok::Open, "[", start);
            loop {
                let i = self.i;
                let c = self.at(i)?;
                match c {
                    ']' => {
                        self.i += 1;
                        self.set_token(Tok::Close, "]", i);
                        self.set_depth -= 1;
                        return Some(());
                    }
                    '-' if self.at(i + 1) == Some(']') => {
                        self.set_token(Tok::Other, "-", i);
                        self.i += 2;
                        self.set_token(Tok::Close, "]", i + 1);
                        self.set_depth -= 1;
                        return Some(());
                    }
                    '-' if self.at(i + 1) == Some('&') && self.at(i + 2) == Some('&') => {
                        self.set_token(Tok::Other, "-", i);
                        self.set_token(Tok::Intersection, "&&", i + 1);
                        self.i += 3;
                    }
                    '^' => {
                        self.i += 1;
                        if self.prev_was_open {
                            self.set_token(Tok::Negate, "^", i);
                        } else {
                            self.set_token(Tok::Other, "^", i);
                        }
                    }
                    '-' => {
                        self.i += 1;
                        if self.prev_set == Tok::Other {
                            self.set_token(Tok::Range, "-", i);
                        } else {
                            self.set_token(Tok::Other, "-", i);
                        }
                    }
                    '&' if self.at(i + 1) == Some('&') => {
                        self.i += 2;
                        self.set_token(Tok::Intersection, "&&", i);
                    }
                    '\\' => {
                        let n = self.at(i + 1)?;
                        if ('0'..='7').contains(&n) {
                            let mut k = i + 2;
                            while k < i + 4 && self.at(k).is_some_and(|c| ('0'..='7').contains(&c))
                            {
                                k += 1;
                            }
                            self.leaf(i, k);
                            self.i = k;
                        } else {
                            self.escape(i, true)?;
                        }
                    }
                    '[' => {
                        if self.at(i + 1) == Some(':') {
                            let mut k = i + 2;
                            while self.at(k).is_some_and(|c| c != '[' && c != ']') {
                                k += 1;
                            }
                            if self.at(k) == Some(']') && k >= i + 3 && self.at(k - 1) == Some(':')
                            {
                                let name: String = self.s[i + 2..k - 1].iter().collect();
                                let name = name.strip_prefix('^').unwrap_or(&name);
                                if !POSIX.contains(&name) {
                                    return None;
                                }
                                self.leaf(i, k + 1);
                                self.i = k + 1;
                                continue;
                            }
                        }
                        self.i += 1;
                        self.set(i)?;
                    }
                    _ => {
                        self.i += 1;
                        self.leaf(i, i + 1);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::rp::{Units, set_children};

    type Dups = Option<Vec<(Vec<u8>, usize, usize)>>;

    /// The repeated set children `Regexp::Parser.parse(p, options:)` gives
    /// for the bytes `p` (`to_s`, `ts`, `ts + full_length`), or `None` when
    /// it raises.
    fn dups(p: impl AsRef<[u8]>, x: bool) -> Dups {
        let u = Units::new(p.as_ref());
        let source: String = u.chars.iter().collect();
        super::super::lint_out_of_range_regexp_ref::capture_counts(&source, x)?;
        let groups = set_children(&u, x)?;
        let mut out = vec![];
        for g in groups {
            let mut seen: Vec<Vec<u8>> = vec![];
            for e in g {
                if seen.contains(&e.text) {
                    out.push((e.text.clone(), e.ts, e.te));
                }
                seen.push(e.text);
            }
        }
        out.sort_by_key(|d| (d.1, d.2));
        Some(out)
    }

    fn some(v: &[(&str, usize, usize)]) -> Dups {
        Some(
            v.iter()
                .map(|&(t, b, e)| (t.as_bytes().to_vec(), b, e))
                .collect(),
        )
    }

    fn some_b(v: &[(&[u8], usize, usize)]) -> Dups {
        Some(v.iter().map(|&(t, b, e)| (t.to_vec(), b, e)).collect())
    }

    /// Patterns from binary-encoded files (checked against the gem on
    /// binary strings).
    #[test]
    fn bytes_that_are_not_utf8() {
        // Distinct lone bytes differ; equal ones repeat.
        assert_eq!(dups(b"[\xff\xfe]", false), some(&[]));
        assert_eq!(dups(b"[\xff\xff]a", false), some_b(&[(&b"\xff"[..], 2, 3)]));
        // A UTF-8 sequence is one character...
        assert_eq!(
            dups(b"[\xc3\xa9\xc3\xa9]", false),
            some_b(&[(&b"\xc3\xa9"[..], 2, 3)])
        );
        // ... a scanner character that is not UTF-8 counts its bytes.
        assert_eq!(
            dups(b"[\xed\xa0\x80\xed\xa0\x80a]", false),
            some_b(&[(&b"\xed\xa0\x80"[..], 4, 7)])
        );
        // A lone byte outside a set is a scan error.
        assert_eq!(dups(b"\xff[aa]", false), None);
        assert_eq!(dups(b"\\\xff[aa]", false), some(&[("a", 4, 5)]));
        // A quantified literal run that is not UTF-8 raises.
        assert_eq!(dups(b"\xed\xa0\x80[aa]", false), some(&[("a", 5, 6)]));
        assert_eq!(dups(b"\xed\xa0\x80*[aa]", false), None);
        assert_eq!(dups(b"[\\c\xff]", false), None);
        assert_eq!(dups(b"(?<\xff>a)[aa]", false), None);
        // Supplementary-plane characters are characters like any other, and
        // U+FFFD differs from a byte that is not UTF-8.
        assert_eq!(dups("[aa]\u{F0000}", false), some(&[("a", 2, 3)]));
        assert_eq!(
            dups("[\u{F0000}\u{F0000}]", false),
            some(&[("\u{F0000}", 2, 3)])
        );
        assert_eq!(dups("[\u{F0000}\u{F0001}]", false), some(&[]));
        assert_eq!(dups("\u{F0000}*[aa]", false), some(&[("a", 4, 5)]));
        assert_eq!(dups(b"[\xef\xbf\xbd\xff]", false), some(&[]));
        assert_eq!(
            dups(b"[\xff\xef\xbf\xbd\xef\xbf\xbd]", false),
            some(&[("\u{FFFD}", 3, 4)])
        );
    }

    #[test]
    fn basics() {
        assert_eq!(dups("[xyx]", false), some(&[("x", 3, 4)]));
        assert_eq!(dups("[0-9x0-9]", false), some(&[("0-9", 5, 8)]));
        assert_eq!(dups("[a-a]", false), some(&[("a", 3, 4)]));
        assert_eq!(dups("[aa&&b]", false), some(&[]));
        assert_eq!(dups("[\\0\\08]", false), some(&[("\\0", 3, 5)]));
        assert_eq!(dups("[[:foo:]]", false), None);
        assert_eq!(dups("[\\p{Foo}aa]", false), None);
        assert_eq!(dups("[\\p{Hira}aa]", false), some(&[("a", 10, 11)]));
        // A quantified codepoint list shifts later offsets by 3.
        assert_eq!(dups("\\u{61 62}*[oo]", false), some(&[("o", 15, 16)]));
        assert_eq!(dups("a(?i)*[bb]", false), None);
        assert_eq!(dups("(?im#[a-])[aa]", false), some(&[("a", 12, 13)]));
        assert_eq!(dups("\\k<-1>[aa]", false), None);
        assert_eq!(dups("(a)\\k<-1>[aa]", false), some(&[("a", 11, 12)]));
        assert_eq!(dups("[\\x{41}aa]", false), None);
        assert_eq!(dups("[\\C-\u{e9}aa]", false), None);
    }

    /// Cases checked against regexp_parser 2.13.4 (random patterns).
    #[test]
    fn matches_regexp_parser() {
        #[allow(clippy::type_complexity)]
        let cases: &[(&str, bool, Option<&[(&str, usize, usize)]>)] = &[
            ("\\081\\ey[:alpha]xbあxb--\\z", true, Some(&[("a", 13, 14)])),
            (
                "[\\K\\^xxx\\^\\p{^Greek}]",
                false,
                Some(&[("x", 6, 7), ("x", 7, 8), ("\\^", 8, 10)]),
            ),
            ("-a[:word:]a", false, Some(&[(":", 8, 9)])),
            (
                "[1\\u{41 42}a\\k<n>\\p{a!}\\&\\w\\p{^Greek}\\A\\p{Alpha}]",
                false,
                Some(&[("a", 20, 21)]),
            ),
            (
                "[\\p{In_Basic_Latin}\\C-a(?!(?#c)]",
                true,
                Some(&[("(", 26, 27), ("?", 27, 28)]),
            ),
            (
                "[-(?x:2-\\M-\\caa\\-ax\\c{}\\P{l}-^]",
                false,
                Some(&[("a", 17, 18), ("x", 18, 19)]),
            ),
            ("b-- \\[c1-y\\n[\\p{Alpha}a", false, None),
            ("[\\p{L}\\u{41 42}(?<>b\\c\\M-ac2\\M-\\ca\\B", false, None),
            ("2c{}y\\. bb[:alpha]ca1b", false, Some(&[("a", 16, 17)])),
            (
                "^b]aaé[:word:]xya*?y\\u0041b]",
                false,
                Some(&[(":", 12, 13)]),
            ),
            ("b\\k<1>[:alpha]]", false, Some(&[("a", 12, 13)])),
            (
                "\\M-\\ca[:^digit:]\\p{^Greek}]",
                false,
                Some(&[("i", 12, 13), (":", 14, 15)]),
            ),
            ("[\\07\\M-\\C-a\\ea(?x:a{12]", false, Some(&[("a", 18, 19)])),
            (
                "[あ\\u{41}cxc(?:x]",
                false,
                Some(&[("c", 10, 11), ("x", 14, 15)]),
            ),
            ("[[:word:]-[[:alpha:]\\k<n>++\\x4\\K-{a😀{}]", false, None),
            ("-\\M-\\ca^(?=-&&", true, None),
            ("(?#c)[a-z0-9a-z]", false, Some(&[("a-z", 12, 15)])),
            (
                "(?x)[\\w\\w]\\ \\C-a{,}(?-x)a-b\\k<n>é](?<!a)",
                false,
                Some(&[("\\w", 7, 9)]),
            ),
            ("[a\\-a]a-\\u{62}\\9", true, Some(&[("a", 4, 5)])),
            ("[\\]](?=)[a-b-c]{,2}[aa]", true, Some(&[("a", 21, 22)])),
            (
                "[\\n\\n]?[a-z0-9a-z]#c\\n)\\xE3\\x81\\x82(?(<1>)(",
                true,
                Some(&[("\\n", 3, 5), ("a-z", 14, 17)]),
            ),
            ("[\\-\\-]é", true, Some(&[("\\-", 3, 5)])),
            ("\\#\\ [", false, None),
            ("\\R(?('n')]\\uZZ(?'n'\\g<n>(?('n')(?-x)", true, None),
            ("{é😀(?a)[\\d\\d]\\t", false, Some(&[("\\d", 10, 12)])),
            ("\\cA(?#)][ああ]&&]", true, Some(&[("あ", 10, 11)])),
            ("\\0[aa]", true, Some(&[("a", 4, 5)])),
            (
                "[éé]\\x7Fa-\\u{62}[[a][a]]",
                true,
                Some(&[("é", 2, 3), ("[a]", 20, 23)]),
            ),
            ("[aa]a-b\\p{Hira}", false, Some(&[("a", 2, 3)])),
            ("[aa](?-x)\\G", false, Some(&[("a", 2, 3)])),
            ("\\h(?(0)\\u{61 62 63}{2}(?(+1)", false, None),
            ("(?-x)(?<1n>\\(?<-n>(?(-1)", true, None),
            (
                "[\\B\\s|\\p{L}]?-[:^alpha:]\\S\\1",
                true,
                Some(&[("a", 21, 22), (":", 22, 23)]),
            ),
            (
                "[\\A{2}\\u{61}\\[\\]\\u0061(?-x:{2}^|]",
                true,
                Some(&[("{", 27, 28), ("2", 28, 29), ("}", 29, 30)]),
            ),
            ("[\\.\\t\\K[\\@\\A]\\t)]", false, Some(&[("\\t", 13, 15)])),
            ("[\\X\\X]", false, Some(&[("\\X", 3, 5)])),
            (
                "[:^alpha:]-]あ[:alpha:]\\1\\z&\\01]]",
                false,
                Some(&[("a", 7, 8), (":", 8, 9), ("a", 19, 20), (":", 20, 21)]),
            ),
            (
                "[:alpha:]#\\n\\u{61 62}*\\q\\é\\\\\\a\\u{61 62}\\-?&&]\\.[:alpha:]",
                true,
                Some(&[("a", 6, 7), (":", 7, 8)]),
            ),
            ("(?x:[]\\t\\é[:alpha:]]", true, None),
            ("\\x61\\K[[\\r[^]\\R[\\h ]", false, None),
            (
                "[-]\\u0061[:alpha:][:alpha:]\\A",
                false,
                Some(&[("a", 15, 16), (":", 16, 17), ("a", 24, 25), (":", 25, 26)]),
            ),
            (
                "[)\\X\\.-][:alpha:]]]",
                true,
                Some(&[("a", 14, 15), (":", 15, 16)]),
            ),
            (
                "[\\G\\-$^\\[\\[\\véb\\z\\X]",
                false,
                Some(&[("\\[", 9, 11)]),
            ),
            (
                "#\\b\\f[:alpha:]-é+",
                false,
                Some(&[("a", 11, 12), (":", 12, 13)]),
            ),
            (
                "[\\[$\\v\\\\\\p{L} \\p{L}\\S\\S(\\v[^]][^]]\\X]",
                false,
                Some(&[("\\p{L}", 14, 19), ("\\S", 21, 23), ("\\v", 24, 26)]),
            ),
            (
                "[[]\\d(?x:[:alpha:](?x)\\e(?x:\\M-aa\\\\\\t😀+\\01 &]",
                true,
                Some(&[
                    ("(", 18, 19),
                    ("?", 19, 20),
                    ("x", 20, 21),
                    ("(", 24, 25),
                    ("?", 25, 26),
                    ("x", 26, 27),
                    (":", 27, 28),
                ]),
            ),
            (
                "[\\@(?x:\\u{61 62}&&](?x:\n\\R[:alpha:]\\b[:^alpha:]]",
                true,
                None,
            ),
            ("[\\]\\1](\\té{2}?(?-x:[]\\b]", true, None),
        ];
        for (p, x, exp) in cases {
            assert_eq!(dups(p, *x), exp.and_then(some), "{p:?} x={x}");
        }
    }
}
