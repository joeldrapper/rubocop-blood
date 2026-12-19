//! `Style/RedundantRegexpEscape`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) walks `node.parsed_tree` (regexp_parser 2.13.4
//! on the regexp's source with interpolations blanked, see
//! `Ext::RegexpNode`) and flags every `:escape` expression whose escaped
//! character (`expr.text[1]`) is not allowed, at `loc.begin.end_pos +
//! expr.ts` (two characters), removing its first character.
//!
//! Parser-vs-Prism mapping (what `with_interpolations_blanked` sees):
//!
//! * `regexp` = RegularExpressionNode, MatchLastLineNode and their
//!   Interpolated* forms. `loc.begin` is the opening (`/`, `%r{`),
//!   `loc.end` the first byte of Prism's closing (which also holds the
//!   flags, Parser's `regopt`).
//! * Parser splits the literal text into one `str` per physical line (after
//!   each newline that is not escaped), and drops a `str` whose value is
//!   empty: one made only of `\`-newline continuations. Its source vanishes
//!   from the parsed text, so later offsets shift (upstream quirk).
//! * `#{}` (EmbeddedStatementsNode) is a `begin` child, blanked to spaces of
//!   its character length. `#@a`/`#@@a`/`#$a` (EmbeddedVariableNode) is an
//!   `ivar`/`cvar`/`gvar`/`nth_ref` child whose source lacks the `#`, so
//!   every later offset is one character early (upstream quirk).
//! * Parser's buffer has CRLF as LF; offsets are characters of that buffer.
//!   The lexer's codepoint-list split before a quantifier (`/\u{61 62}+/`)
//!   shifts every later token by 3 (regexp_parser quirk); offsets past the
//!   regexp's contents land wherever the buffer has them.
//!
//! The [`regexp_tree`] module reproduces regexp_parser's scanner, lexer and
//! parser for reuse by other regexp cops.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};

pub const COP_NAME: &str = "Style/RedundantRegexpEscape";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantRegexpEscape),
    status: super::Status::Verified,
    notes: "Verified 2026-12-05: 0 diffs (offenses, -a, -A) on spec corpus, repos, \
            spec suite, Ruby 2.7/3.4, Prism, CRLF/Shift_JIS/binary edge files; \
            native autocorrect. regexp_parser 2.13.4 emulated (pub mod regexp_tree).",
};

const MSG: &str = "Redundant escape inside regexp literal";

pub struct RedundantRegexpEscape;

impl super::NativeCop for RedundantRegexpEscape {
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
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        let ids = nodes.ids_of_any(&[
            Kind::RegularExpressionNode,
            Kind::InterpolatedRegularExpressionNode,
            Kind::MatchLastLineNode,
            Kind::InterpolatedMatchLastLineNode,
        ]);
        if ids.is_empty() {
            return vec![];
        }
        let buf = regexp_source::Buffer::new(file.source);
        let mut v = Walker {
            buf: &buf,
            offenses: vec![],
            seen: std::collections::HashSet::new(),
        };
        for id in ids {
            v.visit(nodes.node(id));
        }
        for o in &mut v.offenses {
            o.correction_safe = self.safe;
        }
        v.offenses
    }
}

struct Walker<'b, 's> {
    buf: &'b regexp_source::Buffer<'s>,
    offenses: Vec<Offense>,
    seen: std::collections::HashSet<(usize, usize)>,
}

impl Walker<'_, '_> {
    fn check(&mut self, re: &regexp_source::Regexp) {
        let Some(tree) = re.parse() else {
            return;
        };
        let content = re.content_chars(self.buf);
        let delims = re.delimiters(self.buf);
        for id in tree.each_expression() {
            let e = &tree.exprs[id];
            if e.kind != regexp_tree::Kind::Escape {
                continue;
            }
            let within = tree.within_set(id);
            let ch = regexp_tree::char_at(&re.text, e.start + 1);
            let index = e.ts;
            let allowed = ch.is_some_and(|c| allowed_escape(c, index, within, &content, delims));
            if allowed {
                continue;
            }
            let Some((b, m, end)) = re.escape_range(self.buf, index) else {
                continue;
            };
            if !self.seen.insert((b, end)) {
                continue;
            }
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin: b,
                end,
                correctable: true,
                edits: vec![Edit {
                    begin: b,
                    end: m,
                    replacement: vec![],
                    replacement_json: None,
                }],
                ..Default::default()
            });
        }
    }
}

/// `allowed_escape?`; `content` is the regexp's contents as characters.
fn allowed_escape(
    c: char,
    index: usize,
    within: bool,
    content: &[char],
    delims: (Option<char>, Option<char>),
) -> bool {
    if regexp_source::is_alnum(c) {
        return true;
    }
    if " \n[]^\\#".contains(c) || delims.0 == Some(c) || delims.1 == Some(c) {
        return true;
    }
    // requires_escape_to_avoid_interpolation?
    if index > 0 && (c == '@' || c == '$') && content.get(index - 1) == Some(&'#') {
        return true;
    }
    if within {
        c == '-' && !begins_or_ends_with_escaped_hyphen(content, index)
    } else {
        ".*+?{}()|$".contains(c)
    }
}

/// `char_class_begins_or_ends_with_escaped_hyphen?` (Ruby string indexing:
/// a negative index counts from the end).
fn begins_or_ends_with_escaped_hyphen(content: &[char], index: usize) -> bool {
    let at = |i: isize| -> Option<char> {
        let n = content.len() as isize;
        let j = if i < 0 { i + n } else { i };
        if j < 0 || j >= n {
            None
        } else {
            Some(content[j as usize])
        }
    };
    let i = index as isize;
    if at(i + 2) == Some(']') {
        true
    } else if at(i - 1) == Some('[') {
        index < 2 || at(i - 2) != Some('\\')
    } else {
        false
    }
}

impl Walker<'_, '_> {
    /// What the old visitor did for each regexp literal (the walk itself
    /// is the shared one).
    fn visit(&mut self, node: &ruby_prism::Node<'_>) {
        let re = if let Some(node) = node.as_regular_expression_node() {
            regexp_source::Regexp::literal(
                self.buf,
                &node.opening_loc(),
                &node.content_loc(),
                &node.closing_loc(),
            )
        } else if let Some(node) = node.as_match_last_line_node() {
            regexp_source::Regexp::literal(
                self.buf,
                &node.opening_loc(),
                &node.content_loc(),
                &node.closing_loc(),
            )
        } else if let Some(node) = node.as_interpolated_regular_expression_node() {
            regexp_source::Regexp::interpolated(
                self.buf,
                &node.opening_loc(),
                node.parts().iter(),
                &node.closing_loc(),
            )
        } else if let Some(node) = node.as_interpolated_match_last_line_node() {
            regexp_source::Regexp::interpolated(
                self.buf,
                &node.opening_loc(),
                node.parts().iter(),
                &node.closing_loc(),
            )
        } else {
            return;
        };
        self.check(&re);
    }
}

/// A Prism regexp literal as rubocop's `Ext::RegexpNode` sees it: the text
/// it hands regexp_parser and the options, plus the character positions of
/// Parser's buffer that `expr.ts` offsets are added to. Shared by the
/// regexp cops (`super::style_redundant_regexp_escape::regexp_source`).
pub mod regexp_source {
    use super::regexp_tree;
    use crate::source::SourceFile;
    use ruby_prism::{Location, Node};
    use std::borrow::Cow;

    /// Parser's buffer source (CRLF as LF, transcoded to UTF-8), with a map
    /// of each of its bytes back to the raw source.
    pub struct Buffer<'s> {
        pub text: Cow<'s, [u8]>,
        /// `text` byte -> raw byte (one more entry for the end); `None` when
        /// they are the same.
        map: Option<Vec<u32>>,
        /// Binary sources count characters as bytes.
        binary: bool,
    }

    impl<'s> Buffer<'s> {
        pub fn new(source: &'s SourceFile) -> Self {
            let binary = source.encoding().is_binary();
            match source.buffer_source() {
                Some((text, map)) => Buffer {
                    text: Cow::Owned(text),
                    map: Some(map),
                    binary,
                },
                None => Buffer {
                    text: Cow::Borrowed(&source.raw),
                    map: None,
                    binary,
                },
            }
        }

        /// Buffer offset of the raw offset `raw` (the first buffer byte at or
        /// after it).
        pub fn of_raw(&self, raw: usize) -> usize {
            match &self.map {
                None => raw,
                Some(m) => m.partition_point(|&r| (r as usize) < raw),
            }
        }

        /// Raw offset of the buffer offset `b`.
        pub fn to_raw(&self, b: usize) -> usize {
            match &self.map {
                None => b,
                Some(m) => m[b.min(m.len() - 1)] as usize,
            }
        }

        /// Byte length of the buffer character at `b` (at least 1).
        pub fn char_len(&self, b: usize) -> usize {
            if self.binary {
                return 1;
            }
            regexp_tree::utf8_len(&self.text, b).unwrap_or(1)
        }

        /// The buffer character at `b`, as Ruby's `String#[]` gives it.
        pub fn char(&self, b: usize) -> Option<char> {
            if self.binary {
                return self.text.get(b).map(|&c| c as char).filter(char::is_ascii);
            }
            regexp_tree::char_at(&self.text, b)
        }

        /// The buffer offset `n` characters after `b`.
        pub fn advance(&self, mut b: usize, n: usize) -> usize {
            for _ in 0..n {
                if b >= self.text.len() {
                    return b + 1;
                }
                b += self.char_len(b);
            }
            b
        }
    }

    /// One regexp literal.
    pub struct Regexp {
        /// `with_interpolations_blanked`: what regexp_parser parses.
        pub text: Vec<u8>,
        /// The regopt flags (Prism's closing without its delimiter).
        pub flags: Vec<u8>,
        /// Buffer offsets of `loc.begin.end_pos` and `loc.end.begin_pos`.
        pub content_begin: usize,
        pub content_end: usize,
        /// The last byte of `loc.begin` and the first of `loc.end`.
        pub open_delim: u8,
        pub close_delim: u8,
        /// The last [`Regexp::pos`] answer, (index, buffer offset), so that
        /// increasing indexes cost linear time overall.
        cursor: std::cell::Cell<(usize, usize)>,
    }

    impl Regexp {
        /// A regexp without interpolation.
        pub fn literal(
            buf: &Buffer<'_>,
            open: &Location<'_>,
            content: &Location<'_>,
            close: &Location<'_>,
        ) -> Regexp {
            let mut text = vec![];
            let cb = buf.of_raw(content.start() as usize);
            let ce = buf.of_raw(content.end() as usize);
            push_str_parts(&mut text, &buf.text[cb..ce]);
            Regexp::new(buf, open, close, text)
        }

        /// A regexp with `#{}` or `#@var` parts.
        pub fn interpolated<'pr>(
            buf: &Buffer<'_>,
            open: &Location<'_>,
            parts: impl Iterator<Item = Node<'pr>>,
            close: &Location<'_>,
        ) -> Regexp {
            let mut text = vec![];
            for part in parts {
                if let Some(v) = part.as_embedded_variable_node() {
                    let l = v.variable().location();
                    let (b, e) = (buf.of_raw(l.start() as usize), buf.of_raw(l.end() as usize));
                    text.extend_from_slice(&buf.text[b..e]);
                } else if part.as_embedded_statements_node().is_some() {
                    let l = part.location();
                    let (mut b, e) = (buf.of_raw(l.start() as usize), buf.of_raw(l.end() as usize));
                    while b < e {
                        text.push(b' ');
                        b += buf.char_len(b);
                    }
                } else {
                    let l = part.location();
                    let (b, e) = (buf.of_raw(l.start() as usize), buf.of_raw(l.end() as usize));
                    push_str_parts(&mut text, &buf.text[b..e]);
                }
            }
            Regexp::new(buf, open, close, text)
        }

        fn new(
            buf: &Buffer<'_>,
            open: &Location<'_>,
            close: &Location<'_>,
            text: Vec<u8>,
        ) -> Regexp {
            let ob = open.as_slice();
            let cl = close.as_slice();
            Regexp {
                text,
                flags: cl.get(1..).unwrap_or_default().to_vec(),
                content_begin: buf.of_raw(open.end() as usize),
                content_end: buf.of_raw(close.start() as usize),
                open_delim: ob.last().copied().unwrap_or(b'/'),
                close_delim: cl.first().copied().unwrap_or(b'/'),
                cursor: std::cell::Cell::new((0, buf.of_raw(open.end() as usize))),
            }
        }

        /// `RegexpNode#options`: `None` where `OPTIONS.fetch` raises (the
        /// `e`/`s` encoding flags), else whether `x` is on.
        pub fn extended(&self) -> Option<bool> {
            if self.flags.iter().any(|f| !b"ximnuo".contains(f)) {
                return None;
            }
            Some(self.flags.contains(&b'x'))
        }

        /// `node.parsed_tree`.
        pub fn parse(&self) -> Option<regexp_tree::Tree> {
            regexp_tree::parse(&self.text, self.extended()?)
        }

        /// `contents_range(node).source`, as characters.
        pub fn content_chars(&self, buf: &Buffer<'_>) -> Vec<char> {
            let mut out = vec![];
            let mut b = self.content_begin;
            while b < self.content_end {
                out.push(buf.char(b).unwrap_or('\u{FFFD}'));
                b += buf.char_len(b);
            }
            out
        }

        /// `node.delimiters` as characters.
        pub fn delimiters(&self, _buf: &Buffer<'_>) -> (Option<char>, Option<char>) {
            let c = |b: u8| b.is_ascii().then_some(b as char);
            (c(self.open_delim), c(self.close_delim))
        }

        /// The buffer offset `index` characters after `loc.begin.end_pos`
        /// (`buf.advance(content_begin, index)`), resuming from the previous
        /// answer when `index` is not smaller.
        pub fn pos(&self, buf: &Buffer<'_>, index: usize) -> usize {
            let (ci, cb) = self.cursor.get();
            let (ci, cb) = if index >= ci {
                (ci, cb)
            } else {
                (0, self.content_begin)
            };
            let b = buf.advance(cb, index - ci);
            if b <= buf.text.len() {
                self.cursor.set((index, b));
            }
            b
        }

        /// The raw range of the `len` characters `index` characters into the
        /// contents (`loc.begin.end_pos + index`), as (begin, end).
        #[allow(dead_code)] // for the other regexp cops
        pub fn char_range(
            &self,
            buf: &Buffer<'_>,
            index: usize,
            len: usize,
        ) -> Option<(usize, usize)> {
            let b = self.pos(buf, index);
            let e = buf.advance(b, len);
            if e > buf.text.len() {
                return None;
            }
            Some((buf.to_raw(b), buf.to_raw(e)))
        }

        /// `escape_range_at_index`, with the end of its first character:
        /// (begin, after the first character, end) as raw offsets.
        pub fn escape_range(
            &self,
            buf: &Buffer<'_>,
            index: usize,
        ) -> Option<(usize, usize, usize)> {
            let b = self.pos(buf, index);
            let m = buf.advance(b, 1);
            let e = buf.advance(m, 1);
            if e > buf.text.len() {
                return None;
            }
            Some((buf.to_raw(b), buf.to_raw(m), buf.to_raw(e)))
        }
    }

    /// Appends a literal part's source as Parser's `str` children: split
    /// after each unescaped newline, dropping a piece made only of
    /// `\`-newline continuations (its value is empty).
    fn push_str_parts(text: &mut Vec<u8>, src: &[u8]) {
        let mut start = 0;
        let mut i = 0;
        let mut only_cont = true;
        while i < src.len() {
            if src[i] == b'\\' && i + 1 < src.len() {
                if src[i + 1] != b'\n' {
                    only_cont = false;
                }
                i += 2;
                continue;
            }
            only_cont = false;
            if src[i] == b'\n' {
                text.extend_from_slice(&src[start..=i]);
                start = i + 1;
                only_cont = true;
            }
            i += 1;
        }
        if start < src.len() && !only_cont {
            text.extend_from_slice(&src[start..]);
        }
    }

    /// Ruby's `/[[:alnum:]]/` on a UTF-8 character: Alphabetic or `Nd`.
    pub fn is_alnum(c: char) -> bool {
        if c.is_ascii() {
            return c.is_ascii_alphanumeric();
        }
        if c.is_alphabetic() {
            return true;
        }
        let u = c as u32;
        ND.iter().any(|&(a, b)| (a..=b).contains(&u))
    }

    /// Unicode `Nd` ranges (Ruby 3.3's Onigmo tables).
    const ND: &[(u32, u32)] = &[
        (0x30, 0x39),
        (0x660, 0x669),
        (0x6F0, 0x6F9),
        (0x7C0, 0x7C9),
        (0x966, 0x96F),
        (0x9E6, 0x9EF),
        (0xA66, 0xA6F),
        (0xAE6, 0xAEF),
        (0xB66, 0xB6F),
        (0xBE6, 0xBEF),
        (0xC66, 0xC6F),
        (0xCE6, 0xCEF),
        (0xD66, 0xD6F),
        (0xDE6, 0xDEF),
        (0xE50, 0xE59),
        (0xED0, 0xED9),
        (0xF20, 0xF29),
        (0x1040, 0x1049),
        (0x1090, 0x1099),
        (0x17E0, 0x17E9),
        (0x1810, 0x1819),
        (0x1946, 0x194F),
        (0x19D0, 0x19D9),
        (0x1A80, 0x1A89),
        (0x1A90, 0x1A99),
        (0x1B50, 0x1B59),
        (0x1BB0, 0x1BB9),
        (0x1C40, 0x1C49),
        (0x1C50, 0x1C59),
        (0xA620, 0xA629),
        (0xA8D0, 0xA8D9),
        (0xA900, 0xA909),
        (0xA9D0, 0xA9D9),
        (0xA9F0, 0xA9F9),
        (0xAA50, 0xAA59),
        (0xABF0, 0xABF9),
        (0xFF10, 0xFF19),
        (0x104A0, 0x104A9),
        (0x10D30, 0x10D39),
        (0x11066, 0x1106F),
        (0x110F0, 0x110F9),
        (0x11136, 0x1113F),
        (0x111D0, 0x111D9),
        (0x112F0, 0x112F9),
        (0x11450, 0x11459),
        (0x114D0, 0x114D9),
        (0x11650, 0x11659),
        (0x116C0, 0x116C9),
        (0x11730, 0x11739),
        (0x118E0, 0x118E9),
        (0x11950, 0x11959),
        (0x11C50, 0x11C59),
        (0x11D50, 0x11D59),
        (0x11DA0, 0x11DA9),
        (0x11F50, 0x11F59),
        (0x16A60, 0x16A69),
        (0x16AC0, 0x16AC9),
        (0x16B50, 0x16B59),
        (0x1D7CE, 0x1D7FF),
        (0x1E140, 0x1E149),
        (0x1E2F0, 0x1E2F9),
        (0x1E4F0, 0x1E4F9),
        (0x1E950, 0x1E959),
        (0x1FBF0, 0x1FBF9),
    ];
}

/// regexp_parser 2.13.4 (`Regexp::Parser.parse(text, options:)`) on a
/// regexp's text, as rubocop's `parsed_tree` has it: its scanner (the
/// generated Ragel machine), lexer (literal-run and codepoint-list splits
/// before quantifiers, condition merging) and parser (tree building), with
/// every input on which one of them raises giving `None`.
///
/// Positions: [`Expr::start`]/[`Expr::end`] are byte offsets into the
/// parsed text; [`Expr::ts`] is regexp_parser's own `ts`, in characters and
/// including the lexer's codepoint-list shift, which is what rubocop adds to
/// `loc.begin.end_pos`.
///
/// Walk with [`Tree::each_expression`] (`each_expression`, pre-order, root
/// excluded) and [`Expr::children`] (`expressions`).
///
/// The scanner/parser error emulation started from the Lint lane's
/// `Lint/MixedRegexpCaptureTypes` WIP (fuzzed there against regexp_parser).
#[allow(dead_code)] // parts of the API are for the other regexp cops
pub mod regexp_tree {
    /// The kind of a group (`Regexp::Expression::Group::*`, `Assertion::*`).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum GroupKind {
        /// `(...)`
        Capture,
        /// `(?<n>...)`, `(?'n'...)`
        Named,
        /// `(?:...)`; also the implicit group wrapping a quantified target
        /// that gets a second quantifier ([`Expr::implicit`]).
        Passive,
        /// `(?>...)`
        Atomic,
        /// `(?~...)`
        Absence,
        /// `(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`
        Lookahead,
        NegLookahead,
        Lookbehind,
        NegLookbehind,
        /// `(?imx-imx:...)`
        Options,
    }

    impl GroupKind {
        fn capturing(self) -> bool {
            matches!(self, GroupKind::Capture | GroupKind::Named)
        }
    }

    /// An expression's class.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Kind {
        Root,
        Group(GroupKind),
        /// `(?imx-imx)`
        OptionsSwitch,
        /// `(?#...)` (`Group::Comment`, decorative).
        GroupComment,
        /// `:literal` (a run of literal characters, or one in a set).
        Literal,
        /// `:escape` (`EscapeSequence::*`).
        Escape,
        /// `:type` (`\d`, `\s`, `\h`, `\R`, ...).
        CharType,
        /// `:property`/`:nonproperty` (`\p{...}`).
        Property,
        /// `:posixclass` (`[:alpha:]`) / `:nonposixclass` (`[:^alpha:]`).
        PosixClass {
            negated: bool,
        },
        /// `:backref` (`\1`, `\k<n>`, `\g<n>`, ...).
        Backref,
        /// `:anchor` (`^`, `$`, `\A`, `\b`, ...).
        Anchor,
        /// `\K`
        Keep,
        /// `.`
        Dot,
        /// `:free_space` `:whitespace` (x mode).
        WhiteSpace,
        /// `:free_space` `:comment` (x mode `# ...`).
        Comment,
        Alternation,
        Alternative,
        Conditional,
        Condition,
        Branch,
        /// `[...]`; see [`Expr::negative`].
        Set,
        /// `a-z` in a set (`CharacterSet::Range`).
        Range,
        /// `&&` in a set and its sequences.
        Intersection,
        IntersectedSeq,
    }

    impl Kind {
        /// `Expression#type == :set` (sets and their range/intersection parts).
        pub fn set_type(self) -> bool {
            matches!(self, Kind::Set | Kind::Range | Kind::Intersection)
        }

        /// `terminal?` in regexp_parser: no `expressions`.
        pub fn terminal(self) -> bool {
            matches!(
                self,
                Kind::Literal
                    | Kind::Escape
                    | Kind::CharType
                    | Kind::Property
                    | Kind::PosixClass { .. }
                    | Kind::Backref
                    | Kind::Anchor
                    | Kind::Keep
                    | Kind::Dot
                    | Kind::WhiteSpace
                    | Kind::Comment
                    | Kind::Condition
            )
        }

        /// `decorative?`: free space and `(?#...)`.
        pub fn decorative(self) -> bool {
            matches!(self, Kind::WhiteSpace | Kind::Comment | Kind::GroupComment)
        }

        fn seq_op(self) -> bool {
            matches!(self, Kind::Alternation | Kind::Intersection)
        }

        fn sequence(self) -> bool {
            matches!(
                self,
                Kind::Alternative | Kind::Branch | Kind::IntersectedSeq
            )
        }

        /// Pushing into it raises.
        fn rejects_push(self) -> bool {
            self.terminal()
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Mode {
        Greedy,
        /// `??`, `*?`, `{n,m}?` (`reluctant?`/`lazy?`).
        Reluctant,
        /// `?+`, `*+`, `++`.
        Possessive,
    }

    /// `Regexp::Expression::Quantifier`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Quantifier {
        pub mode: Mode,
        pub min: i64,
        /// -1 for no upper bound.
        pub max: i64,
        /// Its text (`+`, `{2,3}?`).
        pub text: String,
        /// Byte range in the parsed text.
        pub start: usize,
        pub end: usize,
        /// regexp_parser's `ts` (characters, lexer shift included).
        pub ts: usize,
    }

    impl Quantifier {
        fn from_text(text: &[u8], start: usize, end: usize, ts: usize) -> Quantifier {
            let t = String::from_utf8_lossy(text).into_owned();
            let num = |d: &[u8]| -> i64 {
                d.iter().fold(0i64, |a, &b| {
                    a.saturating_mul(10).saturating_add(i64::from(b - b'0'))
                })
            };
            let (min, max) = match text[0] {
                b'?' => (0, 1),
                b'*' => (0, -1),
                b'+' => (1, -1),
                _ => {
                    let d1: Vec<u8> = text[1..]
                        .iter()
                        .take_while(|b| b.is_ascii_digit())
                        .copied()
                        .collect();
                    let close = text.iter().position(|&b| b == b'}').unwrap_or(text.len());
                    // `,?(\d*)\}`: the digits right before the `}`.
                    let d2: Vec<u8> = text[..close]
                        .iter()
                        .rev()
                        .take_while(|b| b.is_ascii_digit())
                        .copied()
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .collect();
                    (num(&d1), if d2.is_empty() { -1 } else { num(&d2) })
                }
            };
            let mode = match text[1..].iter().find(|&&b| b == b'?' || b == b'+') {
                Some(b'?') => Mode::Reluctant,
                Some(b'+') => Mode::Possessive,
                _ => Mode::Greedy,
            };
            Quantifier {
                mode,
                min,
                max,
                text: t,
                start,
                end,
                ts,
            }
        }
    }

    /// One expression of the tree.
    #[derive(Clone, Debug)]
    pub struct Expr {
        pub kind: Kind,
        /// Byte range in the parsed text, without the quantifier. For an
        /// implicit group and for sequences, the span of their children.
        pub start: usize,
        pub end: usize,
        /// regexp_parser's `ts` (characters, lexer shift included).
        pub ts: usize,
        /// `expressions`, in order.
        pub children: Vec<usize>,
        pub parent: Option<usize>,
        pub quantifier: Option<Quantifier>,
        /// A set's `negative?` (`[^...]`).
        pub negative: bool,
        /// An implicit passive group (chained quantifiers).
        pub implicit: bool,
        /// For a codepoint list split by the lexer, its text as the lexer
        /// rebuilt it; otherwise `None` (the text is `start..end`).
        pub synthetic_text: Option<Vec<u8>>,
    }

    /// A parsed regexp. `exprs[0]` is the root.
    #[derive(Clone, Debug)]
    pub struct Tree {
        pub exprs: Vec<Expr>,
    }

    impl Tree {
        pub const ROOT: usize = 0;

        /// `each_expression`: every expression below the root, pre-order.
        pub fn each_expression(&self) -> Vec<usize> {
            let mut out = vec![];
            let mut stack: Vec<usize> = self.exprs[0].children.iter().rev().copied().collect();
            while let Some(i) = stack.pop() {
                out.push(i);
                stack.extend(self.exprs[i].children.iter().rev());
            }
            out
        }

        /// Whether `id` sits inside a character set (an ancestor of type
        /// `:set`).
        pub fn within_set(&self, id: usize) -> bool {
            let mut p = self.exprs[id].parent;
            while let Some(i) = p {
                if self.exprs[i].kind.set_type() {
                    return true;
                }
                p = self.exprs[i].parent;
            }
            false
        }

        /// The expression's `text` (bytes of the parsed text `src`).
        pub fn text<'a>(&'a self, src: &'a [u8], id: usize) -> &'a [u8] {
            let e = &self.exprs[id];
            match &e.synthetic_text {
                Some(t) => t,
                None => &src[e.start..e.end],
            }
        }
    }

    /// Parses `src` (`options` has `x` iff `extended`); `None` where
    /// regexp_parser raises.
    pub fn parse(src: &[u8], extended: bool) -> Option<Tree> {
        let mut sc = Scanner::new(src, extended);
        sc.run().ok()?;
        let toks = lex(src, sc.toks);
        build(src, &toks).ok()
    }

    // -----------------------------------------------------------------
    // Scanner
    // -----------------------------------------------------------------

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum T {
        Literal,
        Escape,
        CharType,
        Property,
        Posix(bool),
        Backref,
        /// A relative back-reference or call whose effective number the
        /// parser checks (`assign_effective_number`).
        BackrefRel(i128),
        Anchor,
        Keep,
        Dot,
        WhiteSpace,
        Comment,
        GroupComment,
        Alternation,
        Quantifier,
        Open(GroupKind),
        OptionsSwitch,
        Close,
        CondOpen,
        Condition,
        CondSeparator,
        CondClose,
        SetOpen,
        SetClose,
        SetNegate,
        SetRange,
        SetIntersection,
    }

    #[derive(Clone, Debug)]
    struct Tok {
        t: T,
        start: usize,
        end: usize,
        ts: usize,
        synthetic: Option<Vec<u8>>,
    }

    type Res<T> = Result<T, ()>;

    /// Ragel's `space`.
    fn is_space(c: u8) -> bool {
        matches!(c, b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')
    }

    fn is_nonprint(c: u8) -> bool {
        matches!(c, 0x01..=0x1f | 0x7f)
    }

    fn is_meta(c: u8) -> bool {
        b".\\|{}()[]^$?*+".contains(&c)
    }

    /// Length of the well-formed (by the scanner's `utf8_multibyte`) UTF-8
    /// character at `i`, if a multi-byte one starts there.
    fn mb_len(s: &[u8], i: usize) -> Option<usize> {
        let n = match s.get(i)? {
            0xc2..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf4 => 4,
            _ => return None,
        };
        let cont = s.get(i + 1..i + n)?;
        cont.iter()
            .all(|&c| (0x80..=0xbf).contains(&c))
            .then_some(n)
    }

    /// Byte length of the valid UTF-8 character at `i` (1 for ASCII).
    pub fn utf8_len(s: &[u8], i: usize) -> Option<usize> {
        let c = *s.get(i)?;
        if c < 0x80 {
            return Some(1);
        }
        let n = match c {
            0xc2..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf4 => 4,
            _ => return None,
        };
        let t = s.get(i..i + n)?;
        std::str::from_utf8(t).ok().map(|_| n)
    }

    /// The valid UTF-8 character at `i`, if any.
    pub fn char_at(s: &[u8], i: usize) -> Option<char> {
        let n = utf8_len(s, i)?;
        std::str::from_utf8(&s[i..i + n]).ok()?.chars().next()
    }

    /// A token's text the scanner matches a Ruby regexp against: on invalid
    /// UTF-8 that raises `ArgumentError`.
    fn utf8(text: &[u8]) -> Res<()> {
        std::str::from_utf8(text).map(|_| ()).map_err(|_| ())
    }

    fn find(s: &[u8], from: usize, c: u8) -> Option<usize> {
        s.get(from..)?
            .iter()
            .position(|&b| b == c)
            .map(|i| i + from)
    }

    /// Characters (as `String#length` counts them on UTF-8) in `s`.
    pub fn char_count(s: &[u8]) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < s.len() {
            i += utf8_len(s, i).unwrap_or(1);
            n += 1;
        }
        n
    }

    struct Scanner<'a> {
        s: &'a [u8],
        free_spacing: bool,
        /// `spacing_stack`: (free_spacing, group depth).
        spacing: Vec<(bool, i64)>,
        group_depth: i64,
        set_depth: i64,
        cond_stack: Vec<i64>,
        captures: usize,
        /// `prev_token`: (its type is `:set`, its token is `:open`).
        prev: (bool, bool),
        /// Start of the pending literal run.
        lit: Option<usize>,
        toks: Vec<Tok>,
    }

    impl<'a> Scanner<'a> {
        fn new(s: &'a [u8], extended: bool) -> Self {
            Scanner {
                s,
                free_spacing: extended,
                spacing: vec![(extended, 0)],
                group_depth: 0,
                set_depth: 0,
                cond_stack: vec![],
                captures: 0,
                prev: (false, false),
                lit: None,
                toks: vec![],
            }
        }

        fn lit(&mut self, p: usize) {
            if self.lit.is_none() {
                self.lit = Some(p);
            }
        }

        fn flush(&mut self, at: usize) {
            if let Some(b) = self.lit.take() {
                self.push(T::Literal, b, at);
                self.prev = (false, false);
            }
        }

        fn push(&mut self, t: T, start: usize, end: usize) {
            self.toks.push(Tok {
                t,
                start,
                end,
                ts: 0,
                synthetic: None,
            });
        }

        fn emit(&mut self, t: T, start: usize, end: usize) {
            self.flush(start);
            self.push(t, start, end);
            let set = matches!(
                t,
                T::SetOpen | T::SetClose | T::SetNegate | T::SetRange | T::SetIntersection
            );
            let open = matches!(t, T::SetOpen | T::CondOpen);
            self.prev = (set, open);
        }

        fn run(&mut self) -> Res<()> {
            let mut p = 0;
            while p < self.s.len() {
                p = if self.set_depth > 0 {
                    self.set_step(p)?
                } else {
                    self.main_step(p)?
                };
            }
            if self.group_depth > 0 || self.set_depth > 0 {
                return Err(());
            }
            self.flush(self.s.len());
            Ok(())
        }

        fn main_step(&mut self, p: usize) -> Res<usize> {
            let s = self.s;
            let c = s[p];
            match c {
                b'.' => {
                    self.emit(T::Dot, p, p + 1);
                    Ok(p + 1)
                }
                b'^' | b'$' => {
                    self.emit(T::Anchor, p, p + 1);
                    Ok(p + 1)
                }
                b'|' => {
                    if self.cond_stack.last() == Some(&self.group_depth) {
                        self.emit(T::CondSeparator, p, p + 1);
                    } else {
                        self.emit(T::Alternation, p, p + 1);
                    }
                    Ok(p + 1)
                }
                b'\\' => self.main_backslash(p),
                b']' | b'}' => {
                    self.lit(p);
                    Ok(p + 1)
                }
                b'[' => {
                    self.set_depth += 1;
                    self.emit(T::SetOpen, p, p + 1);
                    Ok(p + 1)
                }
                b'(' => self.open_paren(p),
                b')' => self.close_paren(p),
                b'?' | b'*' | b'+' => {
                    let more = matches!(s.get(p + 1), Some(b'?' | b'+'));
                    let e = p + 1 + usize::from(more);
                    self.emit(T::Quantifier, p, e);
                    Ok(e)
                }
                b'{' => {
                    if let Some(e) = interval(s, p) {
                        self.emit(T::Quantifier, p, e);
                        Ok(e)
                    } else {
                        self.lit(p);
                        Ok(p + 1)
                    }
                }
                b'#' => {
                    if self.free_spacing {
                        let e = find(s, p, b'\n').map_or(s.len(), |i| i + 1);
                        self.emit(T::Comment, p, e);
                        Ok(e)
                    } else {
                        self.lit(p);
                        Ok(p + 1)
                    }
                }
                0 => Err(()),
                _ if is_space(c) || is_nonprint(c) => {
                    let sp = s[p..].iter().take_while(|&&b| is_space(b)).count();
                    let np = s[p..].iter().take_while(|&&b| is_nonprint(b)).count();
                    if np > sp {
                        self.lit(p);
                        Ok(p + np)
                    } else {
                        if self.free_spacing {
                            self.emit(T::WhiteSpace, p, p + sp);
                        } else {
                            self.lit(p);
                        }
                        Ok(p + sp)
                    }
                }
                0x20..=0x7e => {
                    self.lit(p);
                    Ok(p + 1)
                }
                _ => {
                    let n = mb_len(s, p).ok_or(())?;
                    self.lit(p);
                    Ok(p + n)
                }
            }
        }

        fn open_paren(&mut self, p: usize) -> Res<usize> {
            let s = self.s;
            // `>group_opened` fires on the `(` whatever it turns out to open.
            self.group_depth += 1;
            if s.get(p + 1) != Some(&b'?') {
                self.captures += 1;
                self.emit(T::Open(GroupKind::Capture), p, p + 1);
                return Ok(p + 1);
            }
            let simple = |k| Some((k, 3));
            let kind = match s.get(p + 2).copied() {
                Some(b'(') => return self.conditional(p, p + 3),
                Some(b'#') => {
                    let q = find(s, p + 3, b')').ok_or(())?;
                    self.group_depth -= 1;
                    self.emit(T::GroupComment, p, q + 1);
                    return Ok(q + 1);
                }
                Some(b':') => simple(GroupKind::Passive),
                Some(b'>') => simple(GroupKind::Atomic),
                Some(b'~') => simple(GroupKind::Absence),
                Some(b'=') => simple(GroupKind::Lookahead),
                Some(b'!') => simple(GroupKind::NegLookahead),
                Some(q @ (b'<' | b'\'')) => {
                    let close = if q == b'<' { b'>' } else { b'\'' };
                    match s.get(p + 3).copied() {
                        Some(b'=') if q == b'<' => Some((GroupKind::Lookbehind, 4)),
                        Some(b'!') if q == b'<' => Some((GroupKind::NegLookbehind, 4)),
                        None => return Err(()),
                        Some(c) if c == close || c.is_ascii_digit() || c == b'-' => {
                            return Err(());
                        }
                        Some(_) => {
                            let e = find(s, p + 4, close).ok_or(())?;
                            utf8(&s[p..=e])?;
                            self.emit(T::Open(GroupKind::Named), p, e + 1);
                            return Ok(e + 1);
                        }
                    }
                }
                None | Some(b')') => return Err(()),
                Some(_) => return self.options(p),
            };
            let (k, n) = kind.ok_or(())?;
            self.emit(T::Open(k), p, p + n);
            Ok(p + n)
        }

        /// `(?imx-imx)` / `(?imx-imx:`: `group_options` and `emit_options`.
        fn options(&mut self, p: usize) -> Res<usize> {
            let s = self.s;
            let run_end = p
                + 2
                + s[p + 2..]
                    .iter()
                    .take_while(|&&b| !b"!#'():<=>~".contains(&b))
                    .count();
            let colon = s.get(run_end) == Some(&b':');
            let body = &s[p + 2..run_end];
            if body.iter().any(|b| !b"-mixdau".contains(b)) {
                return Err(());
            }
            if let Some(dash) = body.iter().position(|&b| b == b'-')
                && body[dash..].iter().any(|b| b"dau".contains(b))
            {
                return Err(());
            }
            let pos_end = body.iter().position(|&b| b == b'-').unwrap_or(body.len());
            if body[..pos_end].contains(&b'x') {
                self.free_spacing = true;
            }
            if let Some(last_dash) = body.iter().rposition(|&b| b == b'-')
                && body[last_dash..].contains(&b'x')
            {
                self.free_spacing = false;
            }
            if colon {
                self.spacing.push((self.free_spacing, self.group_depth));
                self.emit(T::Open(GroupKind::Options), p, run_end + 1);
                Ok(run_end + 1)
            } else {
                if let Some(last) = self.spacing.last_mut() {
                    last.0 = self.free_spacing;
                }
                self.emit(T::OptionsSwitch, p, run_end);
                Ok(run_end)
            }
        }

        /// `(?(` then the `conditional_expression` machine. The lexer merges
        /// the conditions into the `condition_open` token; when none
        /// follows, the parser gets `condition_open` itself and raises.
        fn conditional(&mut self, p: usize, mut q: usize) -> Res<usize> {
            self.cond_stack.push(self.group_depth);
            self.emit(T::CondOpen, p, q);
            let start = q;
            let mut matched = false;
            while let Some(e) = group_lookup_close(self.s, q) {
                utf8(&self.s[q..e - 1])?;
                if self.s[q..e - 1].iter().all(|&b| b == b'0') {
                    return Err(());
                }
                matched = true;
                q = e;
            }
            if !matched {
                return Err(());
            }
            self.emit(T::Condition, start, q);
            Ok(q)
        }

        fn close_paren(&mut self, p: usize) -> Res<usize> {
            self.group_depth -= 1;
            if self.cond_stack.last() == Some(&(self.group_depth + 1)) {
                self.cond_stack.pop();
                self.emit(T::CondClose, p, p + 1);
            } else if self.group_depth >= 0 {
                if self.spacing.len() > 1
                    && self.spacing.last().map(|l| l.1) == Some(self.group_depth + 1)
                {
                    self.spacing.pop();
                    self.free_spacing = self.spacing.last().is_some_and(|l| l.0);
                }
                self.emit(T::Close, p, p + 1);
            } else {
                return Err(());
            }
            Ok(p + 1)
        }

        fn main_backslash(&mut self, p: usize) -> Res<usize> {
            let s = self.s;
            match s.get(p + 1).copied() {
                None => Err(()),
                Some(b'K') => {
                    self.emit(T::Keep, p, p + 2);
                    Ok(p + 2)
                }
                Some(b'A' | b'b' | b'B' | b'z' | b'Z' | b'G') => {
                    self.emit(T::Anchor, p, p + 2);
                    Ok(p + 2)
                }
                Some(k @ (b'k' | b'g')) => {
                    if let Some(e) = ref_body(s, p + 2) {
                        utf8(&s[p..e])?;
                        let text = &s[p..e];
                        let t = if k == b'k' {
                            classify_ref(text)?
                        } else {
                            classify_call(text)?
                        };
                        self.emit(t, p, e);
                        Ok(e)
                    } else {
                        self.escape(p + 1)
                    }
                }
                Some(_) => self.escape(p + 1),
            }
        }

        /// The `escape_sequence` machine at `q`, just after the backslash.
        fn escape(&mut self, q: usize) -> Res<usize> {
            let s = self.s;
            let c = *s.get(q).ok_or(())?;
            let mut t = T::Escape;
            let end = match c {
                b'1'..=b'9' => {
                    let e = q + s[q..].iter().take_while(|b| b.is_ascii_digit()).count();
                    let digits = &s[q..e];
                    let value = digits.iter().fold(0usize, |a, &b| {
                        a.saturating_mul(10).saturating_add(usize::from(b - b'0'))
                    });
                    if digits.len() == 1 || value <= self.captures {
                        t = T::Backref;
                    } else if !digits.iter().all(|b| (b'0'..=b'7').contains(b)) {
                        // `\` + first digit, then the rest as a literal.
                        self.emit(T::Escape, q - 1, q + 1);
                        self.emit(T::Literal, q + 1, e);
                        self.prev = (false, false);
                        return Ok(e);
                    }
                    e
                }
                b'0' => {
                    q + s[q..]
                        .iter()
                        .take(3)
                        .take_while(|b| (b'0'..=b'7').contains(b))
                        .count()
                }
                _ if is_meta(c) => q + 1,
                b'a' | b'b' | b'e' | b'f' | b'n' | b'r' | b't' | b'v' => q + 1,
                b'u' => codepoint(s, q)?,
                b'x' => {
                    if !s.get(q + 1).is_some_and(u8::is_ascii_hexdigit) {
                        return Err(());
                    }
                    q + 2 + usize::from(s.get(q + 2).is_some_and(u8::is_ascii_hexdigit))
                }
                b'c' => self.meta_control(q, control_tail(s, q + 1)?)?,
                b'C' => {
                    if s.get(q + 1) != Some(&b'-') {
                        return Err(());
                    }
                    self.meta_control(q, control_tail(s, q + 2)?)?
                }
                b'M' => {
                    if s.get(q + 1) != Some(&b'-') {
                        return Err(());
                    }
                    self.meta_control(q, meta_tail(s, q + 2)?)?
                }
                b'd' | b'D' | b'h' | b'H' | b's' | b'S' | b'w' | b'W' | b'R' | b'X' => {
                    t = T::CharType;
                    q + 1
                }
                b'p' | b'P' => {
                    let e = property(s, q)?;
                    if e > q + 1 {
                        t = T::Property;
                    }
                    e
                }
                _ => q + mb_len(s, q).unwrap_or(1),
            };
            self.emit(t, q - 1, end);
            Ok(end)
        }

        /// `emit_meta_control_sequence` checks the last byte of the whole
        /// pattern (`data.last`, signed), not of the sequence.
        fn meta_control(&self, start: usize, end: usize) -> Res<usize> {
            if self.s.last().is_some_and(|&b| b >= 0x80) {
                return Err(());
            }
            // The parser then matches the token's text against a regexp.
            utf8(&self.s[start..end])?;
            Ok(end)
        }

        fn set_step(&mut self, p: usize) -> Res<usize> {
            let s = self.s;
            match s[p] {
                b']' => {
                    self.set_depth -= 1;
                    self.emit(T::SetClose, p, p + 1);
                    Ok(p + 1)
                }
                b'-' => {
                    if s.get(p + 1) == Some(&b']') {
                        self.emit(T::Literal, p, p + 1);
                        self.set_depth -= 1;
                        self.emit(T::SetClose, p + 1, p + 2);
                        Ok(p + 2)
                    } else if s.get(p + 1..p + 3) == Some(b"&&") {
                        self.emit(T::Literal, p, p + 1);
                        self.emit(T::SetIntersection, p + 1, p + 3);
                        Ok(p + 3)
                    } else {
                        if self.prev.0 {
                            self.emit(T::Literal, p, p + 1);
                        } else {
                            self.emit(T::SetRange, p, p + 1);
                        }
                        Ok(p + 1)
                    }
                }
                b'^' => {
                    if self.prev.1 {
                        self.emit(T::SetNegate, p, p + 1);
                    } else {
                        self.emit(T::Literal, p, p + 1);
                    }
                    Ok(p + 1)
                }
                b'&' if s.get(p + 1) == Some(&b'&') => {
                    self.emit(T::SetIntersection, p, p + 2);
                    Ok(p + 2)
                }
                b'\\' => self.set_escape(p + 1),
                b'[' => {
                    if let Some(e) = posix_class(s, p) {
                        let mut name = &s[p + 2..e - 2];
                        let negated = name.first() == Some(&b'^');
                        if negated {
                            name = &name[1..];
                        }
                        if !POSIX_CLASSES.contains(&name) {
                            return Err(());
                        }
                        self.emit(T::Posix(negated), p, e);
                        Ok(e)
                    } else {
                        self.set_depth += 1;
                        self.emit(T::SetOpen, p, p + 1);
                        Ok(p + 1)
                    }
                }
                _ => {
                    let e = p + mb_len(s, p).unwrap_or(1);
                    self.emit(T::Literal, p, e);
                    Ok(e)
                }
            }
        }

        /// The `set_escape_sequence` machine at `q`, just after the backslash.
        fn set_escape(&mut self, q: usize) -> Res<usize> {
            let s = self.s;
            let c = *s.get(q).ok_or(())?;
            if (b'0'..=b'7').contains(&c) {
                let n = s[q..]
                    .iter()
                    .take(3)
                    .take_while(|b| (b'0'..=b'7').contains(b))
                    .count();
                self.emit(T::Escape, q - 1, q + n);
                return Ok(q + n);
            }
            if b"\\[]abefnrtvpPCMcuxdDhHsSwW".contains(&c) {
                return self.escape(q);
            }
            let e = q + mb_len(s, q).unwrap_or(1);
            self.emit(T::Escape, q - 1, e);
            Ok(e)
        }
    }

    const POSIX_CLASSES: &[&[u8]] = &[
        b"alnum", b"alpha", b"ascii", b"blank", b"cntrl", b"digit", b"graph", b"lower", b"print",
        b"punct", b"space", b"upper", b"word", b"xdigit",
    ];

    /// `quantifier_interval` at the `{` at `p`: its end.
    fn interval(s: &[u8], p: usize) -> Option<usize> {
        let digits = |i: usize| {
            s.get(i..)
                .map_or(0, |r| r.iter().take_while(|b| b.is_ascii_digit()).count())
        };
        let d1 = digits(p + 1);
        let mut i = p + 1 + d1;
        if s.get(i) == Some(&b'}') {
            return (d1 > 0).then_some(i + 1);
        }
        if s.get(i) != Some(&b',') {
            return None;
        }
        let d2 = digits(i + 1);
        i += 1 + d2;
        if s.get(i) != Some(&b'}') || (d1 == 0 && d2 == 0) {
            return None;
        }
        Some(i + 1 + usize::from(s.get(i + 1) == Some(&b'?')))
    }

    /// `group_lookup . ')'` at `q` (inside a conditional): its end.
    fn group_lookup_close(s: &[u8], q: usize) -> Option<usize> {
        let e = match *s.get(q)? {
            open @ (b'<' | b'\'') => {
                let close = if open == b'<' { b'>' } else { b'\'' };
                let r = find(s, q + 1, close)?;
                let id = &s[q + 1..r];
                let bad_first: &[u8] = if open == b'<' {
                    b"!=0123456789-"
                } else {
                    b"0123456789-"
                };
                if id.first().is_some_and(|c| bad_first.contains(c)) {
                    return None;
                }
                r + 1
            }
            b'-' | b'0'..=b'9' => {
                let start = q + usize::from(s[q] == b'-');
                let n = s[start..].iter().take_while(|b| b.is_ascii_digit()).count();
                if n == 0 {
                    return None;
                }
                start + n
            }
            _ => return None,
        };
        (s.get(e) == Some(&b')')).then_some(e + 1)
    }

    /// `group_ref_body` at `r` (after `\k` or `\g`): its end.
    fn ref_body(s: &[u8], r: usize) -> Option<usize> {
        let open = *s.get(r)?;
        let (close, bad_first): (u8, &[u8]) = match open {
            b'<' => (b'>', b"!=0123456789->"),
            b'\'' => (b'\'', b"0123456789-'"),
            _ => return None,
        };
        let t = find(s, r + 1, close)?;
        let id = &s[r + 1..t];
        let ok = id.is_empty() || !bad_first.contains(&id[0]) || number_level(id);
        ok.then_some(t + 1)
    }

    /// `-?[0-9]+([+-][0-9]+)?`, the whole of `id`.
    fn number_level(id: &[u8]) -> bool {
        let mut i = usize::from(id.first() == Some(&b'-'));
        let n = id[i..].iter().take_while(|b| b.is_ascii_digit()).count();
        if n == 0 {
            return false;
        }
        i += n;
        if i == id.len() {
            return true;
        }
        if !matches!(id[i], b'+' | b'-') {
            return false;
        }
        let m = id[i + 1..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
        m > 0 && i + 1 + m == id.len()
    }

    /// Digits with at least one non-zero (`0*[1-9]\d*`), the whole of `d`.
    fn nonzero_digits(d: &[u8]) -> bool {
        !d.is_empty() && d.iter().all(u8::is_ascii_digit) && d.iter().any(|&b| b != b'0')
    }

    fn to_int(d: &[u8]) -> i128 {
        d.iter().fold(0i128, |a, &b| {
            a.saturating_mul(10).saturating_add(i128::from(b - b'0'))
        })
    }

    /// The bodies the scanner's `/^\\k(.)...['>]$/` regexps can see in a
    /// `\k<...>`/`\g<...>` token `text`: Ruby's `$` also matches before a
    /// newline, so each `'` or `>` that ends a line ends a candidate body.
    /// (`^` is taken at the start of the text only.)
    fn ref_bodies(text: &[u8]) -> impl Iterator<Item = &[u8]> {
        (4..text.len())
            .filter(move |&j| {
                matches!(text[j], b'\'' | b'>') && (j + 1 == text.len() || text[j + 1] == b'\n')
            })
            .map(move |j| &text[3..j])
    }

    /// The scanner's `\k<...>` classification.
    fn classify_ref(text: &[u8]) -> Res<T> {
        let first_ok = |body: &[u8]| {
            body.first()
                .is_some_and(|c| !c.is_ascii_digit() && *c != b'-')
        };
        let trailing = |body: &[u8]| body.iter().rev().take_while(|b| b.is_ascii_digit()).count();
        // name_ref
        if ref_bodies(text).any(|b| first_ok(b) && !b[1..].iter().any(|c| matches!(c, b'+' | b'-')))
        {
            return Ok(T::Backref);
        }
        // number_ref
        if ref_bodies(text).any(nonzero_digits) {
            return Ok(T::Backref);
        }
        // number_rel_ref
        if let Some(b) =
            ref_bodies(text).find(|b| b.first() == Some(&b'-') && nonzero_digits(&b[1..]))
        {
            return Ok(T::BackrefRel(-to_int(&b[1..])));
        }
        // name_recursion_ref
        if ref_bodies(text).any(|b| {
            let digits = trailing(b);
            let sign = b.len().wrapping_sub(digits + 1);
            first_ok(b)
                && digits > 0
                && b.len() >= digits + 2
                && matches!(b[sign], b'+' | b'-')
                && !b[1..sign].contains(&b'\n')
        }) {
            return Ok(T::Backref);
        }
        // number_recursion_ref
        for b in ref_bodies(text) {
            let digits = trailing(b);
            if digits == 0 || b.len() <= digits {
                continue;
            }
            let sign = b.len() - digits - 1;
            let neg = b.first() == Some(&b'-');
            let lead = b.get(usize::from(neg)..sign).unwrap_or_default();
            if matches!(b[sign], b'+' | b'-') && nonzero_digits(lead) {
                return Ok(if neg {
                    T::BackrefRel(-to_int(lead))
                } else {
                    T::Backref
                });
            }
        }
        Err(())
    }

    /// The scanner's `\g<...>` classification.
    fn classify_call(text: &[u8]) -> Res<T> {
        // name_call
        if ref_bodies(text).any(|b| {
            b.first()
                .is_some_and(|c| !c.is_ascii_digit() && *c != b'+' && *c != b'-')
                && !b[1..].contains(&b'\n')
        }) {
            return Ok(T::Backref);
        }
        // number_call
        if ref_bodies(text).any(|b| b == b"0" || nonzero_digits(b)) {
            return Ok(T::Backref);
        }
        // number_rel_call (anchored at the start only)
        let body = &text[3..];
        if let Some(&sign @ (b'+' | b'-')) = body.first() {
            let rest = &body[1..];
            let zeros = rest.iter().take_while(|&&b| b == b'0').count();
            if rest.get(zeros).is_some_and(|b| (b'1'..=b'9').contains(b)) {
                // `text[/-?\d+/]`: the sign only counts when it is `-`.
                let n = rest.iter().take_while(|b| b.is_ascii_digit()).count();
                let v = to_int(&rest[..n]);
                return Ok(T::BackrefRel(if sign == b'-' { -v } else { v }));
            }
        }
        Err(())
    }

    /// `codepoint_sequence` at the `u` at `q` (`$eof`: any end of input
    /// inside it raises).
    fn codepoint(s: &[u8], q: usize) -> Res<usize> {
        if s.get(q + 1) == Some(&b'{') {
            let mut r = q + 2;
            loop {
                let n = s[r.min(s.len())..]
                    .iter()
                    .take_while(|b| b.is_ascii_hexdigit())
                    .count();
                if n == 0 || n > 6 {
                    return Err(());
                }
                r += n;
                match s.get(r) {
                    Some(b'}') => return Ok(r + 1),
                    Some(&c) if is_space(c) => r += 1,
                    _ => return Err(()),
                }
            }
        }
        let ok = s
            .get(q + 1..q + 5)
            .is_some_and(|d| d.iter().all(u8::is_ascii_hexdigit));
        if ok { Ok(q + 5) } else { Err(()) }
    }

    /// `\?` `any` at `r`, raising when the input ends while the sequence
    /// could still continue (`$eof`).
    fn backslash_any(s: &[u8], r: usize) -> Res<usize> {
        match s.get(r) {
            None => Err(()),
            Some(b'\\') => {
                if r + 1 < s.len() {
                    Ok(r + 2)
                } else {
                    Err(())
                }
            }
            Some(_) => Ok(r + 1),
        }
    }

    /// `control_sequence` after its `c` / `C-`: `(\M-)? \? any`.
    fn control_tail(s: &[u8], r: usize) -> Res<usize> {
        match s.get(r) {
            None => Err(()),
            Some(b'\\') => match s.get(r + 1) {
                None => Err(()),
                Some(b'M') => match s.get(r + 2) {
                    None => Err(()),
                    Some(b'-') => backslash_any(s, r + 3),
                    Some(_) => Ok(r + 2),
                },
                Some(_) => Ok(r + 2),
            },
            Some(_) => Ok(r + 1),
        }
    }

    /// `meta_sequence` after its `M-`: `(\ (c | C-))? \? any`.
    fn meta_tail(s: &[u8], r: usize) -> Res<usize> {
        match s.get(r) {
            None => Err(()),
            Some(b'\\') => match s.get(r + 1) {
                None => Err(()),
                Some(b'c') => backslash_any(s, r + 2),
                Some(b'C') => match s.get(r + 2) {
                    None => Err(()),
                    Some(b'-') => backslash_any(s, r + 3),
                    Some(_) => Ok(r + 2),
                },
                Some(_) => Ok(r + 2),
            },
            Some(_) => Ok(r + 1),
        }
    }

    /// The `unicode_property` machine at the `p`/`P` at `q`.
    fn property(s: &[u8], q: usize) -> Res<usize> {
        if s.get(q + 1) != Some(&b'{') {
            return Ok(q + 1);
        }
        let mut r = q + 2;
        if s.get(r) == Some(&b'^') {
            r += 1;
        }
        let body_start = r;
        while let Some(&c) = s.get(r) {
            if c.is_ascii_alphanumeric() || is_space(c) || matches!(c, b'_' | b'-' | b'.' | b'=') {
                r += 1;
            } else {
                break;
            }
        }
        match s.get(r) {
            None => Err(()),
            Some(b'}') if r > body_start => {
                let name: Vec<u8> = s[q + 2..r]
                    .iter()
                    .filter(|&&b| !(b == b'^' || b == b'_' || b == b'-' || is_space(b)))
                    .map(u8::to_ascii_lowercase)
                    .collect();
                if PROPERTIES
                    .split_whitespace()
                    .any(|p| p.as_bytes() == name.as_slice())
                {
                    Ok(r + 1)
                } else {
                    Err(())
                }
            }
            Some(_) => Ok(q + 1),
        }
    }

    /// `class_posix` at the `[` at `p` (inside a set): its end.
    fn posix_class(s: &[u8], p: usize) -> Option<usize> {
        if s.get(p + 1) != Some(&b':') {
            return None;
        }
        let mut start = p + 2;
        if s.get(start) == Some(&b'^') {
            start += 1;
        }
        let stop = start
            + s[start.min(s.len())..]
                .iter()
                .position(|&b| b == b'[' || b == b']')?;
        // `[^\[\]]*` may take the `^` back, so the closing `:` only has to
        // follow the opening `[:`.
        (s[stop] == b']' && stop >= p + 3 && s[stop - 1] == b':').then_some(stop + 1)
    }

    // -----------------------------------------------------------------
    // Lexer: character positions, and the splits before a quantifier.
    // -----------------------------------------------------------------

    fn lex(src: &[u8], toks: Vec<Tok>) -> Vec<Tok> {
        let mut out: Vec<Tok> = Vec::with_capacity(toks.len());
        let mut shift = 0usize;
        let mut chars = 0usize;
        let mut at = 0usize;
        for mut tok in toks {
            chars += char_count(&src[at..tok.start]);
            at = tok.start;
            let ts = chars;
            if tok.t == T::Quantifier
                && let Some(last) = out.last().cloned()
            {
                if last.t == T::Literal {
                    // `break_literal_run`: the last character on its own.
                    let text = &src[last.start..last.end];
                    let mut i = 0;
                    let mut lastc = 0;
                    while i < text.len() {
                        lastc = i;
                        i += utf8_len(text, i).unwrap_or(1);
                    }
                    if lastc > 0 {
                        let lead_chars = char_count(&text[..lastc]);
                        out.pop();
                        out.push(Tok {
                            end: last.start + lastc,
                            ..last.clone()
                        });
                        out.push(Tok {
                            start: last.start + lastc,
                            ts: last.ts + lead_chars,
                            ..last
                        });
                    }
                } else if last.t == T::Escape
                    && src[last.start..last.end].starts_with(b"\\u{")
                    && last.synthetic.is_none()
                {
                    // `break_codepoint_list`: the last codepoint on its own,
                    // and every later token 3 characters further.
                    let text = &src[last.start..last.end];
                    if let Some(sp) = text.iter().rposition(|&b| b == b' ')
                        && sp > 0
                    {
                        let mut lead = text[..sp].to_vec();
                        lead.push(b'}');
                        let mut tail = b"\\u{".to_vec();
                        tail.extend_from_slice(&text[sp + 1..]);
                        out.pop();
                        out.push(Tok {
                            end: last.start + sp,
                            synthetic: Some(lead),
                            ..last.clone()
                        });
                        out.push(Tok {
                            start: last.start + sp + 1,
                            ts: last.ts + sp + 1,
                            synthetic: Some(tail),
                            ..last
                        });
                        shift += 3;
                    }
                }
            }
            tok.ts = ts + shift;
            out.push(tok);
        }
        out
    }

    // -----------------------------------------------------------------
    // Parser
    // -----------------------------------------------------------------

    struct Builder<'a> {
        src: &'a [u8],
        ex: Vec<Expr>,
        nesting: Vec<usize>,
        node: usize,
        conds: Vec<usize>,
        captures: i128,
    }

    impl Builder<'_> {
        fn add(&mut self, kind: Kind, tok: &Tok) -> usize {
            self.ex.push(Expr {
                kind,
                start: tok.start,
                end: tok.end,
                ts: tok.ts,
                children: vec![],
                parent: None,
                quantifier: None,
                negative: false,
                implicit: false,
                synthetic_text: tok.synthetic.clone(),
            });
            self.ex.len() - 1
        }

        fn k(&self, i: usize) -> Kind {
            self.ex[i].kind
        }

        /// `Subexpression#<<` (plain).
        fn append(&mut self, to: usize, e: usize) {
            self.ex[to].children.push(e);
            self.ex[e].parent = Some(to);
        }

        /// `node << exp`, with each class's override.
        fn push(&mut self, to: usize, e: usize) -> Res<()> {
            let k = self.k(to);
            if k.seq_op() || k == Kind::Conditional {
                let last = *self.ex[to].children.last().ok_or(())?;
                return self.push(last, e);
            }
            if k.rejects_push() || (k == Kind::Range && self.ex[to].children.len() == 2) {
                return Err(());
            }
            self.append(to, e);
            Ok(())
        }

        fn nest(&mut self, e: usize) -> Res<()> {
            self.nesting.push(e);
            self.push(self.node, e)?;
            self.node = e;
            Ok(())
        }

        /// `decrease_nesting`; returns the node it closed.
        fn decrease(&mut self) -> Res<usize> {
            while self.nesting.last().is_some_and(|&n| self.k(n).seq_op()) {
                self.nesting.pop();
                self.node = *self.nesting.last().ok_or(())?;
            }
            self.nesting.pop().ok_or(())?;
            let closed = self.node;
            self.node = *self.nesting.last().ok_or(())?;
            if let Some(&l) = self.ex[self.node].children.last()
                && self.k(l).seq_op()
            {
                self.node = l;
            }
            Ok(closed)
        }

        fn sequence_operation(&mut self, op: Kind, seq: Kind, tok: &Tok) -> Res<()> {
            if self.k(self.node) != op {
                let o = self.add(op, tok);
                let sq = self.add(seq, tok);
                self.append(o, sq);
                let moved = std::mem::take(&mut self.ex[self.node].children);
                for e in moved {
                    self.push(sq, e)?;
                }
                self.nest(o)?;
            }
            let sq = self.add(seq, tok);
            self.append(self.node, sq);
            Ok(())
        }

        fn extract_target(&self, n: usize) -> Res<usize> {
            let t = *self.ex[n]
                .children
                .iter()
                .rev()
                .find(|&&e| !self.k(e).decorative())
                .ok_or(())?;
            if self.k(t).sequence() {
                self.extract_target(t)
            } else {
                Ok(t)
            }
        }

        fn quantifier(&mut self, tok: &Tok) -> Res<()> {
            let mut t = self.extract_target(self.node)?;
            if self.ex[t].quantifier.is_some() {
                let tp = self.ex[t].parent.ok_or(())?;
                let g = self.add(Kind::Group(GroupKind::Passive), tok);
                self.ex[g].implicit = true;
                self.ex[g].ts = self.ex[t].ts;
                self.ex[g].parent = Some(tp);
                self.append(g, t);
                for e in self.ex[tp].children.iter_mut() {
                    if *e == t {
                        *e = g;
                    }
                }
                t = g;
            }
            if self.k(t) == Kind::OptionsSwitch {
                return Err(());
            }
            self.ex[t].quantifier = Some(Quantifier::from_text(
                &self.src[tok.start..tok.end],
                tok.start,
                tok.end,
                tok.ts,
            ));
            Ok(())
        }

        fn add_branch(&mut self, c: usize, tok: &Tok) -> Res<()> {
            let branches = self.ex[c]
                .children
                .iter()
                .filter(|&&e| self.k(e).sequence())
                .count();
            if branches == 2 {
                return Err(());
            }
            let b = self.add(Kind::Branch, tok);
            self.append(c, b);
            Ok(())
        }

        fn leaf(&mut self, kind: Kind, tok: &Tok) -> Res<()> {
            let e = self.add(kind, tok);
            self.push(self.node, e)
        }

        fn token(&mut self, tok: &Tok) -> Res<()> {
            match tok.t {
                T::Literal => self.leaf(Kind::Literal, tok)?,
                T::Escape => self.leaf(Kind::Escape, tok)?,
                T::CharType => self.leaf(Kind::CharType, tok)?,
                T::Property => self.leaf(Kind::Property, tok)?,
                T::Posix(n) => self.leaf(Kind::PosixClass { negated: n }, tok)?,
                T::Backref => self.leaf(Kind::Backref, tok)?,
                T::Anchor => self.leaf(Kind::Anchor, tok)?,
                T::Keep => self.leaf(Kind::Keep, tok)?,
                T::Dot => self.leaf(Kind::Dot, tok)?,
                T::WhiteSpace => self.leaf(Kind::WhiteSpace, tok)?,
                T::Comment => self.leaf(Kind::Comment, tok)?,
                T::GroupComment => self.leaf(Kind::GroupComment, tok)?,
                T::BackrefRel(n) => {
                    if n + self.captures + i128::from(n < 0) <= 0 {
                        return Err(());
                    }
                    self.leaf(Kind::Backref, tok)?;
                }
                T::Alternation => {
                    self.sequence_operation(Kind::Alternation, Kind::Alternative, tok)?
                }
                T::Quantifier => self.quantifier(tok)?,
                T::Open(kind) => {
                    if kind.capturing() {
                        self.captures += 1;
                    }
                    let g = self.add(Kind::Group(kind), tok);
                    self.nest(g)?;
                }
                T::OptionsSwitch => {
                    let g = self.add(Kind::OptionsSwitch, tok);
                    self.nest(g)?;
                }
                T::Close => {
                    let closed = self.decrease()?;
                    self.ex[closed].end = tok.end;
                }
                T::CondOpen => {
                    let c = self.add(Kind::Conditional, tok);
                    self.conds.push(c);
                    self.nest(c)?;
                }
                T::Condition => {
                    let c = *self.conds.last().ok_or(())?;
                    if let Some(i) = self.ex[c]
                        .children
                        .iter()
                        .position(|&e| self.k(e) == Kind::Condition)
                    {
                        self.ex[c].children.remove(i);
                    }
                    let cond = self.add(Kind::Condition, tok);
                    self.ex[cond].parent = Some(c);
                    self.ex[c].children.insert(0, cond);
                    self.add_branch(c, tok)?;
                }
                T::CondSeparator => {
                    let c = *self.conds.last().ok_or(())?;
                    self.add_branch(c, tok)?;
                    self.node = *self.ex[c]
                        .children
                        .iter()
                        .rev()
                        .find(|&&e| self.k(e).sequence())
                        .ok_or(())?;
                }
                T::CondClose => {
                    self.conds.pop();
                    let closed = self.decrease()?;
                    self.ex[closed].end = tok.end;
                    self.node = match self.conds.last() {
                        Some(&c) => c,
                        None => *self.nesting.last().ok_or(())?,
                    };
                }
                T::SetOpen => {
                    let st = self.add(Kind::Set, tok);
                    self.nest(st)?;
                }
                T::SetClose => {
                    let closed = self.decrease()?;
                    if self.k(closed) != Kind::Set {
                        return Err(());
                    }
                    self.ex[closed].end = tok.end;
                }
                T::SetNegate => {
                    if self.k(self.node) != Kind::Set {
                        return Err(());
                    }
                    self.ex[self.node].negative = true;
                }
                T::SetRange => {
                    let scope = match self.ex[self.node].children.last() {
                        Some(&l) if self.k(l) == Kind::IntersectedSeq => l,
                        _ => self.node,
                    };
                    let start = self.ex[scope].children.pop().ok_or(())?;
                    let r = self.add(Kind::Range, tok);
                    self.ex[r].start = self.ex[start].start;
                    self.ex[r].ts = self.ex[start].ts;
                    self.append(r, start);
                    self.nest(r)?;
                }
                T::SetIntersection => {
                    self.sequence_operation(Kind::Intersection, Kind::IntersectedSeq, tok)?;
                }
            }
            // `close_completed_character_set_range`
            if self.k(self.node) == Kind::Range && self.ex[self.node].children.len() == 2 {
                let r = self.node;
                self.decrease()?;
                let last = self.ex[r].children[1];
                self.ex[r].end = self.ex[last].end;
            }
            Ok(())
        }
    }

    fn build(src: &[u8], toks: &[Tok]) -> Res<Tree> {
        let root_tok = Tok {
            t: T::Literal,
            start: 0,
            end: src.len(),
            ts: 0,
            synthetic: None,
        };
        let mut b = Builder {
            src,
            ex: vec![],
            nesting: vec![],
            node: 0,
            conds: vec![],
            captures: 0,
        };
        let root = b.add(Kind::Root, &root_tok);
        b.nesting.push(root);
        b.node = root;
        for tok in toks {
            b.token(tok)?;
        }
        // Spans of the containers that have no token of their own.
        let n = b.ex.len();
        for i in (0..n).rev() {
            let k = b.ex[i].kind;
            if (k.seq_op() || k.sequence() || b.ex[i].implicit)
                && let (Some(&f), Some(&l)) = (b.ex[i].children.first(), b.ex[i].children.last())
            {
                b.ex[i].start = b.ex[f].start;
                b.ex[i].ts = b.ex[f].ts;
                b.ex[i].end = b.ex[l].quantifier.as_ref().map_or(b.ex[l].end, |q| q.end);
            }
        }
        Ok(Tree { exprs: b.ex })
    }

    /// The normalized property names regexp_parser 2.13.4 knows
    /// (`SHORT_PROP_MAP`/`LONG_PROP_MAP` keys) whose token the current
    /// syntax implements.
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

    #[cfg(test)]
    mod tests {
        use super::*;

        fn kinds(src: &str) -> Option<Vec<(Kind, usize)>> {
            let t = parse(src.as_bytes(), false)?;
            Some(
                t.each_expression()
                    .iter()
                    .map(|&i| (t.exprs[i].kind, t.exprs[i].ts))
                    .collect(),
            )
        }

        #[test]
        fn escapes_and_sets() {
            let k = kinds(r"a\-[\.b]").unwrap();
            assert_eq!(k[0], (Kind::Literal, 0));
            assert_eq!(k[1], (Kind::Escape, 1));
            assert_eq!(k[2], (Kind::Set, 3));
            assert_eq!(k[3], (Kind::Escape, 4));
            assert!(kinds("(").is_none());
            assert!(kinds("[a").is_none());
            assert!(kinds(r"\p{Foo}").is_none());
        }

        #[test]
        fn codepoint_list_shift() {
            let k = kinds(r"\u{61 62}+\-").unwrap();
            let esc: Vec<_> = k.iter().filter(|e| e.0 == Kind::Escape).collect();
            assert_eq!(esc.last().unwrap().1, 13);
        }

        #[test]
        fn quantifiers() {
            let t = parse(b"(?:ab){2,}?c*+", false).unwrap();
            let q: Vec<_> = t
                .exprs
                .iter()
                .filter_map(|e| e.quantifier.clone())
                .collect();
            assert_eq!((q[0].min, q[0].max, q[0].mode), (2, -1, Mode::Reluctant));
            assert_eq!((q[1].min, q[1].max, q[1].mode), (0, -1, Mode::Possessive));
            assert_eq!(q[1].text, "*+");
            let t = parse(b"a**", false).unwrap();
            let g = t.exprs[0].children[0];
            assert!(t.exprs[g].implicit);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::regexp_source::is_alnum;

    #[test]
    fn alnum() {
        assert!(is_alnum('é'));
        assert!(is_alnum('٣'));
        assert!(!is_alnum('²'));
        assert!(!is_alnum('-'));
    }
}
