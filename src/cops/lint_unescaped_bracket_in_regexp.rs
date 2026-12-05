//! `Lint/UnescapedBracketInRegexp`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) parses each regexp with `regexp_parser`
//! (2.13.4) and flags every unescaped `]` inside a `:literal` expression of
//! the tree, except one at character 0 and the first one after an empty
//! character set (`[]`, `[^]`, which `regexp_parser` closes at once). It does
//! the same for the `str` first argument of `Regexp.new`/`Regexp.compile`
//! when the string's source is its value. A regexp `regexp_parser` rejects
//! has no tree and no offenses.
//!
//! Parser-vs-Prism mapping:
//!
//! * `on_regexp` = Prism's RegularExpressionNode,
//!   InterpolatedRegularExpressionNode and their `match_current_line`
//!   forms (MatchLastLineNode, InterpolatedMatchLastLineNode). The string
//!   `parsed_tree` parses is the regexp's source between the delimiters
//!   (Parser's buffer: CRLF as LF), each `#{...}` blanked to as many spaces
//!   as it has characters, and each `#@ivar`/`#$gvar`/`#@@cvar` reduced to
//!   the variable (Parser's child source drops the `#`, so later offsets
//!   shift by one, as upstream's do). The options are the letters after the
//!   closing delimiter; `e`/`s` are not in `RegexpNode::OPTIONS`, so the
//!   `fetch` raises and there is no tree.
//! * `on_send` = a CallNode `new`/`compile` (not `&.`) on `Regexp`/`::Regexp`
//!   whose first argument is a StringNode Parser makes a `str`, with no
//!   Parser `dstr` among the call's receiver and arguments (the block body
//!   is not part of Parser's `send`). Parser's `dstr` is Prism's
//!   InterpolatedStringNode, or a StringNode whose content spans lines
//!   (each unescaped line break ends a part; two parts make a `dstr`; a
//!   heredoc is a `str` only with exactly one body line). The parts of
//!   `xstr`/`dsym`/`regexp` nodes are plain `str` children.
//!   `verbatim_string?` needs the string's `begin`/`end` (quotes or `%q(`,
//!   not a heredoc or `?a`) and its source equal to its value.
//! * Offsets are `regexp_parser`'s character offsets (`ts`), shifted by 3
//!   after each quantified multi-codepoint `\u{...}` as its lexer does,
//!   added to the character after the opening delimiter.
//!
//! The scanner below reproduces `regexp_parser`'s Ragel scanner
//! (`scanner.rl`) for what decides the result: which `]` are literal
//! tokens, which sets are empty, and every error the scanner, lexer
//! (`syntax.check!` with the property names it implements) and parser raise
//! (quantifiers without a target or on an option switch, relative
//! backreferences to missing groups, a third conditional branch, a
//! conditional without condition).

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, NodeList, StringNode, Visit};

pub const COP_NAME: &str = "Lint/UnescapedBracketInRegexp";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UnescapedBracketInRegexp),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), -a/-A on \
            rails/mastodon/discourse, 9.4k offenses over fuzzed regexps (literals, \
            %r, flags, interpolation, Regexp.new/compile strings, valid and \
            regexp_parser-rejected) and -A on 388 of those files, CRLF. No options.",
};

const MSG: &str = "Regular expression has `]` without escape.";

pub struct UnescapedBracketInRegexp;

pub struct Cfg;

impl super::NativeCop for UnescapedBracketInRegexp {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// `on_regexp`: `parsed_tree` of the regexp's source.
    fn on_regexp(
        &mut self,
        open: &Location<'_>,
        close: &Location<'_>,
        parts: Option<NodeList<'_>>,
    ) {
        let flags = &close.as_slice()[1..];
        if flags.iter().any(|&c| c == b'e' || c == b's') {
            return;
        }
        let extended = flags.contains(&b'x');
        let (begin, end) = (open.end() as usize, close.start() as usize);
        let mut input = Vec::new();
        let mut at = begin;
        for part in parts.iter().flat_map(|p| p.iter()) {
            if let Some(e) = part.as_embedded_statements_node() {
                let l = e.location();
                self.src.buffer_bytes(at, l.start() as usize, &mut input);
                let idx = self.src.line_index();
                let width = idx.char_offset(l.end() as usize) - idx.char_offset(l.start() as usize);
                input.resize(input.len() + width, b' ');
                at = l.end() as usize;
            } else if let Some(v) = part.as_embedded_variable_node() {
                self.src
                    .buffer_bytes(at, v.operator_loc().start() as usize, &mut input);
                at = v.operator_loc().end() as usize;
            }
        }
        self.src.buffer_bytes(at, end, &mut input);
        self.report(begin, &input, extended, b"\\]");
    }

    /// `on_send`: `Regexp.new`/`Regexp.compile` with a verbatim string.
    fn on_send(&mut self, call: &CallNode<'_>) {
        let name = call.name();
        if !matches!(name.as_slice(), b"new" | b"compile")
            || call.is_safe_navigation()
            || !call
                .receiver()
                .is_some_and(|r| super::util::is_global_const(&r, &[b"Regexp"]))
        {
            return;
        }
        let Some(first) = call.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        let Some(s) = first.as_string_node() else {
            return;
        };
        let mut dstr = DstrSearch { found: false };
        for arg in call.arguments().iter().flat_map(|a| a.arguments().iter()) {
            dstr.visit(&arg);
        }
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            dstr.visit(&b);
        }
        if dstr.found || parser_dstr(&s) {
            return;
        }
        let (Some(open), Some(close)) = (s.opening_loc(), s.closing_loc()) else {
            return;
        };
        let open_src = open.as_slice();
        if open_src.starts_with(b"<<") || open_src.starts_with(b"?") {
            return;
        }
        let (begin, end) = (open.end() as usize, close.start() as usize);
        let mut source = Vec::new();
        self.src.buffer_bytes(begin, end, &mut source);
        if source != s.unescaped() {
            return;
        }
        let replacement: &[u8] = if open_src == b"'" || open_src.starts_with(b"%q") {
            b"\\]"
        } else {
            b"\\\\]"
        };
        self.report(begin, &source, false, replacement);
    }

    /// Adds an offense for each unescaped bracket `regexp_parser` finds in
    /// `input`, whose character 0 is the source character at `begin`.
    fn report(&mut self, begin: usize, input: &[u8], extended: bool, replacement: &[u8]) {
        let Some(positions) = bracket_positions(input, extended) else {
            return;
        };
        let base = self.src.line_index().char_offset(begin);
        for k in positions {
            let b = super::util::byte_at_char(self.src, base + k);
            let e = super::util::byte_at_char(self.src, base + k + 1);
            if self.offenses.iter().any(|o| o.begin == b && o.end == e) {
                continue;
            }
            let edit = Edit {
                begin: b,
                end: e,
                replacement: replacement.to_vec(),
                replacement_json: None,
            };
            self.offenses.push(super::util::offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                b,
                e,
                Some(vec![edit]),
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.on_regexp(&node.opening_loc(), &node.closing_loc(), None);
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.on_regexp(&node.opening_loc(), &node.closing_loc(), None);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_regexp(&node.opening_loc(), &node.closing_loc(), Some(node.parts()));
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_regexp(&node.opening_loc(), &node.closing_loc(), Some(node.parts()));
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// Whether Parser makes this StringNode a `dstr`: its content has more
/// than one part, a part ending at each line break the lexer sees (not one
/// a backslash escapes in an interpolating literal). A heredoc has one part
/// per body line, so an empty body is a `dstr` too.
fn parser_dstr(s: &StringNode<'_>) -> bool {
    let open = s.opening_loc().map(|o| o.as_slice());
    let interpolating = !open.is_some_and(|o| o.starts_with(b"'") || o.starts_with(b"%q"))
        && !open.is_some_and(|o| o.starts_with(b"<<") && o.contains(&b'\''));
    let content = s.content_loc().as_slice();
    let mut parts = 0;
    let mut rest = false;
    let mut i = 0;
    while i < content.len() {
        match content[i] {
            b'\\' if interpolating => {
                i += 2;
                rest = true;
                continue;
            }
            b'\n' => {
                parts += 1;
                rest = false;
            }
            _ => rest = true,
        }
        i += 1;
    }
    if open.is_some_and(|o| o.starts_with(b"<<")) {
        return parts + usize::from(rest) != 1;
    }
    parts > 0 && parts + usize::from(rest) > 1
}

/// `node.each_descendant(:dstr).any?` over Prism nodes.
struct DstrSearch {
    found: bool,
}

impl DstrSearch {
    fn embedded(&mut self, parts: NodeList<'_>) {
        for part in parts.iter() {
            if part.as_string_node().is_none() {
                self.visit(&part);
            }
        }
    }
}

impl<'pr> Visit<'pr> for DstrSearch {
    fn visit_interpolated_string_node(&mut self, _: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.found = true;
    }

    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        if parser_dstr(node) {
            self.found = true;
        }
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.embedded(node.parts());
    }

    fn visit_interpolated_symbol_node(&mut self, node: &ruby_prism::InterpolatedSymbolNode<'pr>) {
        self.embedded(node.parts());
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.embedded(node.parts());
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.embedded(node.parts());
    }
}

// ---------------------------------------------------------------------------
// regexp_parser emulation
// ---------------------------------------------------------------------------

/// The character offsets `detect_offenses_in_tree` flags in `input`, or
/// `None` when `Regexp::Parser.parse` raises.
fn bracket_positions(input: &[u8], extended: bool) -> Option<Vec<usize>> {
    let mut chars = Vec::with_capacity(input.len() + 1);
    let mut n = 0;
    for &b in input {
        chars.push(n);
        if b & 0xC0 != 0x80 {
            n += 1;
        }
    }
    chars.push(n);
    let mut sc = Scanner {
        s: input,
        chars,
        p: 0,
        free_spacing: extended,
        spacing_stack: vec![(extended, 0)],
        group_depth: 0,
        conditional_stack: vec![],
        prev_set_type: false,
        prev_open: false,
        prev_spaced_codepoint_list: false,
        frames: vec![Frame::Seq { last: Last::None }],
        captures: 0,
        shift: 0,
        events: vec![],
    };
    sc.main().ok()?;
    if sc.group_depth > 0 {
        return None;
    }
    let mut out = vec![];
    let mut skip = false;
    for ev in sc.events {
        match ev {
            Event::EmptySet => skip = true,
            Event::Bracket(_) if skip => skip = false,
            Event::Bracket(0) => {}
            Event::Bracket(pos) => out.push(pos),
        }
    }
    Some(out)
}

/// `regexp_parser` raised; there is no tree.
struct Raise;

type Res<T = ()> = Result<T, Raise>;

#[derive(Clone, Copy, PartialEq)]
enum Last {
    /// The current sequence has no non-decorative expression.
    None,
    /// Its last one is an option switch group (`(?i)`).
    Switch,
    Other,
}

enum Frame {
    /// A sequence quantifiers apply to: the root, a group, a conditional
    /// branch (`branches` counts the conditional's, `None` for others).
    Seq {
        last: Last,
    },
    Cond {
        last: Last,
        branches: u8,
    },
    Set {
        members: bool,
    },
}

enum Event {
    EmptySet,
    Bracket(usize),
}

/// What an emitted token does to the parser's tree.
#[derive(PartialEq)]
enum Tok {
    /// A non-decorative terminal expression.
    Atom,
    /// Free space or a `(?#...)` comment.
    Decor,
    Quantifier,
    Alternation,
    GroupOpen {
        switch: bool,
        capturing: bool,
    },
    GroupClose,
    CondOpen,
    Condition,
    CondSeparator,
    CondClose,
    SetOpen,
    SetClose,
    /// `^` right after a set's `[`.
    SetNegate,
    /// `-` or `&&` in a set.
    SetOperator,
}

const POSIX_CLASSES: &[&[u8]] = &[
    b"alnum", b"alpha", b"ascii", b"blank", b"cntrl", b"digit", b"graph", b"lower", b"print",
    b"punct", b"space", b"upper", b"word", b"xdigit",
];

struct Scanner<'a> {
    s: &'a [u8],
    /// Character offset of each byte of `s` (and of its end).
    chars: Vec<usize>,
    p: usize,
    free_spacing: bool,
    spacing_stack: Vec<(bool, i64)>,
    group_depth: i64,
    conditional_stack: Vec<i64>,
    /// `prev_token[0] == :set` / `prev_token[1] == :open`.
    prev_set_type: bool,
    prev_open: bool,
    /// The lexer's previous token is a `\u{...}` list with a space.
    prev_spaced_codepoint_list: bool,
    frames: Vec<Frame>,
    /// The parser's `total_captured_group_count`.
    captures: usize,
    /// The lexer's `shift`.
    shift: usize,
    events: Vec<Event>,
}

fn is_space(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | 0x0B | 0x0C | b'\r')
}

fn is_meta(c: u8) -> bool {
    matches!(
        c,
        b'.' | b'\\'
            | b'|'
            | b'{'
            | b'}'
            | b'('
            | b')'
            | b'['
            | b']'
            | b'^'
            | b'$'
            | b'?'
            | b'*'
            | b'+'
    )
}

fn is_nonprint(c: u8) -> bool {
    matches!(c, 0x01..=0x1F | 0x7F)
}

/// Length of the `utf8_multibyte` character at `s[p]`, if there is one.
fn multibyte_len(s: &[u8], p: usize) -> Option<usize> {
    let n = match s[p] {
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => return None,
    };
    (p + n <= s.len() && s[p + 1..p + n].iter().all(|&b| b & 0xC0 == 0x80)).then_some(n)
}

fn is_xdigit(c: u8) -> bool {
    c.is_ascii_hexdigit()
}

impl Scanner<'_> {
    fn at(&self, i: usize) -> Option<u8> {
        self.s.get(i).copied()
    }

    fn eof(&self) -> bool {
        self.p >= self.s.len()
    }

    fn frame_last(&mut self) -> Option<&mut Last> {
        match self.frames.last_mut() {
            Some(Frame::Seq { last }) | Some(Frame::Cond { last, .. }) => Some(last),
            _ => None,
        }
    }

    /// The parser's `node << exp` for a new expression of kind `kind`.
    fn add(&mut self, kind: Last) -> Res {
        match self.frames.last_mut() {
            Some(Frame::Set { members }) => *members = true,
            Some(Frame::Cond { branches: 0, .. }) => return Err(Raise),
            Some(Frame::Seq { last }) | Some(Frame::Cond { last, .. }) => *last = kind,
            None => return Err(Raise),
        }
        Ok(())
    }

    /// `emit`: one scanner token, as the lexer and parser take it.
    fn emit(&mut self, tok: Tok) -> Res {
        let spaced_list = std::mem::take(&mut self.prev_spaced_codepoint_list);
        self.prev_set_type = matches!(
            tok,
            Tok::SetOpen | Tok::SetClose | Tok::SetNegate | Tok::SetOperator
        );
        self.prev_open = matches!(tok, Tok::SetOpen | Tok::CondOpen);
        match tok {
            Tok::Atom => self.add(Last::Other)?,
            Tok::Decor => {
                if matches!(self.frames.last(), Some(Frame::Cond { branches: 0, .. })) {
                    return Err(Raise);
                }
            }
            Tok::Quantifier => {
                if spaced_list {
                    self.shift += 3;
                }
                match self.frame_last() {
                    Some(Last::Other) => {}
                    _ => return Err(Raise),
                }
                if matches!(self.frames.last(), Some(Frame::Cond { branches: 0, .. })) {
                    return Err(Raise);
                }
            }
            Tok::Alternation => {
                if let Some(last) = self.frame_last() {
                    *last = Last::None;
                }
            }
            Tok::GroupOpen { switch, capturing } => {
                self.add(if switch { Last::Switch } else { Last::Other })?;
                if capturing {
                    self.captures += 1;
                }
                self.frames.push(Frame::Seq { last: Last::None });
            }
            Tok::GroupClose | Tok::CondClose => {
                self.frames.pop();
            }
            Tok::CondOpen => {
                self.add(Last::Other)?;
                self.frames.push(Frame::Cond {
                    last: Last::None,
                    branches: 0,
                });
            }
            Tok::Condition | Tok::CondSeparator => {
                if let Some(Frame::Cond { last, branches }) = self.frames.last_mut() {
                    if *branches == 2 {
                        return Err(Raise);
                    }
                    *branches += 1;
                    *last = Last::None;
                }
            }
            Tok::SetOpen => {
                self.add(Last::Other)?;
                self.frames.push(Frame::Set { members: false });
            }
            Tok::SetClose => {
                if let Some(Frame::Set { members: false }) = self.frames.pop() {
                    self.events.push(Event::EmptySet);
                }
            }
            Tok::SetNegate => {}
            Tok::SetOperator => self.add(Last::Other)?,
        }
        Ok(())
    }

    /// A literal run in the main scanner (`append_literal`): records its
    /// unescaped brackets.
    fn literal(&mut self, from: usize, to: usize) -> Res {
        for i in from..to {
            if self.s[i] == b']' {
                self.events.push(Event::Bracket(self.chars[i] + self.shift));
            }
        }
        self.p = to;
        self.emit(Tok::Atom)
    }

    fn main(&mut self) -> Res {
        while !self.eof() {
            let p = self.p;
            let c = self.s[p];
            match c {
                b'.' | b'^' | b'$' => {
                    self.p += 1;
                    self.emit(Tok::Atom)?;
                }
                b'|' => {
                    self.p += 1;
                    if self.conditional_stack.last() == Some(&self.group_depth) {
                        self.emit(Tok::CondSeparator)?;
                    } else {
                        self.emit(Tok::Alternation)?;
                    }
                }
                b'\\' => self.main_backslash()?,
                b']' | b'}' => self.literal(p, p + 1)?,
                b'[' => {
                    self.p += 1;
                    self.emit(Tok::SetOpen)?;
                    self.character_set()?;
                }
                b'(' => self.main_paren()?,
                b')' => {
                    self.p += 1;
                    self.group_depth -= 1;
                    if self.conditional_stack.last() == Some(&(self.group_depth + 1)) {
                        self.conditional_stack.pop();
                        self.emit(Tok::CondClose)?;
                    } else if self.group_depth >= 0 {
                        if self.spacing_stack.len() > 1
                            && self.spacing_stack.last().unwrap().1 == self.group_depth + 1
                        {
                            self.spacing_stack.pop();
                            self.free_spacing = self.spacing_stack.last().unwrap().0;
                        }
                        self.emit(Tok::GroupClose)?;
                    } else {
                        return Err(Raise);
                    }
                }
                b'?' | b'*' | b'+' => {
                    let two = matches!(self.at(p + 1), Some(b'?' | b'+'));
                    self.p += if two { 2 } else { 1 };
                    self.emit(Tok::Quantifier)?;
                }
                b'{' => match self.interval(p) {
                    Some(end) => {
                        self.p = end;
                        self.emit(Tok::Quantifier)?;
                    }
                    None => self.literal(p, p + 1)?,
                },
                b'#' => {
                    if self.free_spacing {
                        let mut e = p + 1;
                        while e < self.s.len() && self.s[e] != b'\n' {
                            e += 1;
                        }
                        self.p = (e + 1).min(self.s.len());
                        self.emit(Tok::Decor)?;
                    } else {
                        self.literal(p, p + 1)?;
                    }
                }
                _ if is_space(c) => {
                    let spaces = self.s[p..].iter().take_while(|&&b| is_space(b)).count();
                    let nonprint = self.s[p..].iter().take_while(|&&b| is_nonprint(b)).count();
                    if nonprint > spaces {
                        self.literal(p, p + nonprint)?;
                    } else if self.free_spacing {
                        self.p = p + spaces;
                        self.emit(Tok::Decor)?;
                    } else {
                        self.literal(p, p + spaces)?;
                    }
                }
                0x21..=0x7E => {
                    let n = self.s[p..]
                        .iter()
                        .take_while(|&&b| (0x21..=0x7E).contains(&b) && !is_meta(b) && b != b'#')
                        .count();
                    self.literal(p, p + n)?;
                }
                _ if is_nonprint(c) => {
                    let n = self.s[p..].iter().take_while(|&&b| is_nonprint(b)).count();
                    self.literal(p, p + n)?;
                }
                _ => {
                    let mut e = p;
                    while e < self.s.len() {
                        match multibyte_len(self.s, e) {
                            Some(n) => e += n,
                            None => break,
                        }
                    }
                    if e == p {
                        return Err(Raise);
                    }
                    self.literal(p, e)?;
                }
            }
        }
        Ok(())
    }

    /// `quantifier_interval` at `p` (a `{`): its end.
    fn interval(&self, p: usize) -> Option<usize> {
        let digits = |i: usize| {
            self.s[i.min(self.s.len())..]
                .iter()
                .take_while(|b| b.is_ascii_digit())
                .count()
        };
        let mut i = p + 1;
        let lo = digits(i);
        i += lo;
        if self.at(i) == Some(b'}') && lo > 0 {
            return Some(i + 1);
        }
        if self.at(i) != Some(b',') {
            return None;
        }
        i += 1;
        let hi = digits(i);
        i += hi;
        if self.at(i) != Some(b'}') || (lo == 0 && hi == 0) {
            return None;
        }
        i += 1;
        if self.at(i) == Some(b'?') {
            i += 1;
        }
        Some(i)
    }

    fn main_paren(&mut self) -> Res {
        let p = self.p;
        let s = self.s;
        self.group_depth += 1;
        if self.at(p + 1) != Some(b'?') {
            self.p = p + 1;
            return self.emit(Tok::GroupOpen {
                switch: false,
                capturing: true,
            });
        }
        let q = p + 2;
        // Candidates other than group_options, with their lengths.
        let mut best: Option<(usize, u8)> = None;
        match self.at(q) {
            Some(b'(') => best = Some((3, b'c')),
            Some(b'#') => {
                if let Some(e) = s[q..].iter().position(|&b| b == b')') {
                    best = Some((e + 3, b'#'));
                }
            }
            Some(b'=' | b'!' | b'>' | b':' | b'~') => best = Some((3, b'g')),
            Some(b'<') => match self.at(q + 1) {
                Some(b'=' | b'!') => best = Some((4, b'g')),
                _ => {
                    if let Some(len) = self.group_name(q, b'>', b"!=0123456789->") {
                        best = Some((len + 2, b'n'));
                    }
                }
            },
            Some(b'\'') => {
                if let Some(len) = self.group_name(q, b'\'', b"0123456789-'") {
                    best = Some((len + 2, b'n'));
                }
            }
            _ => {}
        }
        // group_options: `(?` . ([^!#'():<=>~]+ . ':'?)?
        let body = s[q..]
            .iter()
            .take_while(|b| !b"!#'():<=>~".contains(b))
            .count();
        let mut opt_len = 2 + body;
        if body > 0 && self.at(q + body) == Some(b':') {
            opt_len += 1;
        }
        match best {
            Some((len, kind)) if len >= opt_len => {
                self.p = p + len;
                match kind {
                    b'c' => {
                        self.conditional_stack.push(self.group_depth);
                        self.emit(Tok::CondOpen)?;
                        self.condition()
                    }
                    b'#' => {
                        self.group_depth -= 1;
                        self.emit(Tok::Decor)
                    }
                    b'n' => {
                        if len == 4 {
                            return Err(Raise);
                        }
                        self.emit(Tok::GroupOpen {
                            switch: false,
                            capturing: true,
                        })
                    }
                    _ => self.emit(Tok::GroupOpen {
                        switch: false,
                        capturing: false,
                    }),
                }
            }
            _ => {
                let text = &s[q..p + opt_len];
                if text.is_empty() || text.iter().any(|b| !b"-mixdau:".contains(b)) {
                    return Err(Raise);
                }
                if let Some(d) = text.iter().position(|&b| b == b'-')
                    && text[d..].iter().any(|b| b"dau".contains(b))
                {
                    return Err(Raise);
                }
                self.p = p + opt_len;
                // /\(\?([mixdau]*)(-(?:[mix]*))*(:)?/: the last `-...` group.
                let positive_end = text.iter().position(|&b| b == b'-' || b == b':');
                let positive = &text[..positive_end.unwrap_or(text.len())];
                let negative = text.iter().rposition(|&b| b == b'-').map(|d| &text[d..]);
                if positive.contains(&b'x') {
                    self.free_spacing = true;
                }
                if negative.is_some_and(|n| n.contains(&b'x')) {
                    self.free_spacing = false;
                }
                let local = text.ends_with(b":");
                if local {
                    self.spacing_stack
                        .push((self.free_spacing, self.group_depth));
                } else {
                    self.spacing_stack.last_mut().unwrap().0 = self.free_spacing;
                }
                self.emit(Tok::GroupOpen {
                    switch: !local,
                    capturing: false,
                })
            }
        }
    }

    /// `group_name` at `q` (its opening `<` or `'`): its length, delimiters
    /// included. The name may be empty; its first character is not in
    /// `not_first`.
    fn group_name(&self, q: usize, close: u8, not_first: &[u8]) -> Option<usize> {
        let first = self.at(q + 1)?;
        if first == close {
            return Some(2);
        }
        if not_first.contains(&first) {
            return None;
        }
        let e = self.s[q + 1..].iter().position(|&b| b == close)?;
        Some(e + 2)
    }

    /// `conditional_expression`, after `(?(`.
    fn condition(&mut self) -> Res {
        let q = self.p;
        let len = match self.at(q) {
            Some(b'<') => self.group_name(q, b'>', b"!=0123456789->"),
            Some(b'\'') => self.group_name(q, b'\'', b"0123456789-'"),
            Some(b'-' | b'0'..=b'9') => {
                let sign = usize::from(self.at(q) == Some(b'-'));
                let d = self.s[q + sign..]
                    .iter()
                    .take_while(|b| b.is_ascii_digit())
                    .count();
                (d > 0).then_some(sign + d)
            }
            _ => None,
        };
        let Some(len) = len.filter(|&l| self.at(q + l) == Some(b')')) else {
            return Ok(());
        };
        if self.s[q..q + len].iter().all(|&b| b == b'0') {
            return Err(Raise);
        }
        self.p = q + len + 1;
        self.emit(Tok::Condition)
    }

    fn main_backslash(&mut self) -> Res {
        let p = self.p;
        match self.at(p + 1) {
            None => Err(Raise),
            Some(b'K' | b'A' | b'b' | b'B' | b'z' | b'Z' | b'G') => {
                self.p = p + 2;
                self.emit(Tok::Atom)
            }
            Some(c @ (b'k' | b'g')) => match self.group_ref(p + 2) {
                Some(len) => {
                    self.p = p + 2 + len;
                    let content = &self.s[p + 3..self.p - 1];
                    if c == b'k' {
                        self.check_ref(content)?;
                    } else {
                        self.check_call(content)?;
                    }
                    self.emit(Tok::Atom)
                }
                None => self.escape_sequence(p + 1),
            },
            Some(_) => self.escape_sequence(p + 1),
        }
    }

    /// `group_ref_body` at `q`: its length.
    fn group_ref(&self, q: usize) -> Option<usize> {
        let (close, not_first): (u8, &[u8]) = match self.at(q)? {
            b'<' => (b'>', b"!=0123456789->"),
            b'\'' => (b'\'', b"0123456789-'"),
            _ => return None,
        };
        let e = self.s[q + 1..].iter().position(|&b| b == close)?;
        let content = &self.s[q + 1..q + 1 + e];
        let valid = match content.first() {
            None => true,
            Some(f) if !not_first.contains(f) => true,
            Some(_) => {
                // group_number . group_level?
                let sign = usize::from(content[0] == b'-');
                let d = digit_run(&content[sign..]);
                let rest = &content[sign + d..];
                d > 0
                    && (rest.is_empty()
                        || (matches!(rest[0], b'+' | b'-')
                            && rest.len() > 1
                            && rest[1..].iter().all(|b| b.is_ascii_digit())))
            }
        };
        valid.then_some(e + 2)
    }

    /// The `\k` cases of the scanner and the parser's effective numbers.
    fn check_ref(&self, c: &[u8]) -> Res {
        let first_ok = |c: &[u8]| c.first().is_some_and(|f| !f.is_ascii_digit() && *f != b'-');
        // name_ref
        if first_ok(c) && !c[1..].iter().any(|b| matches!(b, b'+' | b'-')) {
            return Ok(());
        }
        // number_ref, number_rel_ref
        let sign = usize::from(c.first() == Some(&b'-'));
        let d = digit_run(&c[sign..]);
        let nonzero = c[sign..sign + d].iter().any(|&b| b != b'0');
        if d > 0 && sign + d == c.len() && nonzero {
            return if sign == 1 {
                self.relative(&c[1..])
            } else {
                Ok(())
            };
        }
        // name_recursion_ref
        if first_ok(c) && level_suffix(&c[1..]).is_some_and(|i| !c[1..1 + i].contains(&b'\n')) {
            return Ok(());
        }
        // number_recursion_ref
        if d > 0 && nonzero && level_suffix(&c[sign + d..]) == Some(0) {
            return if sign == 1 {
                self.relative(&c[1..1 + d])
            } else {
                Ok(())
            };
        }
        Err(Raise)
    }

    /// The `\g` cases of the scanner and the parser's effective numbers.
    fn check_call(&self, c: &[u8]) -> Res {
        // name_call
        if c.first()
            .is_some_and(|f| !f.is_ascii_digit() && !matches!(f, b'+' | b'-'))
            && !c[1..].contains(&b'\n')
        {
            return Ok(());
        }
        // number_call
        if !c.is_empty()
            && c.iter().all(|b| b.is_ascii_digit())
            && (c == b"0" || c.iter().any(|&b| b != b'0'))
        {
            return Ok(());
        }
        // number_rel_call
        if let Some(&sign @ (b'+' | b'-')) = c.first() {
            let d = digit_run(&c[1..]);
            if d > 0 && c[1..1 + d].iter().any(|&b| b != b'0') {
                return if sign == b'-' {
                    self.relative(&c[1..1 + d])
                } else {
                    Ok(())
                };
            }
        }
        Err(Raise)
    }

    /// `assign_effective_number` for `-digits`: `number +
    /// total_captured_group_count + 1 > 0`.
    fn relative(&self, digits: &[u8]) -> Res {
        let n = digits
            .iter()
            .skip_while(|&&b| b == b'0')
            .try_fold(0usize, |acc, &b| {
                acc.checked_mul(10)?.checked_add(usize::from(b - b'0'))
            });
        match n {
            Some(n) if n <= self.captures => Ok(()),
            _ => Err(Raise),
        }
    }

    /// `escape_sequence`, at the character after a backslash.
    fn escape_sequence(&mut self, q: usize) -> Res {
        let s = self.s;
        let Some(c) = self.at(q) else {
            return Err(Raise);
        };
        let end = match c {
            b'1'..=b'9' => q + 1 + digit_run(&s[q + 1..]),
            b'0' => {
                q + 1
                    + s[q + 1..]
                        .iter()
                        .take(2)
                        .take_while(|b| (b'0'..=b'7').contains(b))
                        .count()
            }
            _ if is_meta(c) => q + 1,
            b'a' | b'b' | b'e' | b'f' | b'n' | b'r' | b't' | b'v' => q + 1,
            b'u' => return self.codepoint(q),
            b'x' => match self.at(q + 1) {
                None => return Err(Raise),
                Some(h) if is_xdigit(h) => {
                    q + 2 + usize::from(self.at(q + 2).is_some_and(is_xdigit))
                }
                Some(_) => return Err(Raise),
            },
            b'c' => self.control_tail(q + 1)?,
            b'C' => {
                if self.at(q + 1) != Some(b'-') {
                    return Err(Raise);
                }
                self.control_tail(q + 2)?
            }
            b'M' => {
                if self.at(q + 1) != Some(b'-') {
                    return Err(Raise);
                }
                self.meta_tail(q + 2)?
            }
            b'd' | b'D' | b'h' | b'H' | b's' | b'S' | b'w' | b'W' | b'R' | b'X' => q + 1,
            b'p' | b'P' => return self.property(q),
            _ => q + multibyte_len(s, q).unwrap_or(1),
        };
        if matches!(c, b'c' | b'C' | b'M') && s.last().is_some_and(|&b| b >= 0x80) {
            return Err(Raise);
        }
        self.p = end;
        self.emit(Tok::Atom)
    }

    /// `codepoint_sequence`, at its `u`.
    fn codepoint(&mut self, q: usize) -> Res {
        let s = self.s;
        let hex = |i: usize| {
            s[i.min(s.len())..]
                .iter()
                .take_while(|&&b| is_xdigit(b))
                .count()
        };
        let mut spaced = false;
        let end = if self.at(q + 1) == Some(b'{') {
            let mut i = q + 2;
            loop {
                let h = hex(i);
                if h == 0 || h > 6 {
                    return Err(Raise);
                }
                i += h;
                match self.at(i) {
                    Some(b'}') => break i + 1,
                    Some(b) if is_space(b) => {
                        spaced |= b == b' ';
                        i += 1;
                    }
                    _ => return Err(Raise),
                }
            }
        } else {
            if hex(q + 1) < 4 {
                return Err(Raise);
            }
            q + 5
        };
        self.p = end;
        self.emit(Tok::Atom)?;
        self.prev_spaced_codepoint_list = spaced;
        Ok(())
    }

    /// The rest of `control_sequence` after `c`/`C-`: (backslash 'M-')?
    /// backslash? any.
    fn control_tail(&self, r: usize) -> Res<usize> {
        let s = self.s;
        if s[r.min(s.len())..].starts_with(b"\\M-") {
            return self.any_tail(r + 3);
        }
        self.any_tail(r)
    }

    /// The rest of `meta_sequence` after `M-`: (backslash ('c' | 'C-'))?
    /// backslash? any.
    fn meta_tail(&self, r: usize) -> Res<usize> {
        let s = self.s;
        let rest = &s[r.min(s.len())..];
        if rest.starts_with(b"\\c") {
            return self.any_tail(r + 2);
        }
        if rest.starts_with(b"\\C-") {
            return self.any_tail(r + 3);
        }
        if rest.starts_with(b"\\C") && rest.len() == 2 {
            return Err(Raise);
        }
        self.any_tail(r)
    }

    /// backslash? any, ending before EOF.
    fn any_tail(&self, r: usize) -> Res<usize> {
        match self.at(r) {
            None => Err(Raise),
            Some(b'\\') => {
                if r + 1 < self.s.len() {
                    Ok(r + 2)
                } else {
                    Err(Raise)
                }
            }
            Some(_) => Ok(r + 1),
        }
    }

    /// `unicode_property`, at its `p`/`P`.
    fn property(&mut self, q: usize) -> Res {
        let s = self.s;
        if self.at(q + 1) == Some(b'{') {
            let mut i = q + 2;
            if self.at(i) == Some(b'^') {
                i += 1;
            }
            let start = i;
            while i < s.len()
                && (s[i].is_ascii_alphanumeric() || is_space(s[i]) || b"_-.=".contains(&s[i]))
            {
                i += 1;
            }
            if i >= s.len() {
                return Err(Raise);
            }
            if s[i] == b'}' && i > start {
                let name: String = s[q + 2..i]
                    .iter()
                    .filter(|&&b| !(b == b'^' || is_space(b) || b == b'_' || b == b'-'))
                    .map(|&b| char::from(b.to_ascii_lowercase()))
                    .collect();
                if !PROPERTIES.split(' ').any(|n| n == name) {
                    return Err(Raise);
                }
                self.p = i + 1;
                return self.emit(Tok::Atom);
            }
        }
        self.p = q + 1;
        self.emit(Tok::Atom)
    }

    /// `character_set`, after its `[` was emitted.
    fn character_set(&mut self) -> Res {
        loop {
            let p = self.p;
            let Some(c) = self.at(p) else {
                return Err(Raise);
            };
            match c {
                b']' => {
                    self.p = p + 1;
                    return self.emit(Tok::SetClose);
                }
                b'-' if self.at(p + 1) == Some(b']') => {
                    self.p = p + 2;
                    self.emit(Tok::Atom)?;
                    return self.emit(Tok::SetClose);
                }
                b'-' if self.s[p + 1..].starts_with(b"&&") => {
                    self.p = p + 3;
                    self.emit(Tok::Atom)?;
                    self.emit(Tok::SetOperator)?;
                }
                b'^' => {
                    self.p = p + 1;
                    if self.prev_open {
                        self.emit(Tok::SetNegate)?;
                    } else {
                        self.emit(Tok::Atom)?;
                    }
                }
                b'-' => {
                    self.p = p + 1;
                    if self.prev_set_type {
                        self.emit(Tok::Atom)?;
                    } else {
                        self.emit(Tok::SetOperator)?;
                    }
                }
                b'&' if self.at(p + 1) == Some(b'&') => {
                    self.p = p + 2;
                    self.emit(Tok::SetOperator)?;
                }
                b'\\' => self.set_escape(p + 1)?,
                b'[' => {
                    if let Some(end) = self.posix_class(p) {
                        let text = &self.s[p + 2..end - 2];
                        let name = text.strip_prefix(b"^").unwrap_or(text);
                        if !POSIX_CLASSES.contains(&name) {
                            return Err(Raise);
                        }
                        self.p = end;
                        self.emit(Tok::Atom)?;
                    } else {
                        self.p = p + 1;
                        self.emit(Tok::SetOpen)?;
                        self.character_set()?;
                    }
                }
                _ => {
                    self.p = p + multibyte_len(self.s, p).unwrap_or(1);
                    self.emit(Tok::Atom)?;
                }
            }
        }
    }

    /// `class_posix` at `p` (a `[`): its end.
    fn posix_class(&self, p: usize) -> Option<usize> {
        if self.at(p + 1) != Some(b':') {
            return None;
        }
        let e = p
            + 2
            + self.s[p + 2..]
                .iter()
                .position(|&b| b == b'[' || b == b']')?;
        (self.s[e] == b']' && e >= p + 3 && self.s[e - 1] == b':').then_some(e + 1)
    }

    /// `set_escape_sequence`, at the character after a backslash in a set.
    fn set_escape(&mut self, q: usize) -> Res {
        let Some(c) = self.at(q) else {
            return Err(Raise);
        };
        match c {
            b'0'..=b'7' => {
                self.p = q + s_octal(&self.s[q..]);
                self.emit(Tok::Atom)
            }
            b'\\' | b'[' | b']' | b'a' | b'b' | b'e' | b'f' | b'n' | b'r' | b't' | b'v' | b'p'
            | b'P' | b'C' | b'M' | b'c' | b'u' | b'x' | b'd' | b'D' | b'h' | b'H' | b's' | b'S'
            | b'w' | b'W' => self.escape_sequence(q),
            _ => {
                self.p = q + multibyte_len(self.s, q).unwrap_or(1);
                self.emit(Tok::Atom)
            }
        }
    }
}

fn digit_run(s: &[u8]) -> usize {
    s.iter().take_while(|b| b.is_ascii_digit()).count()
}

/// Length of `[0-7]{1,3}` at the start of `s`.
fn s_octal(s: &[u8]) -> usize {
    s.iter()
        .take(3)
        .take_while(|b| (b'0'..=b'7').contains(b))
        .count()
}

/// Where `s` ends in `[+-]\d+`: the index of the sign.
fn level_suffix(s: &[u8]) -> Option<usize> {
    let d = s.iter().rev().take_while(|b| b.is_ascii_digit()).count();
    let i = s.len().checked_sub(d + 1)?;
    (d > 0 && matches!(s[i], b'+' | b'-')).then_some(i)
}

/// The property names `regexp_parser`'s scanner maps and the Ruby 3.3
/// syntax implements, normalized as the scanner normalizes them.
const PROPERTIES: &str = "\
    adlam adlm age=1.1 age=10.0 age=11.0 age=12.0 age=12.1 age=13.0 age=14.0 age=15.0 age=2.0 \
    age=2.1 age=3.0 age=3.1 age=3.2 age=4.0 age=4.1 age=5.0 age=5.1 age=5.2 age=6.0 age=6.1 \
    age=6.2 age=6.3 age=7.0 age=8.0 age=9.0 aghb ahex ahom alnum alpha alphabetic \
    anatolianhieroglyphs any arab arabic armenian armi armn ascii asciihexdigit assigned \
    avestan avst bali balinese bamu bamum bass bassavah batak batk beng bengali bhaiksuki \
    bhks bidic bidicontrol blank bopo bopomofo brah brahmi brai braille bugi buginese buhd \
    buhid c cakm canadianaboriginal cans cari carian cased casedletter caseignorable \
    caucasianalbanian cc cf chakma cham changeswhencasefolded changeswhencasemapped \
    changeswhenlowercased changeswhentitlecased changeswhenuppercased cher cherokee \
    chorasmian chrs ci closepunctuation cn cntrl co combiningmark common connectorpunctuation \
    control copt coptic cpmn cprt cs cuneiform currencysymbol cwcf cwcm cwl cwt cwu cypriot \
    cyprominoan cyrillic cyrl dash dashpunctuation decimalnumber defaultignorablecodepoint \
    dep deprecated deseret deva devanagari di dia diacritic diak digit divesakuru dogr dogra \
    dsrt dupl duployan ebase ecomp egyp egyptianhieroglyphs elba elbasan elym elymaic emod \
    emoji emojicomponent emojimodifier emojimodifierbase emojipresentation enclosingmark \
    epres ethi ethiopic ext extendedpictographic extender extpict finalpunctuation format \
    geor georgian glag glagolitic gong gonm goth gothic gran grantha graph graphemebase \
    graphemeclusterbreak=control graphemeclusterbreak=cr graphemeclusterbreak=extend \
    graphemeclusterbreak=l graphemeclusterbreak=lf graphemeclusterbreak=lv \
    graphemeclusterbreak=lvt graphemeclusterbreak=prepend \
    graphemeclusterbreak=regionalindicator graphemeclusterbreak=spacingmark \
    graphemeclusterbreak=t graphemeclusterbreak=v graphemeclusterbreak=zwj graphemeextend \
    graphemelink grbase greek grek grext grlink gujarati gujr gunjalagondi gurmukhi guru han \
    hang hangul hani hanifirohingya hano hanunoo hatr hatran hebr hebrew hex hexdigit hira \
    hiragana hluw hmng hmnp hung hyphen idc idcontinue ideo ideographic ids idsb \
    idsbinaryoperator idst idstart idstrinaryoperator imperialaramaic inadlam inaegeannumbers \
    inahom inalchemicalsymbols inalphabeticpresentationforms inanatolianhieroglyphs \
    inancientgreekmusicalnotation inancientgreeknumbers inancientsymbols inarabic \
    inarabicextendeda inarabicextendedb inarabicextendedc \
    inarabicmathematicalalphabeticsymbols inarabicpresentationformsa \
    inarabicpresentationformsb inarabicsupplement inarmenian inarrows inavestan inbalinese \
    inbamum inbamumsupplement inbasiclatin inbassavah inbatak inbengali inbhaiksuki \
    inblockelements inbopomofo inbopomofoextended inboxdrawing inbrahmi inbraillepatterns \
    inbuginese inbuhid inbyzantinemusicalsymbols incarian incaucasianalbanian inchakma incham \
    incherokee incherokeesupplement inchesssymbols inchorasmian incjkcompatibility \
    incjkcompatibilityforms incjkcompatibilityideographs \
    incjkcompatibilityideographssupplement incjkradicalssupplement incjkstrokes \
    incjksymbolsandpunctuation incjkunifiedideographs incjkunifiedideographsextensiona \
    incjkunifiedideographsextensionb incjkunifiedideographsextensionc \
    incjkunifiedideographsextensiond incjkunifiedideographsextensione \
    incjkunifiedideographsextensionf incjkunifiedideographsextensiong \
    incjkunifiedideographsextensionh incombiningdiacriticalmarks \
    incombiningdiacriticalmarksextended incombiningdiacriticalmarksforsymbols \
    incombiningdiacriticalmarkssupplement incombininghalfmarks incommonindicnumberforms \
    incontrolpictures incoptic incopticepactnumbers incountingrodnumerals incuneiform \
    incuneiformnumbersandpunctuation incurrencysymbols incypriotsyllabary incyprominoan \
    incyrillic incyrillicextendeda incyrillicextendedb incyrillicextendedc \
    incyrillicextendedd incyrillicsupplement indeseret indevanagari indevanagariextended \
    indevanagariextendeda indingbats indivesakuru indogra indominotiles induployan \
    inearlydynasticcuneiform inegyptianhieroglyphformatcontrols inegyptianhieroglyphs \
    inelbasan inelymaic inemoticons inenclosedalphanumerics inenclosedalphanumericsupplement \
    inenclosedcjklettersandmonths inenclosedideographicsupplement inethiopic \
    inethiopicextended inethiopicextendeda inethiopicextendedb inethiopicsupplement \
    ingeneralpunctuation ingeometricshapes ingeometricshapesextended ingeorgian \
    ingeorgianextended ingeorgiansupplement inglagolitic inglagoliticsupplement ingothic \
    ingrantha ingreekandcoptic ingreekextended ingujarati ingunjalagondi ingurmukhi \
    inhalfwidthandfullwidthforms inhangulcompatibilityjamo inhanguljamo inhanguljamoextendeda \
    inhanguljamoextendedb inhangulsyllables inhanifirohingya inhanunoo inhatran inhebrew \
    inherited inhighprivateusesurrogates inhighsurrogates inhiragana \
    inideographicdescriptioncharacters inideographicsymbolsandpunctuation inimperialaramaic \
    inindicsiyaqnumbers ininscriptionalpahlavi ininscriptionalparthian inipaextensions \
    initialpunctuation injavanese inkaithi inkaktoviknumerals inkanaextendeda inkanaextendedb \
    inkanasupplement inkanbun inkangxiradicals inkannada inkatakana \
    inkatakanaphoneticextensions inkawi inkayahli inkharoshthi inkhitansmallscript inkhmer \
    inkhmersymbols inkhojki inkhudawadi inlao inlatin1supplement inlatinextendeda \
    inlatinextendedadditional inlatinextendedb inlatinextendedc inlatinextendedd \
    inlatinextendede inlatinextendedf inlatinextendedg inlepcha inletterlikesymbols inlimbu \
    inlineara inlinearbideograms inlinearbsyllabary inlisu inlisusupplement inlowsurrogates \
    inlycian inlydian inmahajani inmahjongtiles inmakasar inmalayalam inmandaic inmanichaean \
    inmarchen inmasaramgondi inmathematicalalphanumericsymbols inmathematicaloperators \
    inmayannumerals inmedefaidrin inmeeteimayek inmeeteimayekextensions inmendekikakui \
    inmeroiticcursive inmeroitichieroglyphs inmiao inmiscellaneousmathematicalsymbolsa \
    inmiscellaneousmathematicalsymbolsb inmiscellaneoussymbols \
    inmiscellaneoussymbolsandarrows inmiscellaneoussymbolsandpictographs \
    inmiscellaneoustechnical inmodi inmodifiertoneletters inmongolian inmongoliansupplement \
    inmro inmultani inmusicalsymbols inmyanmar inmyanmarextendeda inmyanmarextendedb \
    innabataean innagmundari innandinagari innewa innewtailue innko innoblock innumberforms \
    innushu innyiakengpuachuehmong inogham inolchiki inoldhungarian inolditalic \
    inoldnortharabian inoldpermic inoldpersian inoldsogdian inoldsoutharabian inoldturkic \
    inolduyghur inopticalcharacterrecognition inoriya inornamentaldingbats inosage inosmanya \
    inottomansiyaqnumbers inpahawhhmong inpalmyrene inpaucinhau inphagspa inphaistosdisc \
    inphoenician inphoneticextensions inphoneticextensionssupplement inplayingcards \
    inprivateusearea inpsalterpahlavi inrejang inruminumeralsymbols inrunic insamaritan \
    insaurashtra inscriptionalpahlavi inscriptionalparthian insharada inshavian \
    inshorthandformatcontrols insiddham insinhala insinhalaarchaicnumbers insmallformvariants \
    insmallkanaextension insogdian insorasompeng insoyombo inspacingmodifierletters \
    inspecials insundanese insundanesesupplement insuperscriptsandsubscripts \
    insupplementalarrowsa insupplementalarrowsb insupplementalarrowsc \
    insupplementalmathematicaloperators insupplementalpunctuation \
    insupplementalsymbolsandpictographs insupplementaryprivateuseareaa \
    insupplementaryprivateuseareab insuttonsignwriting insylotinagri \
    insymbolsandpictographsextendeda insymbolsforlegacycomputing insyriac insyriacsupplement \
    intagalog intagbanwa intags intaile intaitham intaiviet intaixuanjingsymbols intakri \
    intamil intamilsupplement intangsa intangut intangutcomponents intangutsupplement \
    intelugu inthaana inthai intibetan intifinagh intirhuta intoto intransportandmapsymbols \
    inugaritic inunifiedcanadianaboriginalsyllabics \
    inunifiedcanadianaboriginalsyllabicsextended \
    inunifiedcanadianaboriginalsyllabicsextendeda invai invariationselectors \
    invariationselectorssupplement invedicextensions inverticalforms invithkuqi inwancho \
    inwarangciti inyezidi inyijinghexagramsymbols inyiradicals inyisyllables \
    inzanabazarsquare inznamennymusicalnotation ital java javanese joinc joincontrol kaithi \
    kali kana kannada katakana kawi kayahli khar kharoshthi khitansmallscript khmer khmr khoj \
    khojki khudawadi kits knda kthi l lana lao laoo latin latn lc lepc lepcha letter \
    letternumber limb limbu lina linb lineara linearb lineseparator lisu ll lm lo loe \
    logicalorderexception lower lowercase lowercaseletter lt lu lyci lycian lydi lydian m \
    mahajani mahj maka makasar malayalam mand mandaic mani manichaean marc marchen mark \
    masaramgondi math mathsymbol mc me medefaidrin medf meeteimayek mend mendekikakui merc \
    mero meroiticcursive meroitichieroglyphs miao mlym mn modi modifierletter modifiersymbol \
    mong mongolian mro mroo mtei mult multani myanmar mymr n nabataean nagm nagmundari nand \
    nandinagari narb nbat nchar nd newa newtailue nko nkoo nl no noncharactercodepoint \
    nonspacingmark nshu number nushu nyiakengpuachuehmong oalpha odi ogam ogham ogrext oidc \
    oids olchiki olck oldhungarian olditalic oldnortharabian oldpermic oldpersian oldsogdian \
    oldsoutharabian oldturkic olduyghur olower omath openpunctuation oriya orkh orya osage \
    osge osma osmanya other otheralphabetic otherdefaultignorablecodepoint \
    othergraphemeextend otheridcontinue otheridstart otherletter otherlowercase othermath \
    othernumber otherpunctuation othersymbol otheruppercase ougr oupper p pahawhhmong palm \
    palmyrene paragraphseparator patsyn patternsyntax patternwhitespace patws pauc paucinhau \
    pc pcm pd pe perm pf phag phagspa phli phlp phnx phoenician pi plrd po \
    prependedconcatenationmark print privateuse prti ps psalterpahlavi punct punctuation qaac \
    qaai qmark quotationmark radical regionalindicator rejang ri rjng rohg runic runr s \
    samaritan samr sarb saur saurashtra sc sd sentenceterminal separator sgnw sharada shavian \
    shaw shrd sidd siddham signwriting sind sinh sinhala sk sm so softdotted sogd sogdian \
    sogo sora sorasompeng soyo soyombo space spaceseparator spacingmark sterm sund sundanese \
    surrogate sylo sylotinagri symbol syrc syriac tagalog tagb tagbanwa taile taitham taiviet \
    takr takri tale talu tamil taml tang tangsa tangut tavt telu telugu term \
    terminalpunctuation tfng tglg thaa thaana thai tibetan tibt tifinagh tirh tirhuta \
    titlecaseletter tnsa toto ugar ugaritic uideo unassigned unifiedideograph unknown upper \
    uppercase uppercaseletter vai vaii variationselector vith vithkuqi vs wancho wara \
    warangciti wcho whitespace word wspace xdigit xidc xidcontinue xids xidstart xpeo \
    xposixpunct xsux yezi yezidi yi yiii z zanabazarsquare zanb zinh zl zp zs zyyy zzzz";
