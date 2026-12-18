//! `Lint/MixedRegexpCaptureTypes`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a whole `regexp` node that has no
//! interpolation (no `begin` child) when its `parsed_tree` (the
//! `regexp_parser` 2.13.4 parse rubocop caches in `Ext::RegexpNode`) has
//! both a named capture (`Group::Named`) and a numbered one (a plain
//! `Group::Capture`). An unparseable regexp has no tree, so it never offends.
//!
//! Parser-vs-Prism mapping:
//!
//! * `regexp` = RegularExpressionNode, MatchLastLineNode (Parser wraps the
//!   regexp in `match_current_line`; the regexp node is the same), and their
//!   Interpolated* forms. The offense covers the node (delimiters and flags).
//! * The parsed text is `with_interpolations_blanked`: the source of each
//!   child but the `regopt`. A Prism StringNode part is its raw source. An
//!   EmbeddedStatementsNode is a Parser `begin`, so upstream returns early.
//!   An EmbeddedVariableNode (`#@foo`) is an `ivar`/`gvar`/... child whose
//!   source is the variable without the `#`, so it is parsed as text.
//! * `options` maps each regopt flag through a table without `e` and `s`;
//!   `/.../e` and `/.../s` raise `KeyError` inside the rescued parse, so
//!   they have no tree. Only `x` changes how regexp_parser scans.
//!
//! The rest of the file reproduces what regexp_parser decides for this
//! cop: which groups are named or numbered, and every input on which its
//! scanner, lexer or parser raises (the cop then reports nothing). The
//! groups themselves are easy (`(` alone is numbered, `(?<n>`/`(?'n'` is
//! named); the work is in the errors, which follow the Ragel scanner
//! (`scanner.rl`), the lexer's condition merging, the Ruby 3.2 syntax's
//! property list, and the parser's tree building (quantifier targets,
//! option switches, relative back-references, conditional branches).
//!
//! Known gap: the back-reference classification regexps use Ruby's `^`
//! line anchor; only a match at the start of the token is reproduced, not
//! one at a later line of a `\k<...>`/`\g<...>` name holding a newline.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Lint/MixedRegexpCaptureTypes";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MixedRegexpCaptureTypes),
    notes: "0 diffs: spec corpus, 5 repos (own and default config), Ruby 2.7/3.4 \
            edge-case files; regexp_parser emulation fuzzed against regexp_parser \
            2.13.4 (3.4M generated regexps, all 6.5k corpus regexps). No options.",
};

const MSG: &str = "Do not mix named captures and numbered captures in a Regexp literal.";

pub struct MixedRegexpCaptureTypes;

pub struct Cfg;

impl super::NativeCop for MixedRegexpCaptureTypes {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::RegularExpressionNode,
            Kind::MatchLastLineNode,
            Kind::InterpolatedRegularExpressionNode,
            Kind::InterpolatedMatchLastLineNode,
        ]) {
            let node = nodes.node(id);
            match node {
                Node::RegularExpressionNode { .. } => {
                    let node = node.as_regular_expression_node().unwrap();
                    let mut text = Vec::new();
                    w.buffer(&node.content_loc(), &mut text);
                    w.check(&node.location(), &text, node.closing_loc().as_slice());
                }
                Node::MatchLastLineNode { .. } => {
                    let node = node.as_match_last_line_node().unwrap();
                    let mut text = Vec::new();
                    w.buffer(&node.content_loc(), &mut text);
                    w.check(&node.location(), &text, node.closing_loc().as_slice());
                }
                Node::InterpolatedRegularExpressionNode { .. } => {
                    let node = node.as_interpolated_regular_expression_node().unwrap();
                    w.check_parts(
                        &node.location(),
                        node.parts().iter(),
                        node.closing_loc().as_slice(),
                    );
                }
                _ => {
                    let node = node.as_interpolated_match_last_line_node().unwrap();
                    w.check_parts(
                        &node.location(),
                        node.parts().iter(),
                        node.closing_loc().as_slice(),
                    );
                }
            }
        }
        w.offenses
    }
}

struct Walker<'s> {
    /// Text is taken as Parser's buffer holds it (re-encoded to UTF-8).
    source: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn buffer(&self, loc: &Location<'_>, out: &mut Vec<u8>) {
        self.source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, out);
    }

    /// `on_regexp` for a regexp whose text (interpolations blanked) is
    /// `text` and whose closing delimiter plus flags is `closing`.
    fn check(&mut self, loc: &Location<'_>, text: &[u8], closing: &[u8]) {
        let flags = closing.get(1..).unwrap_or_default();
        if flags.iter().any(|&f| f == b'e' || f == b's') {
            return;
        }
        let extended = flags.contains(&b'x');
        if capture_kinds(text, extended) == Some((true, true)) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }

    fn check_parts<'pr>(
        &mut self,
        loc: &Location<'pr>,
        parts: impl Iterator<Item = Node<'pr>>,
        closing: &[u8],
    ) {
        let mut text = Vec::new();
        for part in parts {
            if let Some(v) = part.as_embedded_variable_node() {
                self.buffer(&v.variable().location(), &mut text);
            } else if part.as_embedded_statements_node().is_some() {
                return;
            } else {
                self.buffer(&part.location(), &mut text);
            }
        }
        self.check(loc, &text, closing);
    }
}

// ---------------------------------------------------------------------------
// regexp_parser 2.13.4, as far as this cop sees it.
// ---------------------------------------------------------------------------

/// `Regexp::Parser.parse(text, options:)` reduced to (has a named capture,
/// has a numbered capture); `None` where it raises.
fn capture_kinds(src: &[u8], extended: bool) -> Option<(bool, bool)> {
    if !may_mix(src) {
        return None;
    }
    let mut sc = Scanner::new(src, extended);
    sc.run().ok()?;
    let named = sc.toks.contains(&Tok::Open(GroupKind::Named));
    let numbered = sc.toks.contains(&Tok::Open(GroupKind::Capture));
    if !(named && numbered) {
        return Some((named, numbered));
    }
    parse(&sc.toks).ok()?;
    Some((named, numbered))
}

/// A cheap over-approximation: a named group starts `(?<` or `(?'`, a
/// numbered one is a `(` not followed by `?`.
fn may_mix(s: &[u8]) -> bool {
    let named = s
        .windows(3)
        .any(|w| w[0] == b'(' && w[1] == b'?' && (w[2] == b'<' || w[2] == b'\''));
    let numbered = s
        .iter()
        .enumerate()
        .any(|(i, &c)| c == b'(' && s.get(i + 1) != Some(&b'?'));
    named && numbered
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GroupKind {
    Capture,
    Named,
    /// Passive, atomic, absence, assertions.
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tok {
    /// Any terminal expression that is not decorative.
    Terminal,
    /// x-mode whitespace and comments.
    FreeSpace,
    /// `(?#...)`.
    Comment,
    Alternation,
    Quantifier,
    Open(GroupKind),
    Options,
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
    /// A relative back-reference or call whose effective number the parser
    /// checks (`assign_effective_number`).
    BackrefRel(i128),
}

type Res<T> = Result<T, ()>;

fn is_xdigit(c: u8) -> bool {
    c.is_ascii_hexdigit()
}

/// Ragel's `space`.
fn is_space(c: u8) -> bool {
    matches!(c, b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')
}

fn is_nonprint(c: u8) -> bool {
    matches!(c, 0x01..=0x1f | 0x7f)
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

/// Length of the well-formed (by the scanner's `utf8_multibyte`) UTF-8
/// character at `i`, if one starts there.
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

struct Scanner<'a> {
    s: &'a [u8],
    free_spacing: bool,
    /// `spacing_stack`: (free_spacing, group depth).
    spacing: Vec<(bool, i64)>,
    group_depth: i64,
    set_depth: i64,
    cond_stack: Vec<i64>,
    /// `prev_token`: (its type is `:set`, its token is `:open`).
    prev: (bool, bool),
    literal_run: bool,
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
            prev: (false, false),
            literal_run: false,
            toks: vec![],
        }
    }

    fn flush(&mut self) {
        if self.literal_run {
            self.literal_run = false;
            self.toks.push(Tok::Terminal);
            self.prev = (false, false);
        }
    }

    fn emit(&mut self, t: Tok) {
        self.flush();
        self.toks.push(t);
        let set = matches!(
            t,
            Tok::SetOpen | Tok::SetClose | Tok::SetNegate | Tok::SetRange | Tok::SetIntersection
        );
        let open = matches!(t, Tok::SetOpen | Tok::CondOpen);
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
        self.flush();
        Ok(())
    }

    fn main_step(&mut self, p: usize) -> Res<usize> {
        let s = self.s;
        let c = s[p];
        match c {
            b'.' | b'^' | b'$' => {
                self.emit(Tok::Terminal);
                Ok(p + 1)
            }
            b'|' => {
                if self.cond_stack.last() == Some(&self.group_depth) {
                    self.emit(Tok::CondSeparator);
                } else {
                    self.emit(Tok::Alternation);
                }
                Ok(p + 1)
            }
            b'\\' => self.main_backslash(p),
            b']' | b'}' => {
                self.literal_run = true;
                Ok(p + 1)
            }
            b'[' => {
                self.set_depth += 1;
                self.emit(Tok::SetOpen);
                Ok(p + 1)
            }
            b'(' => self.open_paren(p),
            b')' => self.close_paren(p),
            b'?' | b'*' | b'+' => {
                self.emit(Tok::Quantifier);
                let more = matches!(s.get(p + 1), Some(b'?' | b'+'));
                Ok(p + 1 + usize::from(more))
            }
            b'{' => {
                if let Some(e) = interval(s, p) {
                    self.emit(Tok::Quantifier);
                    Ok(e)
                } else {
                    self.literal_run = true;
                    Ok(p + 1)
                }
            }
            b'#' => {
                if self.free_spacing {
                    let e = find(s, p, b'\n').map_or(s.len(), |i| i + 1);
                    self.emit(Tok::FreeSpace);
                    Ok(e)
                } else {
                    self.literal_run = true;
                    Ok(p + 1)
                }
            }
            0 => Err(()),
            _ if is_space(c) || is_nonprint(c) => {
                let sp = s[p..].iter().take_while(|&&b| is_space(b)).count();
                let np = s[p..].iter().take_while(|&&b| is_nonprint(b)).count();
                if np > sp {
                    self.literal_run = true;
                    Ok(p + np)
                } else {
                    if self.free_spacing {
                        self.emit(Tok::FreeSpace);
                    } else {
                        self.literal_run = true;
                    }
                    Ok(p + sp)
                }
            }
            0x20..=0x7e => {
                self.literal_run = true;
                Ok(p + 1)
            }
            _ => {
                let n = mb_len(s, p).ok_or(())?;
                self.literal_run = true;
                Ok(p + n)
            }
        }
    }

    fn open_paren(&mut self, p: usize) -> Res<usize> {
        let s = self.s;
        // `>group_opened` fires on the `(` whatever it turns out to open.
        self.group_depth += 1;
        if s.get(p + 1) != Some(&b'?') {
            self.emit(Tok::Open(GroupKind::Capture));
            return Ok(p + 1);
        }
        match s.get(p + 2).copied() {
            Some(b'(') => self.conditional(p + 3),
            Some(b'#') => {
                let q = find(s, p + 3, b')').ok_or(())?;
                self.group_depth -= 1;
                self.emit(Tok::Comment);
                Ok(q + 1)
            }
            Some(b':' | b'>' | b'~' | b'=' | b'!') => {
                self.emit(Tok::Open(GroupKind::Other));
                Ok(p + 3)
            }
            Some(q @ (b'<' | b'\'')) => {
                let close = if q == b'<' { b'>' } else { b'\'' };
                match s.get(p + 3).copied() {
                    Some(b'=' | b'!') if q == b'<' => {
                        self.emit(Tok::Open(GroupKind::Other));
                        Ok(p + 4)
                    }
                    None => Err(()),
                    Some(c) if c == close || c.is_ascii_digit() || c == b'-' => Err(()),
                    Some(_) => {
                        let e = find(s, p + 4, close).ok_or(())?;
                        utf8(&s[p..=e])?;
                        self.emit(Tok::Open(GroupKind::Named));
                        Ok(e + 1)
                    }
                }
            }
            None | Some(b')') => Err(()),
            Some(_) => self.options(p),
        }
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
            self.emit(Tok::Options);
            Ok(run_end + 1)
        } else {
            if let Some(last) = self.spacing.last_mut() {
                last.0 = self.free_spacing;
            }
            self.emit(Tok::OptionsSwitch);
            Ok(run_end)
        }
    }

    /// `(?(` then the `conditional_expression` machine. The lexer merges
    /// the conditions into the `condition_open` token; when none follows,
    /// the parser gets `condition_open` itself and raises.
    fn conditional(&mut self, mut q: usize) -> Res<usize> {
        self.cond_stack.push(self.group_depth);
        self.emit(Tok::CondOpen);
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
        self.emit(Tok::Condition);
        Ok(q)
    }

    fn close_paren(&mut self, p: usize) -> Res<usize> {
        self.group_depth -= 1;
        if self.cond_stack.last() == Some(&(self.group_depth + 1)) {
            self.cond_stack.pop();
            self.emit(Tok::CondClose);
        } else if self.group_depth >= 0 {
            if self.spacing.len() > 1
                && self.spacing.last().map(|l| l.1) == Some(self.group_depth + 1)
            {
                self.spacing.pop();
                self.free_spacing = self.spacing.last().is_some_and(|l| l.0);
            }
            self.emit(Tok::Close);
        } else {
            return Err(());
        }
        Ok(p + 1)
    }

    fn main_backslash(&mut self, p: usize) -> Res<usize> {
        let s = self.s;
        match s.get(p + 1).copied() {
            None => Err(()),
            Some(b'K' | b'A' | b'b' | b'B' | b'z' | b'Z' | b'G') => {
                self.emit(Tok::Terminal);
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
                    self.emit(t);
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
        let end = match c {
            b'1'..=b'9' => q + s[q..].iter().take_while(|b| b.is_ascii_digit()).count(),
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
                if !s.get(q + 1).is_some_and(|&b| is_xdigit(b)) {
                    return Err(());
                }
                q + 2 + usize::from(s.get(q + 2).is_some_and(|&b| is_xdigit(b)))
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
            b'd' | b'D' | b'h' | b'H' | b's' | b'S' | b'w' | b'W' | b'R' | b'X' => q + 1,
            b'p' | b'P' => property(s, q)?,
            _ => q + mb_len(s, q).unwrap_or(1),
        };
        self.emit(Tok::Terminal);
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
                self.emit(Tok::SetClose);
                Ok(p + 1)
            }
            b'-' => {
                if s.get(p + 1) == Some(&b']') {
                    self.emit(Tok::Terminal);
                    self.set_depth -= 1;
                    self.emit(Tok::SetClose);
                    Ok(p + 2)
                } else if s.get(p + 1..p + 3) == Some(b"&&") {
                    self.emit(Tok::Terminal);
                    self.emit(Tok::SetIntersection);
                    Ok(p + 3)
                } else {
                    if self.prev.0 {
                        self.emit(Tok::Terminal);
                    } else {
                        self.emit(Tok::SetRange);
                    }
                    Ok(p + 1)
                }
            }
            b'^' => {
                if self.prev.1 {
                    self.emit(Tok::SetNegate);
                } else {
                    self.emit(Tok::Terminal);
                }
                Ok(p + 1)
            }
            b'&' if s.get(p + 1) == Some(&b'&') => {
                self.emit(Tok::SetIntersection);
                Ok(p + 2)
            }
            b'\\' => self.set_escape(p + 1),
            b'[' => {
                if let Some(e) = posix_class(s, p) {
                    let mut name = &s[p + 2..e - 2];
                    if name.first() == Some(&b'^') {
                        name = &name[1..];
                    }
                    if !POSIX_CLASSES.contains(&name) {
                        return Err(());
                    }
                    self.emit(Tok::Terminal);
                    Ok(e)
                } else {
                    self.set_depth += 1;
                    self.emit(Tok::SetOpen);
                    Ok(p + 1)
                }
            }
            _ => {
                self.emit(Tok::Terminal);
                Ok(p + mb_len(s, p).unwrap_or(1))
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
            self.emit(Tok::Terminal);
            return Ok(q + n);
        }
        if b"\\[]abefnrtvpPCMcuxdDhHsSwW".contains(&c) {
            return self.escape(q);
        }
        self.emit(Tok::Terminal);
        Ok(q + mb_len(s, q).unwrap_or(1))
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

/// The scanner's `\k<...>` classification, as the token the parser needs.
fn classify_ref(text: &[u8]) -> Res<Tok> {
    let first_ok = |body: &[u8]| {
        body.first()
            .is_some_and(|c| !c.is_ascii_digit() && *c != b'-')
    };
    let trailing = |body: &[u8]| body.iter().rev().take_while(|b| b.is_ascii_digit()).count();
    // name_ref
    if ref_bodies(text).any(|b| first_ok(b) && !b[1..].iter().any(|c| matches!(c, b'+' | b'-'))) {
        return Ok(Tok::Terminal);
    }
    // number_ref
    if ref_bodies(text).any(nonzero_digits) {
        return Ok(Tok::Terminal);
    }
    // number_rel_ref
    if let Some(b) = ref_bodies(text).find(|b| b.first() == Some(&b'-') && nonzero_digits(&b[1..]))
    {
        return Ok(Tok::BackrefRel(-to_int(&b[1..])));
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
        return Ok(Tok::Terminal);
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
                Tok::BackrefRel(-to_int(lead))
            } else {
                Tok::Terminal
            });
        }
    }
    Err(())
}

/// The scanner's `\g<...>` classification.
fn classify_call(text: &[u8]) -> Res<Tok> {
    // name_call
    if ref_bodies(text).any(|b| {
        b.first()
            .is_some_and(|c| !c.is_ascii_digit() && *c != b'+' && *c != b'-')
            && !b[1..].contains(&b'\n')
    }) {
        return Ok(Tok::Terminal);
    }
    // number_call
    if ref_bodies(text).any(|b| b == b"0" || nonzero_digits(b)) {
        return Ok(Tok::Terminal);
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
            return Ok(Tok::BackrefRel(if sign == b'-' { -v } else { v }));
        }
    }
    Err(())
}

/// `codepoint_sequence` at the `u` at `q` (`$eof`: any end of input inside
/// it raises).
fn codepoint(s: &[u8], q: usize) -> Res<usize> {
    if s.get(q + 1) == Some(&b'{') {
        let mut r = q + 2;
        loop {
            let n = s[r.min(s.len())..]
                .iter()
                .take_while(|&&b| is_xdigit(b))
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
        .is_some_and(|d| d.iter().all(|&b| is_xdigit(b)));
    if ok { Ok(q + 5) } else { Err(()) }
}

/// `\?` `any` at `r`, raising when the input ends while the sequence could
/// still continue (`$eof`).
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

// The parser: just enough of `Regexp::Parser`'s tree to raise where it does.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum K {
    Root,
    Group,
    OptSwitch,
    Comment,
    Terminal,
    FreeSpace,
    Alternation,
    Alternative,
    Conditional,
    Condition,
    Branch,
    Set,
    Range,
    Intersection,
    IntersectedSeq,
}

impl K {
    fn seq_op(self) -> bool {
        matches!(self, K::Alternation | K::Intersection)
    }

    fn sequence(self) -> bool {
        matches!(self, K::Alternative | K::Branch | K::IntersectedSeq)
    }

    fn decorative(self) -> bool {
        matches!(self, K::Comment | K::FreeSpace)
    }

    fn terminal(self) -> bool {
        matches!(self, K::Terminal | K::FreeSpace | K::Condition)
    }
}

struct Tree {
    k: Vec<K>,
    ex: Vec<Vec<usize>>,
    par: Vec<usize>,
    quantified: Vec<bool>,
    nesting: Vec<usize>,
    node: usize,
    conds: Vec<usize>,
    captures: i128,
}

impl Tree {
    fn add(&mut self, k: K) -> usize {
        self.k.push(k);
        self.ex.push(vec![]);
        self.par.push(0);
        self.quantified.push(false);
        self.k.len() - 1
    }

    /// `Subexpression#<<` (plain).
    fn append(&mut self, to: usize, e: usize) {
        self.ex[to].push(e);
        self.par[e] = to;
    }

    /// `node << exp`, with each class's override.
    fn push(&mut self, to: usize, e: usize) -> Res<()> {
        let k = self.k[to];
        if k.seq_op() || k == K::Conditional {
            let last = *self.ex[to].last().ok_or(())?;
            return self.push(last, e);
        }
        if k.terminal() || (k == K::Range && self.ex[to].len() == 2) {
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

    /// `decrease_nesting`; returns the node it yields (the one closed).
    fn decrease(&mut self) -> Res<usize> {
        while self.nesting.last().is_some_and(|&n| self.k[n].seq_op()) {
            self.nesting.pop();
            self.node = *self.nesting.last().ok_or(())?;
        }
        self.nesting.pop().ok_or(())?;
        let closed = self.node;
        self.node = *self.nesting.last().ok_or(())?;
        if let Some(&l) = self.ex[self.node].last()
            && self.k[l].seq_op()
        {
            self.node = l;
        }
        Ok(closed)
    }

    fn sequence_operation(&mut self, op: K, seq: K) -> Res<()> {
        if self.k[self.node] != op {
            let o = self.add(op);
            let sq = self.add(seq);
            self.append(o, sq);
            let moved = std::mem::take(&mut self.ex[self.node]);
            for e in moved {
                self.push(sq, e)?;
            }
            self.nest(o)?;
        }
        let sq = self.add(seq);
        self.append(self.node, sq);
        Ok(())
    }

    fn extract_target(&self, n: usize) -> Res<usize> {
        let t = *self.ex[n]
            .iter()
            .rev()
            .find(|&&e| !self.k[e].decorative())
            .ok_or(())?;
        if self.k[t].sequence() {
            self.extract_target(t)
        } else {
            Ok(t)
        }
    }

    fn quantifier(&mut self) -> Res<()> {
        let mut t = self.extract_target(self.node)?;
        if self.quantified[t] {
            let tp = self.par[t];
            let g = self.add(K::Group);
            self.par[g] = tp;
            self.append(g, t);
            for e in self.ex[tp].iter_mut() {
                if *e == t {
                    *e = g;
                }
            }
            t = g;
        }
        if self.k[t] == K::OptSwitch {
            return Err(());
        }
        self.quantified[t] = true;
        Ok(())
    }

    fn add_branch(&mut self, c: usize) -> Res<()> {
        let branches = self.ex[c].iter().filter(|&&e| self.k[e].sequence()).count();
        if branches == 2 {
            return Err(());
        }
        let b = self.add(K::Branch);
        self.append(c, b);
        Ok(())
    }

    fn token(&mut self, t: Tok) -> Res<()> {
        match t {
            Tok::Terminal => {
                let e = self.add(K::Terminal);
                self.push(self.node, e)?;
            }
            Tok::BackrefRel(n) => {
                if n + self.captures + i128::from(n < 0) <= 0 {
                    return Err(());
                }
                let e = self.add(K::Terminal);
                self.push(self.node, e)?;
            }
            Tok::FreeSpace | Tok::Comment => {
                let e = self.add(if t == Tok::Comment {
                    K::Comment
                } else {
                    K::FreeSpace
                });
                self.push(self.node, e)?;
            }
            Tok::Alternation => self.sequence_operation(K::Alternation, K::Alternative)?,
            Tok::Quantifier => self.quantifier()?,
            Tok::Open(kind) => {
                if kind != GroupKind::Other {
                    self.captures += 1;
                }
                let g = self.add(K::Group);
                self.nest(g)?;
            }
            Tok::Options => {
                let g = self.add(K::Group);
                self.nest(g)?;
            }
            Tok::OptionsSwitch => {
                let g = self.add(K::OptSwitch);
                self.nest(g)?;
            }
            Tok::Close => {
                self.decrease()?;
            }
            Tok::CondOpen => {
                let c = self.add(K::Conditional);
                self.conds.push(c);
                self.nest(c)?;
            }
            Tok::Condition => {
                let c = *self.conds.last().ok_or(())?;
                if let Some(i) = self.ex[c].iter().position(|&e| self.k[e] == K::Condition) {
                    self.ex[c].remove(i);
                }
                let cond = self.add(K::Condition);
                self.par[cond] = c;
                self.ex[c].insert(0, cond);
                self.add_branch(c)?;
            }
            Tok::CondSeparator => {
                let c = *self.conds.last().ok_or(())?;
                self.add_branch(c)?;
                self.node = *self.ex[c]
                    .iter()
                    .rev()
                    .find(|&&e| self.k[e].sequence())
                    .ok_or(())?;
            }
            Tok::CondClose => {
                self.conds.pop();
                self.decrease()?;
                self.node = match self.conds.last() {
                    Some(&c) => c,
                    None => *self.nesting.last().ok_or(())?,
                };
            }
            Tok::SetOpen => {
                let st = self.add(K::Set);
                self.nest(st)?;
            }
            Tok::SetClose => {
                let closed = self.decrease()?;
                if self.k[closed] != K::Set {
                    return Err(());
                }
            }
            Tok::SetNegate => {
                if self.k[self.node] != K::Set {
                    return Err(());
                }
            }
            Tok::SetRange => {
                let scope = match self.ex[self.node].last() {
                    Some(&l) if self.k[l] == K::IntersectedSeq => l,
                    _ => self.node,
                };
                let start = self.ex[scope].pop().ok_or(())?;
                let r = self.add(K::Range);
                self.append(r, start);
                self.nest(r)?;
            }
            Tok::SetIntersection => self.sequence_operation(K::Intersection, K::IntersectedSeq)?,
        }
        // `close_completed_character_set_range`
        if self.k[self.node] == K::Range && self.ex[self.node].len() == 2 {
            self.decrease()?;
        }
        Ok(())
    }
}

fn parse(toks: &[Tok]) -> Res<()> {
    let mut t = Tree {
        k: vec![],
        ex: vec![],
        par: vec![],
        quantified: vec![],
        nesting: vec![],
        node: 0,
        conds: vec![],
        captures: 0,
    };
    let root = t.add(K::Root);
    t.nesting.push(root);
    t.node = root;
    for &tok in toks {
        t.token(tok)?;
    }
    Ok(())
}

/// The normalized property names regexp_parser 2.13.4 knows
/// (`SHORT_PROP_MAP`/`LONG_PROP_MAP` keys) whose token the Ruby 3.2 syntax
/// (`Regexp::Syntax::CURRENT` on the bridge's Ruby) implements.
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
