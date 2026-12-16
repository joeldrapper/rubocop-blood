//! `Style/DocumentDynamicEvalDefinition`, matched on Prism's AST.
//!
//! Upstream checks the first argument of `eval`, `class_eval`, `module_eval`
//! and `instance_eval` (not `&.` calls): a `dstr` with an interpolation
//! (`begin`) among its direct children is an offense at the selector unless
//! every interpolation's line has a `#` not followed by `{`, or, for a
//! heredoc, a comment block matches the regexp built from the children
//! (interpolations become `.+`, the text pieces their stripped source).
//!
//! The children depend on upstream's parser engine. From Ruby 3.3 it is
//! `parser_prism`: the `dstr` is built by `Prism::Translation::Parser`
//! (Prism 2.1.0, the same as ours) from Prism's parts, so the children are
//! rebuilt here the way its `visit_heredoc` and
//! `string_nodes_from_line_continuations` build them: one `str` per source
//! line (lines glued by a `\` continuation count as one), and in a heredoc,
//! empty `str`s dropped (a squiggly heredoc's dedented indentation before an
//! interpolation is not a part at all) and a `str` glued onto a previous one
//! that does not end in a newline. The heredoc body runs from the first child
//! to the last. Interpolations are `begin`s; `#@ivar`-style parts are the
//! variable, without the `#`. A concatenation (`"a" "#{b}"`) has one child
//! per literal and so never a direct `begin`.
//!
//! Below Ruby 3.3 it is `parser_whitequark`, whose lexer and `Dedenter`
//! disagree with the translation around `\` continuations, escapes at a
//! line end and tabs in squiggly heredocs; `whitequark_children` replays
//! that lexer over the literal's source instead (see there).
//!
//! The regexp only ever holds `.+`, `\s+`, `\s*`, literal text and `\\?#`,
//! so it is matched here by a small NFA over characters (bytes for binary
//! sources), which gives the same answer as Onigmo. Upstream's
//! `comments.any?(regexp) || regexp.match?(comments.join)` reduces to the
//! second test: a match inside one comment is a match inside the join.

use crate::directives::{Comment, comments};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, InterpolatedStringNode, Node, Visit};

use super::util::is_space;
use super::util::{offense, send_range};

pub const COP_NAME: &str = "Style/DocumentDynamicEvalDefinition";

const MSG: &str = "Add a comment block showing its appearance if interpolated.";

const METHODS: [&[u8]; 4] = [b"eval", b"class_eval", b"module_eval", b"instance_eval"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DocumentDynamicEvalDefinition),
    notes: "verified: copdiff + difftest (repos, rubocop spec corpus) 0 diffs; real-world repos forced on via -c at 2.7 whitequark, 3.4 whitequark, 3.4 prism; edge files (eval/class_eval/module_eval/instance_eval vs *_exec, &., heredoc/string, inline vs block vs comment-only heredoc, nested heredocs, CRLF, multibyte, iso-8859-1) 0 diffs; whitequark lexes nested heredoc bodies as outer text",
};

pub struct DocumentDynamicEvalDefinition;

struct Configured;

impl super::NativeCop for DocumentDynamicEvalDefinition {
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
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            comments: None,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Upstream parses with the Parser gem (`parser_whitequark`).
    whitequark: bool,
    /// `processed_source.comments`, built on first use.
    comments: Option<Vec<Comment>>,
    offenses: Vec<Offense>,
}

/// A child of the Parser `dstr`: its source range and whether it is a
/// `begin` (an interpolation).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Child {
    begin: usize,
    end: usize,
    interpolation: bool,
}

/// The children of a `dstr`, and its heredoc body when it is a heredoc.
type Children = (Vec<Child>, Option<(usize, usize)>);

/// A child being built: for a `str`, its value too (the heredoc pass drops
/// empty ones and glues one onto a previous `str` not ending in a newline).
struct Built {
    child: Child,
    value: Option<Vec<u8>>,
}

impl Built {
    fn other(begin: usize, end: usize, interpolation: bool) -> Built {
        Built {
            child: Child {
                begin,
                end,
                interpolation,
            },
            value: None,
        }
    }

    fn str(begin: usize, end: usize, value: Vec<u8>) -> Built {
        Built {
            child: Child {
                begin,
                end,
                interpolation: false,
            },
            value: Some(value),
        }
    }
}

/// The Parser children of an interpolated string as upstream's parser
/// engine (`Prism::Translation::Parser` over Prism 2.1.0) builds them, and
/// its heredoc body (`loc.heredoc_body`) when it is a heredoc.
fn parser_children(node: &InterpolatedStringNode<'_>) -> Children {
    let heredoc = node
        .opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b"<<"));
    if !heredoc {
        // `string_nodes_from_interpolation`.
        let mut children = vec![];
        for part in node.parts().iter() {
            match part.as_string_node() {
                Some(s)
                    if s.opening_loc().is_none() && s.content_loc().as_slice().contains(&b'\n') =>
                {
                    children.extend(
                        line_continuation_strs(
                            s.unescaped(),
                            s.content_loc().as_slice(),
                            s.content_loc().start() as usize,
                        )
                        .into_iter()
                        .map(|b| b.child),
                    );
                }
                _ => children.push(visit_part(&part).child),
            }
        }
        return (children, None);
    }
    // `visit_heredoc`.
    let parts: Vec<Node<'_>> = node.parts().iter().collect();
    let mut children: Vec<Built> = vec![];
    let indented = node
        .opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b"<<~"))
        && parts.first().is_some_and(|p| p.as_string_node().is_none());
    if indented {
        // The first part's line up to its end: only its range matters (it
        // starts the heredoc body), it is removed from the children below.
        let loc = parts[0].location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        children.push(Built::str(b, e, b"x".to_vec()));
    }
    for part in &parts {
        let pushing = match part.as_string_node() {
            Some(s) if s.content_loc().as_slice().contains(&b'\n') => line_continuation_strs(
                s.unescaped(),
                s.content_loc().as_slice(),
                part.location().start() as usize,
            ),
            _ => vec![visit_part(part)],
        };
        for child in pushing {
            match (&child.value, children.last_mut()) {
                (Some(v), _) if v.is_empty() => {}
                (Some(v), Some(last))
                    if last.value.as_ref().is_some_and(|l| !l.ends_with(b"\n")) =>
                {
                    if let Some(l) = last.value.as_mut() {
                        l.extend_from_slice(v);
                    }
                    last.child.begin = last.child.begin.min(child.child.begin);
                    last.child.end = last.child.end.max(child.child.end);
                }
                _ => children.push(child),
            }
        }
    }
    let body = match (children.first(), children.last()) {
        (Some(f), Some(l)) => Some((f.child.begin, l.child.end)),
        _ => None,
    };
    let skip = usize::from(indented);
    let children = children.into_iter().skip(skip).map(|b| b.child).collect();
    (children, body)
}

/// The Parser children and heredoc body as the Parser gem builds them
/// (`ParserEngine` `parser_whitequark`, the default below Ruby 3.3): its
/// lexer flushes a `str` token at each real newline and before each
/// interpolation, never an empty one (a `\` line continuation adds nothing
/// to the value outside a squiggly heredoc, yet sets the token's start,
/// which then survives an interpolation), and a squiggly heredoc's `str`s go
/// through `Lexer::Dedenter`, which drops those it empties. `None` for a
/// shape this does not model (a concatenation, a heredoc inside an
/// interpolation of a string, see `inner_interps` for a heredoc's): the
/// translation's children stand in.
fn whitequark_children(node: &InterpolatedStringNode<'_>, src: &SourceFile) -> Option<Children> {
    // The scan is bytewise: an encoding whose characters can hold a `\`
    // byte is left to the translation children.
    let enc = src.encoding().name;
    if !(matches!(enc, "UTF-8" | "US-ASCII" | "ASCII-8BIT")
        || enc.starts_with("ISO-8859")
        || enc.starts_with("Windows-125")
        || enc.starts_with("EUC-"))
    {
        return None;
    }
    let opening = node.opening_loc()?;
    let closing = node.closing_loc()?;
    let heredoc = opening.as_slice().starts_with(b"<<");
    let squiggly = opening.as_slice().starts_with(b"<<~");
    let parts: Vec<Node<'_>> = node.parts().iter().collect();
    let index = src.line_index();
    let (start, end) = if heredoc {
        let first = parts.first()?;
        (
            index.line_start(index.line_of(first.location().start() as usize)),
            index.line_start(index.line_of(closing.start() as usize)),
        )
    } else {
        (opening.end() as usize, closing.start() as usize)
    };
    // The interpolations: the span the lexer skips and the child.
    let mut interps: Vec<(usize, usize, Child)> = vec![];
    for part in &parts {
        let loc = part.location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        if let Some(stmts) = part.as_embedded_statements_node() {
            let inner = nested_heredocs(&stmts.as_node());
            // The lexer scans an inner heredoc's body as the outer
            // heredoc's text, its interpolations included.
            if !inner.is_empty() && !(heredoc && inner_interps(&inner, &mut interps)) {
                return None;
            }
            interps.push((
                b,
                e,
                Child {
                    begin: b,
                    end: e,
                    interpolation: true,
                },
            ));
        } else if let Some(var) = part.as_embedded_variable_node() {
            let v = var.variable().location();
            interps.push((
                b,
                e,
                Child {
                    begin: v.start() as usize,
                    end: v.end() as usize,
                    interpolation: false,
                },
            ));
        }
    }
    interps.sort_by_key(|&(b, _, _)| b);
    // An inner heredoc whose body sits inside its own (multiline)
    // interpolation is skipped with it: the lexer only rereads a body that
    // follows the interpolation's `}`.
    let mut covered_to = 0;
    interps.retain(|&(b, e, _)| {
        let keep = b >= covered_to;
        if keep {
            covered_to = e;
        }
        keep
    });
    if interps.iter().any(|&(b, e, _)| b < start || e > end) {
        return None;
    }

    let raw = &src.raw;
    let mut lexer = Lexer::default();
    let mut next_interp = interps.iter().peekable();
    let mut line_start = start;
    let mut dedent_level: Option<usize> = None;
    let mut i = start;
    while i < end {
        if let Some(&&(b, e, child)) = next_interp.peek()
            && b == i
        {
            lexer.flush();
            lexer.children.push((child, None));
            next_interp.next();
            i = e;
            continue;
        }
        let newline = |at: usize| match raw.get(at) {
            Some(b'\n') => Some(1),
            Some(b'\r') if raw.get(at + 1) == Some(&b'\n') => Some(2),
            _ => None,
        };
        match raw[i] {
            b'\\' => {
                if let Some(n) = newline(i + 1) {
                    let value: &[u8] = if squiggly { b"\\\n" } else { b"" };
                    lexer.extend(i, i + 1 + n, value);
                    i += 1 + n;
                } else {
                    let (len, value) = escape(&raw[i + 1..end]);
                    let e = (i + 1 + len).min(end);
                    lexer.extend(i, e, &[value]);
                    i = e;
                }
            }
            _ if newline(i).is_some() => {
                let n = newline(i).unwrap_or(1);
                if squiggly {
                    infer_indent_level(&raw[line_start..i], &mut dedent_level);
                }
                lexer.extend(i, i + n, b"\n");
                lexer.flush();
                i += n;
                line_start = i;
            }
            b => {
                lexer.extend(i, i + 1, &[b]);
                i += 1;
            }
        }
    }
    if !heredoc {
        lexer.flush();
    }
    let mut children = lexer.children;
    let body = heredoc.then(|| {
        (
            children.first().map_or(start, |c| c.0.begin),
            children.last().map_or(end, |c| c.0.end),
        )
    });
    if let Some(level) = dedent_level {
        let mut dedenter = Dedenter {
            level,
            at_line_begin: true,
        };
        children.retain_mut(|(_, value)| match value {
            Some(v) => {
                dedenter.dedent(v);
                !v.is_empty()
            }
            None => {
                dedenter.at_line_begin = false;
                true
            }
        });
    }
    Some((children.into_iter().map(|c| c.0).collect(), body))
}

/// An escape after its `\` (not a line continuation): the bytes it takes
/// and the byte of its value as far as the dedenter cares (a space, tab,
/// newline or backslash as such; `x` for anything else, multibyte values
/// included).
fn escape(s: &[u8]) -> (usize, u8) {
    let byte = |v: u32| {
        if matches!(v, 0x20 | 0x09 | 0x0a | 0x0d | 0x5c) {
            v as u8
        } else {
            b'x'
        }
    };
    let digits = |s: &[u8], max: usize, radix: u32| {
        let n = s
            .iter()
            .take(max)
            .take_while(|c| char::from(**c).is_digit(radix))
            .count();
        let v = std::str::from_utf8(&s[..n])
            .ok()
            .and_then(|d| u32::from_str_radix(d, radix).ok());
        (n, v)
    };
    match s.first() {
        None => (0, b'x'),
        Some(b'n') => (1, b'\n'),
        Some(b't') => (1, b'\t'),
        Some(b's') => (1, b' '),
        Some(b'r') => (1, b'\r'),
        Some(b'0'..=b'7') => {
            let (n, v) = digits(s, 3, 8);
            (n, v.map_or(b'x', byte))
        }
        Some(b'x') => {
            let (n, v) = digits(&s[1..], 2, 16);
            (1 + n, v.map_or(b'x', byte))
        }
        Some(b'u') if s.get(1) == Some(&b'{') => {
            let n = s.iter().position(|&c| c == b'}' || c == b'\n');
            match n {
                Some(n) if s[n] == b'}' => {
                    let inner = std::str::from_utf8(&s[2..n]).unwrap_or("");
                    let mut cps = inner.split_ascii_whitespace();
                    let v = cps.next().and_then(|d| u32::from_str_radix(d, 16).ok());
                    // Several code points make a longer, non-blank value.
                    let v = if cps.next().is_some() { None } else { v };
                    (n + 1, v.map_or(b'x', byte))
                }
                _ => (1, b'x'),
            }
        }
        Some(b'u') => {
            let (n, v) = digits(&s[1..], 4, 16);
            (1 + n, v.map_or(b'x', byte))
        }
        Some(b'c') => (2, b'x'),
        Some(b'C' | b'M') if s.get(1) == Some(&b'-') => (3, b'x'),
        Some(&c) => (1, byte(u32::from(c))),
    }
}

/// The token buffer of Parser's `Lexer::Literal`.
#[derive(Default)]
struct Lexer {
    buffer_s: Option<usize>,
    buffer_e: usize,
    buffer: Vec<u8>,
    /// Children so far, with the value of each `str`.
    children: Vec<(Child, Option<Vec<u8>>)>,
}

impl Lexer {
    fn extend(&mut self, b: usize, e: usize, value: &[u8]) {
        self.buffer_s.get_or_insert(b);
        self.buffer_e = e;
        self.buffer.extend_from_slice(value);
    }

    /// `flush_string`: nothing for an empty buffer, whose start stays.
    fn flush(&mut self) {
        if self.buffer.is_empty() {
            return;
        }
        let begin = self.buffer_s.take().unwrap_or(self.buffer_e);
        self.children.push((
            Child {
                begin,
                end: self.buffer_e,
                interpolation: false,
            },
            Some(std::mem::take(&mut self.buffer)),
        ));
    }
}

/// `Literal#infer_indent_level` on a heredoc line (`gsub(/\r+$/, '')`
/// first): the width of its indentation, tabs to the next multiple of 8,
/// unless the line is blank.
fn infer_indent_level(line: &[u8], level: &mut Option<usize>) {
    let mut trimmed = line;
    while let Some(t) = trimmed.strip_suffix(b"\r") {
        trimmed = t;
    }
    let mut indent = 0;
    for &c in trimmed {
        match c {
            b' ' => indent += 1,
            b'\t' => indent += 8 - indent % 8,
            _ => {
                if level.is_none_or(|l| l > indent) {
                    *level = Some(indent);
                }
                return;
            }
        }
    }
}

/// Parser's `Lexer::Dedenter`.
struct Dedenter {
    level: usize,
    at_line_begin: bool,
}

impl Dedenter {
    fn dedent(&mut self, value: &mut Vec<u8>) {
        let mut lines: Vec<Vec<u8>> = ruby_split(value, b"\\\n");
        if lines.len() == 1 {
            lines = vec![value.clone()];
        }
        let skip = usize::from(!self.at_line_begin);
        for line in lines.iter_mut().skip(skip) {
            let mut left = self.level as isize;
            let mut remove = 0;
            for &c in line.iter() {
                if left <= 0 {
                    break;
                }
                match c {
                    b' ' => {
                        remove += 1;
                        left -= 1;
                    }
                    b'\t' => {
                        if 8 * (remove / 8 + 1) > self.level {
                            break;
                        }
                        remove += 1;
                        left -= 8;
                    }
                    _ => break,
                }
            }
            line.drain(..remove);
        }
        *value = lines.concat();
        self.at_line_begin = value.ends_with(b"\n");
    }
}

/// Ruby's `String#split` by a string: trailing empty fields removed.
fn ruby_split(s: &[u8], sep: &[u8]) -> Vec<Vec<u8>> {
    let mut out = vec![];
    let mut start = 0;
    let mut i = 0;
    while i + sep.len() <= s.len() {
        if &s[i..i + sep.len()] == sep {
            out.push(s[start..i].to_vec());
            i += sep.len();
            start = i;
        } else {
            i += 1;
        }
    }
    out.push(s[start..].to_vec());
    while out.last().is_some_and(|l| l.is_empty()) {
        out.pop();
    }
    out
}

/// The heredocs that start inside `node`, outermost only (their bodies sit
/// in the text the lexer scans after the interpolation).
fn nested_heredocs<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    struct Finder<'pr>(Vec<Node<'pr>>);
    fn is_heredoc(opening: Option<ruby_prism::Location<'_>>) -> bool {
        opening.is_some_and(|o| o.as_slice().starts_with(b"<<"))
    }
    impl<'pr> Visit<'pr> for Finder<'pr> {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            if is_heredoc(node.opening_loc()) {
                self.0.push(node.as_node());
            }
        }
        fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
            if is_heredoc(node.opening_loc()) {
                self.0.push(node.as_node());
            } else {
                ruby_prism::visit_interpolated_string_node(self, node);
            }
        }
        fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
            if is_heredoc(Some(node.opening_loc())) {
                self.0.push(node.as_node());
            }
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            if is_heredoc(Some(node.opening_loc())) {
                self.0.push(node.as_node());
            } else {
                ruby_prism::visit_interpolated_x_string_node(self, node);
            }
        }
    }
    let mut f = Finder(vec![]);
    f.visit(node);
    f.0
}

/// Adds the interpolations of the inner heredocs' bodies, which the
/// Parser gem's lexer takes for the outer heredoc's own (and, for a heredoc
/// inside one of those, its body's too). `false` for a shape this does not
/// model: a single-quoted body that does not parse double-quoted, or whose
/// interpolations hold a heredoc.
fn inner_interps(heredocs: &[Node<'_>], interps: &mut Vec<(usize, usize, Child)>) -> bool {
    let interp = |b: usize, e: usize| {
        (
            b,
            e,
            Child {
                begin: b,
                end: e,
                interpolation: true,
            },
        )
    };
    for h in heredocs {
        let parts: Vec<Node<'_>> = if let Some(s) = h.as_interpolated_string_node() {
            s.parts().iter().collect()
        } else if let Some(s) = h.as_interpolated_x_string_node() {
            s.parts().iter().collect()
        } else if let Some(s) = h.as_string_node() {
            // A single-quoted body is text to Prism, Ruby to the lexer: its
            // interpolations are those of the same body double-quoted.
            if s.opening_loc()
                .is_some_and(|o| o.as_slice().contains(&b'\''))
            {
                let body = s.content_loc();
                if !requoted_interps(body.as_slice(), body.start() as usize, interps) {
                    return false;
                }
            }
            continue;
        } else {
            continue;
        };
        for part in &parts {
            let loc = part.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            if let Some(stmts) = part.as_embedded_statements_node() {
                if !inner_interps(&nested_heredocs(&stmts.as_node()), interps) {
                    return false;
                }
                interps.push(interp(b, e));
            } else if let Some(var) = part.as_embedded_variable_node() {
                let v = var.variable().location();
                interps.push((
                    b,
                    e,
                    Child {
                        begin: v.start() as usize,
                        end: v.end() as usize,
                        interpolation: false,
                    },
                ));
            }
        }
    }
    true
}

/// The interpolations of `body` (at `base`) read as a double-quoted
/// heredoc's, by parsing it as one. `false` when that does not parse or
/// holds a heredoc of its own.
fn requoted_interps(body: &[u8], base: usize, interps: &mut Vec<(usize, usize, Child)>) -> bool {
    const OPEN: &[u8] = b"<<RN_REQUOTED\n";
    let mut code = OPEN.to_vec();
    code.extend_from_slice(body);
    if !body.ends_with(b"\n") {
        code.push(b'\n');
    }
    code.extend_from_slice(b"RN_REQUOTED\n");
    let result = ruby_prism::parse(&code);
    if result.errors().next().is_some() {
        return false;
    }
    let root = result.node();
    let Some(node) = root
        .as_program_node()
        .and_then(|p| p.statements().body().iter().next())
    else {
        return false;
    };
    let Some(dstr) = node.as_interpolated_string_node() else {
        return node.as_string_node().is_some();
    };
    let at = |offset: u32| offset as usize - OPEN.len() + base;
    for part in dstr.parts().iter() {
        let loc = part.location();
        if let Some(stmts) = part.as_embedded_statements_node() {
            if !nested_heredocs(&stmts.as_node()).is_empty() {
                return false;
            }
            interps.push((
                at(loc.start()),
                at(loc.end()),
                Child {
                    begin: at(loc.start()),
                    end: at(loc.end()),
                    interpolation: true,
                },
            ));
        } else if let Some(var) = part.as_embedded_variable_node() {
            let v = var.variable().location();
            interps.push((
                at(loc.start()),
                at(loc.end()),
                Child {
                    begin: at(v.start()),
                    end: at(v.end()),
                    interpolation: false,
                },
            ));
        }
    }
    true
}

/// The translation's `visit` of a part that is not split into lines: a
/// `begin` for `#{}`, the variable of `#@a`, else the part itself (its
/// content for a bare string piece).
fn visit_part(part: &Node<'_>) -> Built {
    if part.as_embedded_statements_node().is_some() {
        let loc = part.location();
        return Built::other(loc.start() as usize, loc.end() as usize, true);
    }
    if let Some(var) = part.as_embedded_variable_node() {
        let loc = var.variable().location();
        return Built::other(loc.start() as usize, loc.end() as usize, false);
    }
    if let Some(s) = part.as_string_node()
        && s.opening_loc().is_none()
    {
        let loc = s.content_loc();
        return Built::str(
            loc.start() as usize,
            loc.end() as usize,
            s.unescaped().to_vec(),
        );
    }
    let loc = part.location();
    Built::other(loc.start() as usize, loc.end() as usize, false)
}

/// Ruby's `String#lines`: split after each `\n`.
fn ruby_lines(s: &[u8]) -> Vec<&[u8]> {
    let mut out = vec![];
    let mut start = 0;
    for (i, &b) in s.iter().enumerate() {
        if b == b'\n' {
            out.push(&s[start..=i]);
            start = i + 1;
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// `line[/(\\*)\r?\n$/, 1]&.length&.odd?` for a line from `ruby_lines`.
fn continues(line: &[u8]) -> bool {
    let Some(mut rest) = line.strip_suffix(b"\n") else {
        return false;
    };
    if let Some(r) = rest.strip_suffix(b"\r") {
        rest = r;
    }
    rest.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
}

/// The number of `\n` escapes in a line, as the translation counts them:
/// odd runs of backslashes before an `n`, less one for an escape ending the
/// line.
fn newline_escapes(line: &[u8]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < line.len() {
        if line[i] == b'\\' {
            let run = line[i..].iter().take_while(|&&b| b == b'\\').count();
            if run % 2 == 1 && line.get(i + run) == Some(&b'n') {
                count += 1;
            }
            i += run;
        } else {
            i += 1;
        }
    }
    // /(?:\A|[^\\])(?:\\\\)*\\n\z/
    if count > 0 && line.ends_with(b"n") {
        let run = line[..line.len() - 1]
            .iter()
            .rev()
            .take_while(|&&b| b == b'\\')
            .count();
        if run % 2 == 1 {
            count -= 1;
        }
    }
    count
}

/// `string_nodes_from_line_continuations` for an interpolating literal:
/// one `str` per line of the source (lines glued by a line continuation
/// count as one), valued with the matching unescaped lines.
fn line_continuation_strs(unescaped: &[u8], escaped: &[u8], start: usize) -> Vec<Built> {
    let escaped = ruby_lines(escaped);
    let unescaped = ruby_lines(unescaped);
    let mut escaped_lengths = vec![];
    let mut normalized_lengths: Vec<usize> = vec![];
    let mut do_next_tokens: Vec<bool> = vec![];
    let mut i = 0;
    while i < escaped.len() {
        // `chunk_while`: glue lines that end in a line continuation.
        let mut j = i + 1;
        while j < escaped.len() && continues(escaped[j - 1]) {
            j += 1;
        }
        let lines = &escaped[i..j];
        let bytes: usize = lines.iter().map(|l| l.len()).sum();
        escaped_lengths.push(bytes);
        // One entry per unescaped line the group makes; the last one ends
        // the token and carries the group's length.
        let n: usize = lines.iter().map(|l| newline_escapes(l)).sum();
        normalized_lengths.extend(std::iter::repeat_n(0, n));
        normalized_lengths.push(bytes);
        do_next_tokens.extend(std::iter::repeat_n(false, n));
        do_next_tokens.push(true);
        i = j;
    }
    let mut out = vec![];
    let mut offset = start;
    let mut current = vec![];
    let mut length = 0;
    let mut emitted = 0;
    for (index, line) in unescaped.iter().enumerate() {
        current.extend_from_slice(line);
        length += normalized_lengths.get(index).copied().unwrap_or(0);
        if do_next_tokens.get(index).copied().unwrap_or(false) {
            out.push(Built::str(
                offset,
                offset + length,
                std::mem::take(&mut current),
            ));
            offset += escaped_lengths.get(emitted).copied().unwrap_or(0);
            length = 0;
            emitted += 1;
        }
    }
    out
}

impl Checker<'_, '_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() || !METHODS.contains(&call.name().as_slice()) {
            return;
        }
        let Some(arg) = call.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        let Some(dstr) = arg.as_interpolated_string_node() else {
            return;
        };
        let Some(selector) = call.message_loc() else {
            return;
        };
        let (children, heredoc_body) = if self.whitequark {
            whitequark_children(&dstr, self.file.source).unwrap_or_else(|| parser_children(&dstr))
        } else {
            parser_children(&dstr)
        };
        if !children.iter().any(|c| c.interpolation) {
            return;
        }
        if self.inline_comment_docs(&children) {
            return;
        }
        if let Some(body) = heredoc_body
            && self.comment_block_docs(call, &children, body)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            selector.start() as usize,
            selector.end() as usize,
            None,
        ));
    }

    /// `inline_comment_docs?`: every interpolation's line matches
    /// `/\s*#(?!{).*/`.
    fn inline_comment_docs(&self, children: &[Child]) -> bool {
        let src = self.file.source;
        children.iter().filter(|c| c.interpolation).all(|c| {
            let line = src.line_bytes(src.line_index().line_of(c.begin));
            line.iter()
                .enumerate()
                .any(|(i, &b)| b == b'#' && line.get(i + 1) != Some(&b'{'))
        })
    }

    /// `comment_block_docs?`.
    fn comment_block_docs(
        &mut self,
        call: &CallNode<'_>,
        children: &[Child],
        body: (usize, usize),
    ) -> bool {
        let src = self.file.source;
        let index = src.line_index();

        // `heredoc_comment_blocks`: the lines of the heredoc body's line span
        // (which ends on the terminator's line).
        let mut blocks: Vec<(usize, Vec<u8>)> = vec![];
        for line0 in index.line_of(body.0)..=index.line_of(body.1) {
            merge_adjacent_comments(&src.line_bytes(line0), line0, &mut blocks);
        }
        let mut comments_text: Vec<Vec<u8>> = blocks.into_iter().map(|(_, t)| t).collect();

        // `preceding_comment_blocks`: comments on the lines of the call.
        let (sb, se) = send_range(call);
        let lines = index.line_of(sb)..=index.line_of(se);
        let all = self
            .comments
            .get_or_insert_with(|| comments(self.file.parse));
        let mut blocks: Vec<(usize, Vec<u8>)> = vec![];
        for c in all.iter() {
            let line0 = index.line_of(c.begin);
            if !lines.contains(&line0) {
                continue;
            }
            let mut text = vec![];
            src.buffer_bytes(c.begin, c.end, &mut text);
            merge_adjacent_comments(&text, line0, &mut blocks);
        }
        comments_text.extend(blocks.into_iter().map(|(_, t)| t));

        if comments_text.is_empty() {
            return false;
        }
        let binary = src.encoding().is_binary();
        let mut pattern = vec![];
        for c in children {
            if c.interpolation {
                pattern.push(Tok {
                    kind: TokKind::Any,
                    quant: Quant::Plus,
                });
                continue;
            }
            let mut text = vec![];
            src.buffer_bytes(c.begin, c.end, &mut text);
            source_to_regexp(&text, binary, &mut pattern);
        }
        let joined = units(&comments_text.concat(), binary);
        search(&pattern, &joined)
    }
}

/// `merge_adjacent_comments`: strips `/^\s*#(?!{)/` from `line` and keeps it
/// if that matched, joined with `"\n"` to the previous block when that one
/// ends on the line before.
fn merge_adjacent_comments(line: &[u8], index: usize, blocks: &mut Vec<(usize, Vec<u8>)>) {
    let Some(text) = strip_block_comment_markers(line) else {
        return;
    };
    match blocks.last_mut() {
        Some((last, prev)) if *last + 1 == index => {
            prev.push(b'\n');
            prev.extend_from_slice(&text);
            *last = index;
        }
        _ => blocks.push((index, text)),
    }
}

/// `line.gsub!(/^\s*#(?!{)/, '')`: `None` when nothing matched.
fn strip_block_comment_markers(s: &[u8]) -> Option<Vec<u8>> {
    let mut out = vec![];
    let mut pos = 0;
    let mut matched = false;
    let mut i = 0;
    while i < s.len() {
        if i == 0 || s[i - 1] == b'\n' {
            let mut q = i;
            while q < s.len() && is_space(s[q]) {
                q += 1;
            }
            if q < s.len() && s[q] == b'#' && s.get(q + 1) != Some(&b'{') {
                out.extend_from_slice(&s[pos..i]);
                pos = q + 1;
                i = q + 1;
                matched = true;
                continue;
            }
        }
        i += 1;
    }
    if !matched {
        return None;
    }
    out.extend_from_slice(&s[pos..]);
    Some(out)
}

/// `source.gsub(/\s*#(?!{).*/, '')`.
fn strip_comments(s: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    let mut pos = 0;
    while let Some(h) = (pos..s.len()).find(|&h| s[h] == b'#' && s.get(h + 1) != Some(&b'{')) {
        let mut p = h;
        while p > pos && is_space(s[p - 1]) {
            p -= 1;
        }
        let e = s[h..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(s.len(), |k| h + k);
        out.extend_from_slice(&s[pos..p]);
        pos = e;
    }
    out.extend_from_slice(&s[pos..]);
    out
}

/// What `String#strip`/`#lstrip` remove: NUL and ASCII whitespace.
fn is_strip_space(b: u8) -> bool {
    b == 0 || is_space(b)
}

/// RuboCop's `String#blank?`: `empty? || lstrip.empty?`.
fn blank(s: &[u8]) -> bool {
    s.iter().all(|&b| is_strip_space(b))
}

/// `source_to_regexp`, appended to `pattern`: `\s+` for blank text, nothing
/// for text that is only a comment, else `\s*` and the stripped text with
/// each `\#` matching `\\?#`.
fn source_to_regexp(source: &[u8], binary: bool, pattern: &mut Vec<Tok>) {
    if blank(source) {
        pattern.push(Tok {
            kind: TokKind::Ws,
            quant: Quant::Plus,
        });
        return;
    }
    let source = strip_comments(source);
    if blank(&source) {
        return;
    }
    let b = source.iter().position(|&b| !is_strip_space(b)).unwrap_or(0);
    let e = source
        .iter()
        .rposition(|&b| !is_strip_space(b))
        .map_or(b, |e| e + 1);
    let stripped = &source[b..e];
    pattern.push(Tok {
        kind: TokKind::Ws,
        quant: Quant::Star,
    });
    let mut start = 0;
    let mut i = 0;
    let mut segments = vec![];
    while i + 1 < stripped.len() {
        if stripped[i] == b'\\' && stripped[i + 1] == b'#' {
            segments.push(&stripped[start..i]);
            i += 2;
            start = i;
        } else {
            i += 1;
        }
    }
    segments.push(&stripped[start..]);
    for (k, seg) in segments.iter().enumerate() {
        if k > 0 {
            pattern.push(Tok {
                kind: TokKind::Lit(u32::from(b'\\')),
                quant: Quant::Opt,
            });
            pattern.push(Tok {
                kind: TokKind::Lit(u32::from(b'#')),
                quant: Quant::One,
            });
        }
        for u in units(seg, binary) {
            pattern.push(Tok {
                kind: TokKind::Lit(u),
                quant: Quant::One,
            });
        }
    }
}

/// The characters of `s` as the regexp engine sees them: code points of
/// UTF-8 text, bytes of a binary source.
fn units(s: &[u8], binary: bool) -> Vec<u32> {
    if binary {
        return s.iter().map(|&b| u32::from(b)).collect();
    }
    String::from_utf8_lossy(s).chars().map(u32::from).collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    /// `.`: any character but `\n`.
    Any,
    /// `\s`: ASCII whitespace.
    Ws,
    Lit(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Quant {
    One,
    Opt,
    Star,
    Plus,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Tok {
    kind: TokKind,
    quant: Quant,
}

impl TokKind {
    fn matches(self, c: u32) -> bool {
        match self {
            TokKind::Any => c != u32::from(b'\n'),
            TokKind::Ws => c < 0x80 && is_space(c as u8),
            TokKind::Lit(l) => l == c,
        }
    }
}

/// Whether `pattern` matches anywhere in `text` (`Regexp#match?`).
fn search(pattern: &[Tok], text: &[u32]) -> bool {
    let m = pattern.len();
    let mut mark = vec![usize::MAX; m + 1];
    let mut cur: Vec<usize> = vec![];
    let mut next: Vec<usize> = vec![];
    // Adds `s` and the states reachable from it without input.
    let add = |s: usize, set: &mut Vec<usize>, mark: &mut Vec<usize>, gen_: usize| {
        let mut s = s;
        while s <= m && mark[s] != gen_ {
            mark[s] = gen_;
            set.push(s);
            if s < m && matches!(pattern[s].quant, Quant::Opt | Quant::Star) {
                s += 1;
            } else {
                break;
            }
        }
    };
    let mut gen_ = 0;
    add(0, &mut cur, &mut mark, gen_);
    for (i, &c) in text.iter().enumerate() {
        if cur.contains(&m) {
            return true;
        }
        gen_ = i + 1;
        next.clear();
        for &s in &cur {
            if s == m || !pattern[s].kind.matches(c) {
                continue;
            }
            match pattern[s].quant {
                Quant::One | Quant::Opt => add(s + 1, &mut next, &mut mark, gen_),
                Quant::Star | Quant::Plus => {
                    add(s, &mut next, &mut mark, gen_);
                    add(s + 1, &mut next, &mut mark, gen_);
                }
            }
        }
        // Unanchored: a match may start at the next character.
        add(0, &mut next, &mut mark, gen_);
        std::mem::swap(&mut cur, &mut next);
    }
    cur.contains(&m)
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    fn offenses(src: &str) -> Vec<(usize, usize)> {
        offenses_for(src, "3.4")
    }

    fn offenses_for(src: &str, target: &str) -> Vec<(usize, usize)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-document-dynamic-eval-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: {target}\n"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = DocumentDynamicEvalDefinition
            .configure(&cop_config, &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        cop.investigate(&file)
            .iter()
            .map(|o| (o.begin, o.end))
            .collect()
    }

    #[test]
    fn registers_undocumented_heredoc() {
        let src = "class_eval <<-EOT, __FILE__, __LINE__ + 1\n  def #{m}(*a)\n    to_str.#{m}(*a)\n  end\nEOT\n";
        assert_eq!(offenses(src), [(0, 10)]);
    }

    #[test]
    fn accepts_inline_and_block_docs() {
        let inline = "class_eval <<-EOT\n  def #{m}(*a) # def foo(*a)\n  end\nEOT\n";
        assert!(offenses(inline).is_empty());
        let block =
            "class_eval <<-EOT\n  # def capitalize(*a)\n  # end\n  def #{m}(*a)\n  end\nEOT\n";
        assert!(offenses(block).is_empty());
        let preceding = "class_eval(\n  # def capitalize(*a)\n  # end\n  <<-EOT\n    def #{m}(*a)\n    end\n  EOT\n)\n";
        assert!(offenses(preceding).is_empty());
        let wrong = "class_eval <<-EOT\n  # def capitalize(*b)\n  def #{m}(*a)\n  end\nEOT\n";
        assert_eq!(offenses(wrong), [(0, 10)]);
    }

    #[test]
    fn ignores_concatenation_and_safe_navigation() {
        assert!(offenses("eval(\"a\" \"#{b}\")\n").is_empty());
        assert!(offenses("x&.eval(\"a#{b}\")\n").is_empty());
        assert_eq!(offenses("x.eval(\"a#{b}\")\n"), [(2, 6)]);
    }

    #[test]
    fn matcher_is_character_based() {
        let any = Tok {
            kind: TokKind::Any,
            quant: Quant::Plus,
        };
        assert!(!search(&[any, any], &units("é".as_bytes(), false)));
        assert!(search(&[any, any], &units("é".as_bytes(), true)));
        assert!(search(&[any], &units(b"a", false)));
        assert!(!search(&[any], &units(b"\n", false)));
    }

    #[test]
    fn gsubs() {
        assert_eq!(strip_comments(b"a  # b\n c # d"), b"a\n c");
        assert_eq!(strip_comments(b"a #{b} # c"), b"a #{b}");
        assert_eq!(strip_block_comment_markers(b"  # x"), Some(b" x".to_vec()));
        assert_eq!(strip_block_comment_markers(b"  #{x}"), None);
        assert_eq!(
            strip_block_comment_markers(b"=begin\n\n  # x\n=end\n"),
            Some(b"=begin\n x\n=end\n".to_vec())
        );
    }

    #[test]
    fn squiggly_indentation_is_not_a_child() {
        // Upstream's regexp is `.+\s+`: "x y" matches. A `\s+` for the
        // indentation before `#{a}` would need whitespace first.
        assert!(offenses("class_eval <<~EOT\n  #x y\n  #{a}\nEOT\n").is_empty());
        assert_eq!(
            offenses("class_eval <<-EOT\n  #x y\n  #{a}\nEOT\n"),
            [(0, 10)]
        );
        // A tab the dedent can't remove stays.
        assert_eq!(
            offenses("class_eval <<~EOT\n  #x y\n\t#{a}\nEOT\n"),
            [(0, 10)]
        );
    }

    #[test]
    fn line_continuations() {
        let strs = |unescaped: &[u8], escaped: &[u8]| -> Vec<(usize, usize, Vec<u8>)> {
            line_continuation_strs(unescaped, escaped, 10)
                .into_iter()
                .map(|b| (b.child.begin, b.child.end, b.value.unwrap()))
                .collect()
        };
        assert_eq!(
            strs(b"ab\nc\n", b"a\\\nb\nc\n"),
            [(10, 15, b"ab\n".to_vec()), (15, 17, b"c\n".to_vec())]
        );
        // `"".lines` is empty: a piece that is only a continuation is no `str`.
        assert!(strs(b"", b"\\\n").is_empty());
        assert_eq!(
            strs(b"\nd\ne\n", b"\nd\\ne\n"),
            [(10, 11, b"\n".to_vec()), (11, 16, b"d\ne\n".to_vec())]
        );
        assert_eq!(newline_escapes(b"a\\nb\\\\n\\n"), 1);
    }

    #[test]
    fn whitequark_lexer_shapes() {
        // Parser keeps the str after `#{a}` with its continuation, so the
        // regexp needs a backslash the comment lacks; the translation's
        // str is "  y\n".
        let src = "class_eval <<~EOT\n  # x y\n  #{a}\\\n  y\nEOT\n";
        assert_eq!(offenses_for(src, "3.2"), [(0, 10)]);
        assert!(offenses_for(src, "3.4").is_empty());
        // An escaped backslash ending a squiggly line has the value "\\\n":
        // the dedenter empties and drops it.
        let src = "eval(\n  # a\n  # b\n  <<~A)\n    \n\\\\\n#{x}\nA\n";
        assert!(offenses_for(src, "3.2").is_empty());
        assert_eq!(offenses_for(src, "3.4"), [(0, 4)]);
    }

    #[test]
    fn whitequark_nested_heredoc_bodies() {
        // Parser's lexer reads an inner heredoc's body as the outer's text,
        // its interpolations (even a single-quoted body's) included.
        let src =
            "class_eval <<~RUBY\n  # a x\n  # end\n  a #{<<~A}\n    in #{y}\n  A\n  end\nRUBY\n";
        assert_eq!(offenses_for(src, "3.2"), [(0, 10)]);
        assert!(offenses_for(src, "3.4").is_empty());
        let src = "class_eval <<~RUBY\n  # a x\n  # in x\n  # A\n  # end\n  a #{<<~'A'}\n    in #{y}\n  A\n  end\nRUBY\n";
        assert!(offenses_for(src, "3.2").is_empty());
        assert_eq!(offenses_for(src, "3.4"), [(0, 10)]);
        let src = "class_eval <<~RUBY\n  a #{<<~A} # doc\n    in #{y}\n  A\nRUBY\n";
        assert_eq!(offenses_for(src, "3.2"), [(0, 10)]);
        assert!(offenses_for(src, "3.4").is_empty());
        // A body inside its own multiline interpolation is not reread.
        let src = "class_eval <<~RUBY\n  #{foo(<<~A) # doc\n    #{bar}\n  A\n  }\n  #{baz}\nRUBY\n";
        assert_eq!(offenses_for(src, "3.2"), [(0, 10)]);
        assert_eq!(offenses_for(src, "3.4"), [(0, 10)]);
    }

    #[test]
    fn dedenter() {
        let mut d = Dedenter {
            level: 2,
            at_line_begin: true,
        };
        let mut v = b"  a\\\n  b\n".to_vec();
        d.dedent(&mut v);
        assert_eq!(v, b"ab\n");
        let mut v = b"\\\n".to_vec();
        d.dedent(&mut v);
        assert!(v.is_empty());
        let mut v = b"\t".to_vec();
        d.dedent(&mut v);
        assert_eq!(v, b"\t");
        assert_eq!(escape(b"\\n"), (1, b'\\'));
        assert_eq!(escape(b"040"), (3, b' '));
        assert_eq!(escape(b"u{9}"), (4, b'\t'));
    }
}
