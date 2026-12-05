//! `Style/RegexpLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_regexp`, on the Parser
//! gem's AST. What it reads, and where it comes from in Prism:
//!
//! * every `regexp` node: Prism's `RegularExpressionNode`,
//!   `InterpolatedRegularExpressionNode` and their `MatchLastLine` forms (a
//!   regexp in a condition, or under `!`/`not`), which Parser wraps in
//!   `match_current_line`;
//! * `loc.begin` (`/` or `%r(`), `loc.end` (the closing delimiter alone;
//!   Prism's closing location also covers the options) and `extended?`;
//! * the `str` children, by source (`node_body`) and by value (`content`).
//!   Parser makes one `str` per physical line of each literal part (a
//!   `\`-newline continuation does not split) and leaves `#{}`, `#@ivar`
//!   parts out. A `str` value is its source with `\`-newline removed and an
//!   escaped delimiter unescaped unless it is a regexp metacharacter
//!   (Parser's `REGEXP_META_CHARACTERS`); only its first character matters;
//! * the parent's `call_type?`: the regexp is the receiver or an argument
//!   of a `send`/`csend`. Parser has no index nodes here, so `a[/x/]`,
//!   `a[/x/] += 1` (and `||=`, `&&=`, multiple assignment targets) and
//!   `/x/.b += 1` targets are sends. Not calls: `match_current_line` (Prism's
//!   `MatchLastLine*`), and `match_with_lvasgn`, which Parser builds for
//!   every `regexp =~ x` operator whose regexp has no interpolation (Prism's
//!   `MatchWriteNode` only has named captures);
//! * `first_argument_of_command?`: the regexp is the call's first argument
//!   and the call has no `(`...`)`, is no operator method and no setter
//!   (`loc.operator`, Prism's attribute-write flag).
//!
//! Text is examined as Parser's buffer holds it (UTF-8, CRLF as LF) and
//! positions are mapped back to the raw source. The correction only
//! replaces ranges, so it is a list of `edits` (including no-op
//! replacements, which upstream makes too), in source order.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArgumentsNode, Location, Node, NodeList, Visit};
use std::borrow::Cow;
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/RegexpLiteral";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RegexpLiteral),
    notes: "0 diffs vs 1.92.3 (offenses, -a, -A) on the repo and spec corpora; all 3 styles x AllowInnerSlashes x %r delimiters {} () [] <> || !! //, omit_parentheses, Ruby 2.7/3.4, parser_prism, CRLF, multibyte, &., match_current_line, escaped delimiters on a 48-config edge file and 3 option sets on the real-world repos",
};

const MSG_USE_SLASHES: &str = "Use `//` around regular expression.";
const MSG_USE_PERCENT_R: &str = "Use `%r` around regular expression.";

/// `DELIMITERS_KEEPING_ESCAPE`.
const DELIMITERS_KEEPING_ESCAPE: &[u8] = b"$*+.?^|()[]{}<>";

/// Parser's `REGEXP_META_CHARACTERS`.
const REGEXP_META_CHARACTERS: &[u8] = b"\\$()*+.<>?[]^{|}";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Slashes,
    PercentR,
    Mixed,
}

/// The native-cop hook ([`super::NativeCop`]).
pub struct RegexpLiteral;

impl super::NativeCop for RegexpLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a style outside
        // `SupportedStyles`: the bridge reproduces that.
        let name = cop_config
            .str("EnforcedStyle")
            .ok_or("EnforcedStyle is not a string")?;
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == name)
        {
            return Err(format!("unsupported EnforcedStyle {name}"));
        }
        let style = match name {
            "slashes" => Style::Slashes,
            "percent_r" => Style::PercentR,
            "mixed" => Style::Mixed,
            _ => return Err(format!("unsupported EnforcedStyle {name}")),
        };
        let allow_inner_slashes = cop_config
            .get("AllowInnerSlashes")
            .is_some_and(Value::truthy);
        // `config.for_cop('Style/PercentLiteralDelimiters')['PreferredDelimiters']['%r'].chars`
        let pld = config.for_cop_owned("Style/PercentLiteralDelimiters");
        let preferred = match pld.get("PreferredDelimiters") {
            Some(Value::Hash(h)) => match h.get(&Value::str("%r")) {
                Some(Value::Str(s)) if s.is_ascii() && s.len() >= 2 => {
                    let b = s.as_bytes();
                    (b[0], b[1])
                }
                other => return Err(format!("unsupported %r PreferredDelimiters {other:?}")),
            },
            other => return Err(format!("unsupported PreferredDelimiters {other:?}")),
        };
        let mcwap = config.for_cop_owned("Style/MethodCallWithArgsParentheses");
        let omit_parentheses = matches!(
            mcwap.get("EnforcedStyle"),
            Some(Value::Str(s)) if s == "omit_parentheses"
        );
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Configured {
            style,
            allow_inner_slashes,
            preferred,
            omit_parentheses,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    style: Style,
    allow_inner_slashes: bool,
    /// The `%r` entry of `Style/PercentLiteralDelimiters`'
    /// `PreferredDelimiters` (its first two characters).
    preferred: (u8, u8),
    /// `Style/MethodCallWithArgsParentheses` `EnforcedStyle` is
    /// `omit_parentheses`.
    omit_parentheses: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), self)
    }
}

fn check(source: &SourceFile, root: &Node<'_>, cfg: &Configured) -> Vec<Offense> {
    let buffer = Buffer::new(source);
    let mut v = Checker {
        source,
        buffer,
        cfg,
        parents: HashMap::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

/// Parser's buffer source (UTF-8, CRLF as LF) with the map back to raw.
struct Buffer<'a> {
    bytes: Cow<'a, [u8]>,
    /// Raw offset of every buffer byte, plus the end; `None`: identity.
    map: Option<Vec<u32>>,
}

impl<'a> Buffer<'a> {
    fn new(source: &'a SourceFile) -> Buffer<'a> {
        match source.buffer_source() {
            Some((bytes, map)) => Buffer {
                bytes: Cow::Owned(bytes),
                map: Some(map),
            },
            None => Buffer {
                bytes: Cow::Borrowed(&source.raw),
                map: None,
            },
        }
    }

    fn buf_pos(&self, raw: usize) -> usize {
        match &self.map {
            None => raw,
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
        }
    }

    fn raw_pos(&self, buf: usize) -> usize {
        match &self.map {
            None => buf,
            Some(m) => m[buf] as usize,
        }
    }
}

/// How Parser sees the parent of a regexp.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Parent {
    /// Not a `send`/`csend`.
    NotCall,
    /// A `send`/`csend`; whether `first_argument_of_command?` holds.
    Call { first_argument_of_command: bool },
}

struct Checker<'a> {
    source: &'a SourceFile,
    buffer: Buffer<'a>,
    cfg: &'a Configured,
    /// Parents of regexps, keyed by the regexp's start offset, recorded
    /// when the parent is visited (before its children).
    parents: HashMap<usize, Parent>,
    offenses: Vec<Offense>,
}

fn is_regexp(node: &Node<'_>) -> bool {
    node.as_regular_expression_node().is_some()
        || node.as_interpolated_regular_expression_node().is_some()
}

fn start(node: &Node<'_>) -> usize {
    node.location().start() as usize
}

/// A regexp as `on_regexp` sees it.
struct Regexp {
    /// `loc.expression` (raw).
    expression: (usize, usize),
    /// `loc.begin` (raw).
    begin: (usize, usize),
    /// `loc.end`, the closing delimiter (raw).
    end: (usize, usize),
    extended: bool,
    /// Literal parts (raw ranges), in order.
    parts: Vec<(usize, usize)>,
    /// Whether Parser's parent is a match_current_line.
    match_current_line: bool,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn closing_delimiter(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.start() as usize + 1)
}

fn string_parts(parts: NodeList<'_>) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = vec![];
    for p in parts.iter() {
        let Some(s) = p.as_string_node() else {
            continue;
        };
        let (b, e) = range(&s.location());
        if b == e {
            continue;
        }
        // Contiguous literal parts are one literal stretch in Parser.
        match out.last_mut() {
            Some(last) if last.1 == b => last.1 = e,
            _ => out.push((b, e)),
        }
    }
    out
}

fn regexp(node: &Node<'_>) -> Option<Regexp> {
    let content = |loc: Location<'_>| {
        let r = range(&loc);
        if r.0 == r.1 {
            vec![]
        } else {
            vec![r]
        }
    };
    if let Some(n) = node.as_regular_expression_node() {
        return Some(Regexp {
            expression: range(&n.location()),
            begin: range(&n.opening_loc()),
            end: closing_delimiter(&n.closing_loc()),
            extended: n.is_extended(),
            parts: content(n.content_loc()),
            match_current_line: false,
        });
    }
    if let Some(n) = node.as_interpolated_regular_expression_node() {
        return Some(Regexp {
            expression: range(&n.location()),
            begin: range(&n.opening_loc()),
            end: closing_delimiter(&n.closing_loc()),
            extended: n.is_extended(),
            parts: string_parts(n.parts()),
            match_current_line: false,
        });
    }
    if let Some(n) = node.as_match_last_line_node() {
        return Some(Regexp {
            expression: range(&n.location()),
            begin: range(&n.opening_loc()),
            end: closing_delimiter(&n.closing_loc()),
            extended: n.is_extended(),
            parts: content(n.content_loc()),
            match_current_line: true,
        });
    }
    if let Some(n) = node.as_interpolated_match_last_line_node() {
        return Some(Regexp {
            expression: range(&n.location()),
            begin: range(&n.opening_loc()),
            end: closing_delimiter(&n.closing_loc()),
            extended: n.is_extended(),
            parts: string_parts(n.parts()),
            match_current_line: true,
        });
    }
    None
}

/// Splits buffer bytes `b..e` into Parser's `str` children: after every
/// newline not escaped by an odd number of backslashes.
fn line_chunks(buf: &[u8], b: usize, e: usize, out: &mut Vec<(usize, usize)>) {
    let mut start = b;
    for i in b..e {
        if buf[i] != b'\n' {
            continue;
        }
        let backslashes = buf[start..i]
            .iter()
            .rev()
            .take_while(|&&c| c == b'\\')
            .count();
        if backslashes % 2 == 1 {
            continue;
        }
        out.push((start, i + 1));
        start = i + 1;
    }
    if start < e {
        out.push((start, e));
    }
}

/// `balanced_delimiters?`: `text.scan(/\\.|[()]/)` and friends.
fn balanced_delimiters(text: &[u8], opening: u8, closing: u8) -> bool {
    let mut depth: i64 = 0;
    let mut i = 0;
    while i < text.len() {
        let c = text[i];
        // `\\.`: `.` matches anything but a newline. A multi-byte
        // character's other bytes are never brackets.
        if c == b'\\' && i + 1 < text.len() && text[i + 1] != b'\n' {
            i += 2;
            continue;
        }
        if c == opening {
            depth += 1;
        } else if c == closing {
            depth -= 1;
            if depth < 0 {
                return false;
            }
        }
        i += 1;
    }
    depth == 0
}

/// `text.index(pattern, index + 1)` repeatedly, from -1.
fn inner_slash_indices(text: &[u8], pattern: &[u8]) -> Vec<usize> {
    let mut indices = vec![];
    let mut from = 0;
    while from + pattern.len() <= text.len() {
        match text[from..]
            .windows(pattern.len())
            .position(|w| w == pattern)
        {
            Some(i) => {
                indices.push(from + i);
                from = from + i + 1;
            }
            None => break,
        }
    }
    indices
}

/// `escaped_delimiter_indices`.
fn escaped_delimiter_indices(text: &[u8], delimiter: u8) -> Vec<usize> {
    let mut indices = vec![];
    let mut index = 0;
    while let Some(i) = text
        .get(index..)
        .and_then(|t| t.iter().position(|&c| c == b'\\'))
    {
        let i = index + i;
        if text.get(i + 1) == Some(&delimiter) {
            indices.push(i);
        }
        index = i + 2;
    }
    indices
}

impl Checker<'_> {
    fn buf(&self) -> &[u8] {
        &self.buffer.bytes
    }

    fn record(&mut self, node: &Node<'_>, parent: Parent) {
        if is_regexp(node) {
            self.parents.entry(start(node)).or_insert(parent);
        }
    }

    fn record_args(&mut self, args: Option<ArgumentsNode<'_>>, first_argument_of_command: bool) {
        let Some(args) = args else {
            return;
        };
        for (i, a) in args.arguments().iter().enumerate() {
            self.record(
                &a,
                Parent::Call {
                    first_argument_of_command: i == 0 && first_argument_of_command,
                },
            );
        }
    }

    fn not_first(&mut self, node: Option<Node<'_>>) {
        if let Some(n) = node {
            self.record(
                &n,
                Parent::Call {
                    first_argument_of_command: false,
                },
            );
        }
    }

    fn on_regexp(&mut self, node: &Node<'_>) {
        let Some(re) = regexp(node) else {
            return;
        };
        let parent = if re.match_current_line {
            Parent::NotCall
        } else {
            self.parents
                .get(&re.expression.0)
                .copied()
                .unwrap_or(Parent::NotCall)
        };
        let b = &self.buffer;
        let begin = (b.buf_pos(re.begin.0), b.buf_pos(re.begin.1));
        let end = (b.buf_pos(re.end.0), b.buf_pos(re.end.1));
        let mut chunks = vec![];
        for &(s, e) in &re.parts {
            line_chunks(self.buf(), b.buf_pos(s), b.buf_pos(e), &mut chunks);
        }
        let buf = self.buf();
        let open = &buf[begin.0..begin.1];
        let slash = open == b"/";
        let body: Vec<u8> = chunks
            .iter()
            .flat_map(|&(s, e)| buf[s..e].iter().copied())
            .collect();
        let (opening, closing) = self.cfg.preferred;

        // percent_r_delimiters_conflict?
        if slash
            && matches!(
                (opening, closing),
                (b'(', b')') | (b'[', b']') | (b'{', b'}') | (b'<', b'>')
            )
            && !balanced_delimiters(&body, opening, closing)
        {
            return;
        }

        let style = self.cfg.style;
        let disallowed_slash = !self.cfg.allow_inner_slashes && body.contains(&b'/');
        let idx = self.source.line_index();
        let single_line = idx.line_of(re.expression.0) == idx.line_of(re.expression.1);
        let message = if slash {
            let allowed = (style == Style::Slashes && !disallowed_slash)
                || (style == Style::Mixed && single_line && !disallowed_slash);
            (!allowed).then_some(MSG_USE_PERCENT_R)
        } else {
            let allowed = (style == Style::Slashes && disallowed_slash)
                || style == Style::PercentR
                || (style == Style::Mixed && !single_line)
                || disallowed_slash
                || self.allowed_omit_parentheses(parent, open, &end, &chunks);
            (!allowed).then_some(MSG_USE_SLASHES)
        };
        let Some(message) = message else {
            return;
        };

        // calculate_replacement
        let (first, last): (Vec<u8>, Vec<u8>) = if slash {
            (vec![b'%', b'r', opening], vec![closing])
        } else {
            (b"/".to_vec(), b"/".to_vec())
        };
        let mut edits = vec![];
        let mut replace = |s: usize, e: usize, text: &[u8]| {
            edits.push(Edit {
                begin: self.buffer.raw_pos(s),
                end: self.buffer.raw_pos(e),
                replacement: text.to_vec(),
                replacement_json: None,
            });
        };
        // correct_delimiters
        replace(begin.0, begin.1, &first);
        replace(end.0, end.1, &last);
        // correct_inner_slashes
        let inner_slash_for = |delim: &[u8]| -> &'static [u8] {
            if delim == b"/" || delim == b"%r/" {
                b"\\/"
            } else {
                b"/"
            }
        };
        let pattern = inner_slash_for(open);
        let replacement = inner_slash_for(&first);
        for &(s, e) in &chunks {
            for i in inner_slash_indices(&buf[s..e], pattern) {
                replace(s + i, s + i + pattern.len(), replacement);
            }
        }
        // correct_escaped_delimiters
        if !slash {
            let delimiter = *open.last().expect("delimiter");
            if delimiter != b'/' && !DELIMITERS_KEEPING_ESCAPE.contains(&delimiter) {
                for &(s, e) in &chunks {
                    let text = &buf[s..e];
                    for i in escaped_delimiter_indices(text, delimiter) {
                        let next = text.get(i + 2).copied();
                        let r: &[u8] =
                            if delimiter == b'#' && matches!(next, Some(b'{' | b'@' | b'$')) {
                                if re.extended {
                                    b"#\\"
                                } else {
                                    b"\\#"
                                }
                            } else {
                                std::slice::from_ref(&delimiter)
                            };
                        replace(s + i, s + i + 2, r);
                    }
                }
            }
        }

        // Upstream's corrector reports its replacements in source order.
        edits.sort_by_key(|e| (e.begin, e.end));

        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: re.expression.0,
            end: re.expression.1,
            correctable: true,
            edits,
            ..Default::default()
        });
    }

    /// `allowed_omit_parentheses_with_percent_r_literal?`.
    fn allowed_omit_parentheses(
        &self,
        parent: Parent,
        open: &[u8],
        end: &(usize, usize),
        chunks: &[(usize, usize)],
    ) -> bool {
        let Parent::Call {
            first_argument_of_command,
        } = parent
        else {
            return false;
        };
        let first = self.content_first_char(open, end, chunks);
        if matches!(first, Some(b' ' | b'=')) {
            return true;
        }
        if first_argument_of_command && first.is_some_and(crate::cops::util::is_space) {
            return true;
        }
        self.cfg.omit_parentheses
    }

    /// The first byte of `node.content` (the `str` children's values).
    fn content_first_char(
        &self,
        open: &[u8],
        end: &(usize, usize),
        chunks: &[(usize, usize)],
    ) -> Option<u8> {
        let buf = self.buf();
        let start_delim = *open.last().expect("delimiter");
        let end_delim = buf[end.0];
        for &(s, e) in chunks {
            let text = &buf[s..e];
            let mut i = 0;
            while i < text.len() {
                if text[i] != b'\\' {
                    return Some(text[i]);
                }
                match text.get(i + 1) {
                    // A line continuation leaves nothing.
                    Some(b'\n') => i += 2,
                    // `munge_escape?`: an escaped delimiter is written
                    // without the backslash unless it is a metacharacter.
                    Some(&c)
                        if (c == start_delim || c == end_delim)
                            && !REGEXP_META_CHARACTERS.contains(&c) =>
                    {
                        return Some(c);
                    }
                    _ => return Some(b'\\'),
                }
            }
        }
        None
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let name = node.name().as_slice();
        if let Some(r) = node.receiver() {
            // `regexp =~ x` with a static regexp is a `match_with_lvasgn`.
            let parent = if name == b"=~"
                && node.call_operator_loc().is_none()
                && r.as_regular_expression_node().is_some()
            {
                Parent::NotCall
            } else {
                Parent::Call {
                    first_argument_of_command: false,
                }
            };
            self.record(&r, parent);
        }
        let parenthesized = node.closing_loc().is_some_and(|l| l.as_slice() == b")");
        let command = !parenthesized
            && !crate::cops::util::operator_method(name)
            && !node.is_attribute_write();
        self.record_args(node.arguments(), command);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        if let Some(r) = node.call().receiver() {
            self.record(&r, Parent::NotCall);
        }
        ruby_prism::visit_match_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.not_first(node.receiver());
        self.record_args(node.arguments(), false);
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.not_first(node.receiver());
        self.record_args(node.arguments(), false);
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.not_first(node.receiver());
        self.record_args(node.arguments(), false);
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        self.not_first(Some(node.receiver()));
        self.record_args(node.arguments(), false);
        ruby_prism::visit_index_target_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.not_first(node.receiver());
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.not_first(node.receiver());
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.not_first(node.receiver());
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        self.not_first(Some(node.receiver()));
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.on_regexp(&node.as_node());
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.on_regexp(&node.as_node());
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_regexp(&node.as_node());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn cfg(style: Style, allow: bool, preferred: &str, omit: bool) -> Configured {
        let p = preferred.as_bytes();
        Configured {
            style,
            allow_inner_slashes: allow,
            preferred: (p[0], p[1]),
            omit_parentheses: omit,
        }
    }

    /// (source, message) of each offense, and the corrected source.
    fn run(src: &str, cfg: &Configured) -> (Vec<(String, String)>, String) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &result.node(), cfg);
        offs.sort_by_key(|o| o.begin);
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = offs.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        let offs = offs
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        (offs, out)
    }

    #[test]
    fn slashes() {
        let c = cfg(Style::Slashes, false, "{}", false);
        let (offs, out) = run("a = /home\\//\nb = %r{a}\nc = %r{a/}\n", &c);
        assert_eq!(
            offs,
            vec![
                ("/home\\//".into(), MSG_USE_PERCENT_R.into()),
                ("%r{a}".into(), MSG_USE_SLASHES.into()),
            ]
        );
        assert_eq!(out, "a = %r{home/}\nb = /a/\nc = %r{a/}\n");
        // Unbalanced braces keep the slashes.
        assert!(run("x = /{\\//\n", &c).0.is_empty());
    }

    #[test]
    fn escaped_delimiters() {
        let c = cfg(Style::Slashes, false, "{}", false);
        assert_eq!(run("foo = %r#a\\#{b}#x\n", &c).1, "foo = /a#\\{b}/x\n");
        assert_eq!(run("foo = %r#a\\#{b}#\n", &c).1, "foo = /a\\#{b}/\n");
        assert_eq!(run("foo = %r-[a\\-z]-\n", &c).1, "foo = /[a-z]/\n");
    }

    #[test]
    fn method_arguments() {
        let c = cfg(Style::Slashes, false, "{}", false);
        assert!(run("do_something %r/ regexp/\n", &c).0.is_empty());
        assert!(run("do_something %r{\n  regexp\n}x\n", &c).0.is_empty());
        assert_eq!(run("do_something(%r{\n  a\n}x)\n", &c).0.len(), 1);
        assert_eq!(run("foo =~ %r{\n  a\n}x\n", &c).0.len(), 1);
        // `match_with_lvasgn` and `match_current_line` are no calls.
        assert_eq!(run("%r{ a} =~ x\n", &c).0.len(), 1);
        assert_eq!(run("x if !%r{ a}\n", &c).0.len(), 1);
        assert!(run("%r{ a}.match(x)\n", &c).0.is_empty());
        assert!(run("a[%r{ a}] += 1\n", &c).0.is_empty());
        let omit = cfg(Style::Slashes, false, "{}", true);
        assert!(run("foo&.do_something %r/regexp/\n", &omit).0.is_empty());
        assert_eq!(run("%r/regexp/\n", &omit).0.len(), 1);
    }

    #[test]
    fn crlf_and_mixed() {
        let c = cfg(Style::Mixed, false, "{}", false);
        let (offs, out) = run("foo = /\r\n  a\\/\r\n/x\r\n", &c);
        assert_eq!(offs.len(), 1);
        assert_eq!(out, "foo = %r{\r\n  a/\r\n}x\r\n");
    }
}
