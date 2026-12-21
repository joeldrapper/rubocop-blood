//! `Style/StringLiterals`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) defines the cop on the Parser gem's AST, so the
//! work here is mostly reconstructing which Parser node a Prism node becomes:
//!
//! * A `'`/`"` literal whose content spans several *physical* lines is a
//!   `dstr` with one `str` child per line in Parser (a `\`-newline line
//!   continuation inside an interpolating literal does not split). Prism has
//!   a single `StringNode`. `on_str` never sees such a literal; only the
//!   `ConsistentQuotesInMultiline` path (`on_dstr`) does.
//! * Adjacent literals (`"a" "b"`) are a `dstr` whose children are the
//!   delimited literals; Prism has an `InterpolatedStringNode` without an
//!   opening whose parts carry their own openings.
//! * `#{}` is a `begin` child. `inside_interpolation?` asks whether a `begin`
//!   ancestor sits below a `dstr`/`dsym`/`regexp` ancestor; in Prism terms,
//!   whether the node is inside an `EmbeddedStatementsNode` of an
//!   `InterpolatedString`/`Symbol`/`RegularExpression`/`MatchLastLine` node.
//!   Interpolation in backticks (`xstr`) does not count.
//! * `on_regexp` ignores the whole regexp, and `on_dstr` ignores the `dstr`
//!   it inspected; `part_of_ignored_node?` is a position check, which for the
//!   nodes this cop reports is equivalent to having that node as an ancestor.

use super::nodes::{Id, Kind, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{InterpolatedStringNode, Node, StringNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/StringLiterals";

const MSG_SINGLE: &str =
    "Prefer single-quoted strings when you don't need string interpolation or special symbols.";
const MSG_DOUBLE: &str = "Prefer double-quoted strings unless you need single quotes to avoid extra backslashes for escaping.";
const MSG_INCONSISTENT: &str = "Inconsistent quote style.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcedStyle {
    SingleQuotes,
    DoubleQuotes,
}

#[derive(Debug, Clone)]
pub struct Config {
    pub style: EnforcedStyle,
    pub consistent_quotes_in_multiline: bool,
    /// `Severity:` override; the department default is `convention`.
    pub severity: Severity,
    /// `AutoCorrect: false` (or `disabled`): upstream then reports offenses
    /// as not correctable and offers no edits.
    pub autocorrect: bool,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            style: EnforcedStyle::SingleQuotes,
            consistent_quotes_in_multiline: false,
            severity: Severity::Convention,
            autocorrect: true,
        }
    }
}

impl Config {
    /// Reads `{"EnforcedStyle": ..., "ConsistentQuotesInMultiline": ...}`;
    /// missing keys keep their defaults.
    pub fn from_json(v: &serde_json::Value) -> Result<Config, String> {
        let mut cfg = Config::default();
        if let Some(s) = v.get("EnforcedStyle") {
            cfg.style = match s.as_str() {
                Some("single_quotes") => EnforcedStyle::SingleQuotes,
                Some("double_quotes") => EnforcedStyle::DoubleQuotes,
                _ => return Err(format!("invalid EnforcedStyle {s}")),
            };
        }
        if let Some(b) = v.get("ConsistentQuotesInMultiline") {
            cfg.consistent_quotes_in_multiline = b
                .as_bool()
                .ok_or("ConsistentQuotesInMultiline must be a boolean")?;
        }
        if let Some(sev) = v.get("Severity") {
            cfg.severity = sev
                .as_str()
                .and_then(Severity::parse)
                .ok_or_else(|| format!("invalid Severity {sev}"))?;
        }
        if let Some(ac) = v.get("AutoCorrect") {
            cfg.autocorrect = match ac {
                serde_json::Value::Bool(b) => *b,
                serde_json::Value::String(s) => s != "disabled",
                _ => return Err(format!("invalid AutoCorrect {ac}")),
            };
        }
        Ok(cfg)
    }
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StringLiterals),
    notes: "0 diffs: spec corpus, src+default repos, both styles x ConsistentQuotesInMultiline, Preview, AutoCorrect: false, \
            CRLF/multibyte/binary/Latin-1 sources; native -a/-A identical (spec corpus, scratch per style, full corpus)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct StringLiterals;

impl super::NativeCop for StringLiterals {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let mut cfg = Config::default();
        match cop_config.get("EnforcedStyle") {
            None => {}
            Some(v) => {
                cfg.style = match v.as_str() {
                    Some("single_quotes") => EnforcedStyle::SingleQuotes,
                    Some("double_quotes") => EnforcedStyle::DoubleQuotes,
                    _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
                }
            }
        }
        // Upstream tests truthiness (`cop_config['ConsistentQuotesInMultiline']`).
        cfg.consistent_quotes_in_multiline = cop_config
            .get("ConsistentQuotesInMultiline")
            .is_some_and(|v| v.truthy());
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let masked = mask_multibyte(file.source);
        check_with(
            masked.as_deref().unwrap_or(&file.source.raw),
            file.nodes(),
            self,
            ValueEncoding::of(file.source),
        )
    }
}

/// Upstream matches its regexps (`double_quotes_required?`, the `\`-newline
/// split, ...) on the source re-encoded to UTF-8, where no byte of a
/// non-ASCII character is ASCII. In Shift_JIS, Windows-31J or EUC-JP a
/// trail byte can be `\`, `{`, `@` or `` ` `` (`"\x83\x5c"` is `"ソ"`), so
/// every byte of a multibyte character becomes 0x80 here and the byte-wise
/// scans see only the ASCII characters upstream sees. Positions are kept.
/// `None` when nothing changes: ASCII-only sources, and sources native code
/// does not transcode (UTF-8 and its variants have no ASCII trail bytes;
/// binary is bytes; for Big5, GBK, eucJP-ms, ... character lengths are not
/// known here, and guessing them could swallow a real `\`).
fn mask_multibyte(source: &crate::source::SourceFile) -> Option<Vec<u8>> {
    let raw = &source.raw;
    if !source.encoding().transcodes() || raw.is_ascii() {
        return None;
    }
    let mut out = raw.clone();
    let mut i = 0;
    while i < raw.len() {
        if raw[i] < 0x80 {
            i += 1;
            continue;
        }
        let end = (i + source.char_len_at(raw, i)).min(raw.len());
        out[i..end].fill(0x80);
        i = end;
    }
    Some(out)
}

/// Runs the cop over one parsed file.
pub fn check(src: &[u8], root: &Node<'_>, cfg: &Config) -> Vec<Offense> {
    check_with(src, &NodeIndex::build(root), cfg, ValueEncoding::Utf8)
}

fn check_with(
    src: &[u8],
    nodes: &NodeIndex<'_>,
    cfg: &Config,
    enc: ValueEncoding<'_>,
) -> Vec<Offense> {
    let mut v = Checker {
        src,
        cfg,
        enc,
        interpolation: 0,
        ignored: 0,
        offenses: vec![],
        seen: HashSet::new(),
    };
    // The nodes we are in that count: `(end of subtree, whether it is an
    // interpolation rather than an ignored node)`.
    let mut open: Vec<(Id, bool)> = vec![];
    for id in nodes.ids_of_any(&[
        Kind::StringNode,
        Kind::InterpolatedStringNode,
        Kind::InterpolatedSymbolNode,
        Kind::InterpolatedRegularExpressionNode,
        Kind::InterpolatedMatchLastLineNode,
        Kind::EmbeddedStatementsNode,
    ]) {
        while let Some(&(end, interp)) = open.last() {
            if id < end {
                break;
            }
            open.pop();
            if interp {
                v.interpolation -= 1;
            } else {
                v.ignored -= 1;
            }
        }
        let node = nodes.node(id);
        let end = nodes.subtree(id).end;
        let ignore = match nodes.kind(id) {
            Kind::StringNode => {
                v.on_string(&node.as_string_node().unwrap());
                false
            }
            Kind::InterpolatedStringNode => {
                v.on_interpolated_string(&node.as_interpolated_string_node().unwrap())
            }
            Kind::InterpolatedRegularExpressionNode | Kind::InterpolatedMatchLastLineNode => true,
            Kind::EmbeddedStatementsNode => {
                // `#{}` parts of these nodes are interpolations for
                // `inside_interpolation?`.
                if nodes.parent(id).is_some_and(|p| {
                    matches!(
                        nodes.kind(p),
                        Kind::InterpolatedStringNode
                            | Kind::InterpolatedSymbolNode
                            | Kind::InterpolatedRegularExpressionNode
                            | Kind::InterpolatedMatchLastLineNode
                    )
                }) {
                    v.interpolation += 1;
                    open.push((end, true));
                }
                false
            }
            _ => false,
        };
        if ignore {
            v.ignored += 1;
            open.push((end, false));
        }
    }
    v.offenses
}

/// What a Prism node is as a child of a Parser `dstr`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ChildKind {
    Str,
    Dstr,
    /// A heredoc: `loc.begin` raises in upstream, aborting `on_dstr`.
    Heredoc,
    /// Anything else (`begin`, `ivar`, ...).
    Other,
}

struct Child<'s> {
    kind: ChildKind,
    /// `loc.begin.source`, if the child has a `begin`.
    begin: Option<&'s [u8]>,
    source: &'s [u8],
}

struct Checker<'a> {
    src: &'a [u8],
    cfg: &'a Config,
    enc: ValueEncoding<'a>,
    /// Depth of interpolations of `dstr`/`dsym`/`regexp` nodes we are in.
    interpolation: u32,
    /// Depth of ignored nodes (regexps, inspected multiline `dstr`s).
    ignored: u32,
    offenses: Vec<Offense>,
    /// RuboCop drops a second offense at an already reported range.
    seen: HashSet<(usize, usize)>,
}

impl<'a> Checker<'a> {
    fn add(
        &mut self,
        begin: usize,
        end: usize,
        message: &str,
        correctable: bool,
        edits: Vec<Edit>,
    ) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: self.cfg.severity,
            message: message.to_string(),
            begin,
            end,
            correctable: correctable && self.cfg.autocorrect,
            edits: if self.cfg.autocorrect { edits } else { vec![] },
            ..Default::default()
        });
    }

    fn message(&self) -> &'static str {
        match self.cfg.style {
            EnforcedStyle::SingleQuotes => MSG_SINGLE,
            EnforcedStyle::DoubleQuotes => MSG_DOUBLE,
        }
    }

    /// A delimited `StringNode`: Parser `str` (`on_str`), or a multi-line `dstr`.
    fn on_string(&mut self, node: &StringNode<'_>) {
        let Some(opening) = node.opening_loc() else {
            return;
        };
        let opening = opening.as_slice();
        // Heredocs have no `loc.begin`; `?a` and `%q()` never have wrong quotes.
        if opening != b"'" && opening != b"\"" {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let content = node.content_loc();
        let chunks = line_chunks(
            self.src,
            content.start() as usize,
            content.end() as usize,
            opening == b"\"",
        );
        if chunks.len() > 1 {
            // Parser: (dstr (str ...) (str ...)) with the quotes on the dstr.
            if self.cfg.consistent_quotes_in_multiline {
                let children: Vec<Child> = chunks
                    .iter()
                    .map(|&(s, e)| Child {
                        kind: ChildKind::Str,
                        begin: None,
                        source: &self.src[s..e],
                    })
                    .collect();
                self.check_multiline_quote_style(begin, end, opening, &children);
            }
            return;
        }
        if self.ignored > 0 {
            return;
        }
        let source = &self.src[begin..end];
        if wrong_quotes(source, self.cfg.style) && self.interpolation == 0 {
            let edits = node_correction(node, self.enc, self.cfg.style)
                .map(|replacement| {
                    vec![Edit {
                        begin,
                        end,
                        replacement,
                        replacement_json: None,
                    }]
                })
                .unwrap_or_default();
            self.add(begin, end, self.message(), true, edits);
        }
    }

    /// The Parser view of an `InterpolatedStringNode`'s part.
    fn child(&self, part: &Node<'_>) -> Child<'a> {
        let loc = part.location();
        let source = &self.src[loc.start() as usize..loc.end() as usize];
        if let Some(s) = part.as_string_node() {
            let Some(open) = s.opening_loc() else {
                return Child {
                    kind: ChildKind::Str,
                    begin: None,
                    source,
                };
            };
            let open = &self.src[open.start() as usize..open.end() as usize];
            if open.starts_with(b"<<") {
                return Child {
                    kind: ChildKind::Heredoc,
                    begin: None,
                    source,
                };
            }
            let multi = (open == b"'" || open == b"\"" || open.starts_with(b"%")) && {
                let c = s.content_loc();
                let interpolating = !(open == b"'" || open.starts_with(b"%q"));
                line_chunks(
                    self.src,
                    c.start() as usize,
                    c.end() as usize,
                    interpolating,
                )
                .len()
                    > 1
            };
            // Empty `%q()` is a childless dstr in Parser.
            let empty_percent = open.starts_with(b"%") && s.unescaped().is_empty();
            let kind = if multi || empty_percent {
                ChildKind::Dstr
            } else {
                ChildKind::Str
            };
            return Child {
                kind,
                begin: Some(open),
                source,
            };
        }
        if let Some(i) = part.as_interpolated_string_node() {
            return match i.opening_loc() {
                Some(open) => {
                    let open = &self.src[open.start() as usize..open.end() as usize];
                    let kind = if open.starts_with(b"<<") {
                        ChildKind::Heredoc
                    } else {
                        ChildKind::Dstr
                    };
                    Child {
                        kind,
                        begin: Some(open),
                        source,
                    }
                }
                None => Child {
                    kind: ChildKind::Dstr,
                    begin: None,
                    source,
                },
            };
        }
        Child {
            kind: ChildKind::Other,
            begin: None,
            source,
        }
    }

    /// Upstream `on_dstr` for a non-heredoc `InterpolatedStringNode`.
    /// Returns whether the node is now ignored.
    fn on_dstr(&mut self, node: &InterpolatedStringNode<'_>) -> bool {
        let children: Vec<Child> = node.parts().iter().map(|p| self.child(&p)).collect();
        if children.iter().any(|c| c.kind == ChildKind::Other) {
            return false;
        }
        // detect_quote_styles: `c.loc.begin` raises for a heredoc child, and
        // `nil.source` raises when only some children have a begin.
        if children.iter().any(|c| c.kind == ChildKind::Heredoc) {
            return false;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let quote = if children.iter().all(|c| c.begin.is_none()) {
            match node.opening_loc() {
                Some(o) => &self.src[o.start() as usize..o.end() as usize],
                None => return false,
            }
        } else if children.iter().any(|c| c.begin.is_none()) {
            return false;
        } else {
            let first = children[0].begin.unwrap();
            if children.iter().any(|c| c.begin.unwrap() != first) {
                self.add(begin, end, MSG_INCONSISTENT, false, vec![]);
                return true;
            }
            first
        };
        self.check_multiline_quote_style(begin, end, quote, &children);
        true
    }

    fn check_multiline_quote_style(
        &mut self,
        begin: usize,
        end: usize,
        quote: &[u8],
        children: &[Child],
    ) {
        let offense = match self.cfg.style {
            EnforcedStyle::DoubleQuotes if quote == b"'" => children
                .iter()
                .all(|c| wrong_quotes(c.source, self.cfg.style)),
            EnforcedStyle::SingleQuotes if quote == b"\"" => !children
                .iter()
                .any(|c| c.kind == ChildKind::Dstr || double_quotes_required(c.source)),
            _ => false,
        };
        if offense {
            // StringLiteralCorrector does nothing for a dstr: not correctable.
            self.add(begin, end, self.message(), false, vec![]);
        }
    }
}

impl Checker<'_> {
    /// An `InterpolatedStringNode`; returns whether its subtree is now
    /// ignored.
    fn on_interpolated_string(&mut self, node: &InterpolatedStringNode<'_>) -> bool {
        let heredoc = node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"));
        !heredoc && self.cfg.consistent_quotes_in_multiline && self.on_dstr(node)
    }
}

/// Splits literal content `begin..end` the way Parser splits a non-heredoc
/// literal into `tSTRING_CONTENT` tokens: after every newline, except a
/// newline escaped by an odd number of backslashes in an interpolating
/// literal (a line continuation). Returns byte ranges.
pub(crate) fn line_chunks(
    src: &[u8],
    begin: usize,
    end: usize,
    interpolating: bool,
) -> Vec<(usize, usize)> {
    let mut chunks = vec![];
    let mut start = begin;
    for i in begin..end {
        if src[i] != b'\n' {
            continue;
        }
        if interpolating {
            let mut j = i;
            if j > begin && src[j - 1] == b'\r' {
                j -= 1;
            }
            let backslashes = src[begin..j]
                .iter()
                .rev()
                .take_while(|b| **b == b'\\')
                .count();
            if backslashes % 2 == 1 {
                continue;
            }
        }
        chunks.push((start, i + 1));
        start = i + 1;
    }
    if start < end || chunks.is_empty() {
        chunks.push((start, end));
    }
    chunks
}

/// `StringLiteralsHelp#wrong_quotes?` on a node's source.
pub fn wrong_quotes(src: &[u8], style: EnforcedStyle) -> bool {
    if src.starts_with(b"%") || src.starts_with(b"?") {
        return false;
    }
    match style {
        EnforcedStyle::SingleQuotes => !double_quotes_required(src),
        // !/" | \\[^'\\] | \#[@{$]/x
        EnforcedStyle::DoubleQuotes => !src.iter().enumerate().any(|(i, &b)| {
            let next = src.get(i + 1).copied();
            b == b'"'
                || (b == b'\\' && next.is_some_and(|n| n != b'\'' && n != b'\\'))
                || (b == b'#' && matches!(next, Some(b'@' | b'{' | b'$')))
        }),
    }
}

/// `Util#double_quotes_required?`: `/'|(?<! \\) \\{2}* \\ (?![\\"])/x`, i.e.
/// a `'`, or a maximal run of an odd number of backslashes not followed by `"`.
pub fn double_quotes_required(s: &[u8]) -> bool {
    let mut i = 0;
    while i < s.len() {
        match s[i] {
            b'\'' => return true,
            b'\\' => {
                let run = s[i..].iter().take_while(|b| **b == b'\\').count();
                i += run;
                if run % 2 == 1 && s.get(i) != Some(&b'"') {
                    return true;
                }
            }
            _ => i += 1,
        }
    }
    false
}

/// Whether Ruby's `Encoding.default_external` (the locale's charmap) is
/// UTF-8; otherwise it is US-ASCII. Upstream's corrections depend on it:
/// `String#inspect` escapes every non-ASCII character when its result
/// encoding is not UTF-8, and `Util#compatible_external_encoding_for?`.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// The replacement `StringLiteralCorrector` makes for a UTF-8 `str` with
/// value `value`, or `None` for invalid UTF-8.
fn correction(value: &[u8], style: EnforcedStyle) -> Option<String> {
    let value = std::str::from_utf8(value).ok()?;
    let utf8 = utf8_external();
    let inspected = inspect(value, utf8);
    Some(match style {
        EnforcedStyle::DoubleQuotes => inspected,
        EnforcedStyle::SingleQuotes => {
            // Util#to_string_literal: `needs_escaping? && compatible_external_encoding_for?`.
            let escaped = replace_escaped_quote(&inspected[1..inspected.len() - 1]);
            if double_quotes_required(escaped.as_bytes()) && (utf8 || value.is_ascii()) {
                inspected
            } else {
                format!("'{}'", replace_escaped_quote(&value.replace('\\', "\\\\")))
            }
        }
    })
}

/// What upstream's Ruby string for a `str` value is, given the source's
/// encoding. RuboCop re-encodes a source to UTF-8 before parsing, except a
/// binary (ASCII-8BIT) one, whose strings keep their bytes.
#[derive(Clone, Copy)]
pub(crate) enum ValueEncoding<'a> {
    Utf8,
    Binary,
    /// Another encoding: values are this source's text, decoded.
    Transcoded(&'a crate::source::SourceFile),
}

impl<'a> ValueEncoding<'a> {
    pub(crate) fn of(source: &'a crate::source::SourceFile) -> ValueEncoding<'a> {
        let enc = source.encoding();
        if enc.is_binary() {
            ValueEncoding::Binary
        } else if enc.name == "UTF-8" {
            ValueEncoding::Utf8
        } else {
            ValueEncoding::Transcoded(source)
        }
    }
}

/// The replacement `StringLiteralCorrector` makes for an offending `'`/`"`
/// `StringNode`, as the bytes upstream's corrector holds (UTF-8, or the
/// value's own bytes in a binary source).
pub(crate) fn node_correction(
    node: &StringNode<'_>,
    enc: ValueEncoding<'_>,
    style: EnforcedStyle,
) -> Option<Vec<u8>> {
    let value = node.unescaped();
    if value.is_ascii() {
        return correction(value, style).map(String::into_bytes);
    }
    match enc {
        ValueEncoding::Utf8 => correction(value, style).map(String::into_bytes),
        ValueEncoding::Binary => Some(binary_correction(value, style)),
        ValueEncoding::Transcoded(source) => {
            // An offending literal's only escapes are `\\` and an escaped
            // quote (anything else needs, or keeps, its quotes), so its
            // value is its decoded content with those two undone.
            let content = node.content_loc();
            let text = source.text(content.start() as usize, content.end() as usize);
            let quote = node.opening_loc()?.as_slice().first().copied()? as char;
            let mut value = String::with_capacity(text.len());
            let mut chars = text.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some(n) if n == '\\' || n == quote => value.push(n),
                        Some(n) => {
                            value.push(c);
                            value.push(n);
                        }
                        None => value.push(c),
                    }
                } else {
                    value.push(c);
                }
            }
            correction(value.as_bytes(), style).map(String::into_bytes)
        }
    }
}

/// `StringLiteralCorrector` on an ASCII-8BIT string: `String#inspect`
/// escapes every non-ASCII byte, and `Util#to_string_literal` single-quotes
/// the raw bytes unless the inspected form needs escaping and the bytes are
/// valid UTF-8 (`compatible_external_encoding_for?`).
fn binary_correction(value: &[u8], style: EnforcedStyle) -> Vec<u8> {
    let inspected = binary_inspect(value);
    match style {
        EnforcedStyle::DoubleQuotes => inspected.into_bytes(),
        EnforcedStyle::SingleQuotes => {
            let escaped = replace_escaped_quote(&inspected[1..inspected.len() - 1]);
            let compatible = if utf8_external() {
                std::str::from_utf8(value).is_ok()
            } else {
                value.is_ascii()
            };
            if double_quotes_required(escaped.as_bytes()) && compatible {
                return inspected.into_bytes();
            }
            let mut out = vec![b'\''];
            let mut i = 0;
            while i < value.len() {
                match value[i] {
                    b'\\' if value.get(i + 1) == Some(&b'"') => {
                        // gsub('\\') doubles it, then gsub('\\"', '"') undoes
                        // the second backslash: `\\"` becomes `\\"`.
                        out.extend_from_slice(b"\\\"");
                        i += 2;
                        continue;
                    }
                    b'\\' => out.extend_from_slice(b"\\\\"),
                    b => out.push(b),
                }
                i += 1;
            }
            out.push(b'\'');
            out
        }
    }
}

/// Ruby's `String#inspect` for an ASCII-8BIT string.
fn binary_inspect(s: &[u8]) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for (i, &b) in s.iter().enumerate() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'#' if matches!(s.get(i + 1), Some(b'{' | b'$' | b'@')) => out.push_str("\\#"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            0x0c => out.push_str("\\f"),
            0x0b => out.push_str("\\v"),
            0x08 => out.push_str("\\b"),
            0x07 => out.push_str("\\a"),
            0x1b => out.push_str("\\e"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push_str(&format!("\\x{b:02X}")),
        }
    }
    out.push('"');
    out
}

/// `gsub('\"', '"')`.
fn replace_escaped_quote(s: &str) -> String {
    s.replace("\\\"", "\"")
}

/// Ruby's `String#inspect` for a UTF-8 string: characters that are not
/// `[[:print:]]` ([`crate::unicode::is_print`]) are escaped as `\uXXXX`
/// (`\u{X}` above U+FFFF). With a non-UTF-8 result encoding
/// (`utf8_external` false) every non-ASCII character is escaped.
fn inspect(s: &str, utf8_external: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            '\x08' => out.push_str("\\b"),
            '\x07' => out.push_str("\\a"),
            '\x1b' => out.push_str("\\e"),
            c if (utf8_external || c.is_ascii()) && crate::unicode::is_print(c) => out.push(c),
            c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
            c => out.push_str(&format!("\\u{:04X}", c as u32)),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::LineIndex;

    #[test]
    fn inspect_by_external_encoding() {
        assert_eq!(
            inspect("\u{e9}\u{1F600}\u{85}a", true),
            "\"\u{e9}\u{1F600}\\u0085a\""
        );
        assert_eq!(
            inspect("\u{e9}\u{1F600}\u{85}a", false),
            "\"\\u00E9\\u{1F600}\\u0085a\""
        );
        // Each checked against Ruby 3.3.6 `String#inspect` (UTF-8 locale):
        // unassigned code points, noncharacters and separators are escaped,
        // format and private-use characters are not.
        assert_eq!(
            inspect(
                "\x7f\u{fffe}\u{378}\u{2028}\u{10ffff}\u{e0001}\u{e000}",
                true
            ),
            "\"\\u007F\\uFFFE\\u0378\\u2028\\u{10FFFF}\u{e0001}\u{e000}\""
        );
        assert_eq!(
            binary_inspect(b"\x01\x7f\xe9a\"\\#{"),
            "\"\\x01\\x7F\\xE9a\\\"\\\\\\#{\""
        );
    }

    #[test]
    fn binary_corrections() {
        let sq = EnforcedStyle::SingleQuotes;
        assert_eq!(binary_correction(b"\xe9t\xe9", sq), b"'\xe9t\xe9'");
        assert_eq!(binary_correction(b"a\\\"\xe9", sq), b"'a\\\"\xe9'");
        assert_eq!(
            binary_correction(b"\xe9", EnforcedStyle::DoubleQuotes),
            b"\"\\xE9\""
        );
    }

    fn cfg(style: EnforcedStyle, cm: bool) -> Config {
        Config {
            style,
            consistent_quotes_in_multiline: cm,
            ..Config::default()
        }
    }

    #[test]
    fn severity_and_autocorrect_overrides() {
        let c =
            Config::from_json(&serde_json::json!({"Severity": "warning", "AutoCorrect": false}))
                .unwrap();
        let src = b"x = \"a\"\n";
        let result = ruby_prism::parse(src);
        let offs = check(src, &result.node(), &c);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].severity, Severity::Warning);
        assert!(!offs[0].correctable);
        assert!(offs[0].edits.is_empty());
    }
    const SQ: EnforcedStyle = EnforcedStyle::SingleQuotes;
    const DQ: EnforcedStyle = EnforcedStyle::DoubleQuotes;

    fn run(src: &str, cfg: &Config) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(src.as_bytes(), &result.node(), cfg);
        crate::offense::sort(&mut offs);
        offs
    }

    /// (1-based line, 0-based column, source, message) of each offense.
    fn offenses(src: &str, cfg: &Config) -> Vec<(usize, usize, String, String)> {
        let idx = LineIndex::new(src.as_bytes());
        run(src, cfg)
            .into_iter()
            .map(|o| {
                let (l, c) = idx.line_col(o.begin);
                (l, c, src[o.begin..o.end].to_string(), o.message)
            })
            .collect()
    }

    fn corrected(src: &str, cfg: &Config) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src, cfg).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    fn no_offenses(src: &str, cfg: &Config) {
        assert_eq!(offenses(src, cfg), vec![], "{src}");
    }

    fn sources(src: &str, cfg: &Config) -> Vec<String> {
        offenses(src, cfg).into_iter().map(|o| o.2).collect()
    }

    /// Offense sources for a file in a magic-comment encoding, scanned as
    /// `investigate` does.
    fn encoded_offenses(raw: &[u8], cfg: &Config) -> Vec<Vec<u8>> {
        let source = crate::source::SourceFile::from_bytes("t.rb".into(), raw.to_vec());
        let result = ruby_prism::parse(raw);
        let masked = mask_multibyte(&source);
        let src = masked.as_deref().unwrap_or(raw);
        check_with(
            src,
            &NodeIndex::build(&result.node()),
            cfg,
            ValueEncoding::of(&source),
        )
        .into_iter()
        .map(|o| raw[o.begin..o.end].to_vec())
        .collect()
    }

    #[test]
    fn multibyte_trail_bytes_are_not_ascii() {
        // "ソソ", "ソa", "ソ\t" and 'ソa' in Shift_JIS: each ソ ends in 0x5c.
        let raw = b"# encoding: Shift_JIS\na = \"\x83\x5c\x83\x5c\"\nb = \"\x83\x5ca\"\nc = \"\x83\x5c\\t\"\nd = '\x83\x5ca'\n";
        assert_eq!(
            encoded_offenses(raw, &cfg(SQ, false)),
            vec![b"\"\x83\x5c\x83\x5c\"".to_vec(), b"\"\x83\x5ca\"".to_vec()]
        );
        assert_eq!(
            encoded_offenses(raw, &cfg(DQ, false)),
            vec![b"'\x83\x5ca'".to_vec()]
        );
        // Not a line continuation: two Parser `str`s, so no `on_str`.
        let raw = b"# encoding: Shift_JIS\na = \"\x83\x5c\nb\"\n";
        assert_eq!(
            encoded_offenses(raw, &cfg(SQ, false)),
            Vec::<Vec<u8>>::new()
        );
        assert_eq!(encoded_offenses(raw, &cfg(SQ, true)).len(), 1);
    }

    // configured with single quotes preferred

    #[test]
    fn sq_double_quotes_when_single_suffice() {
        let c = cfg(SQ, false);
        let src = "s = \"abc\"\nx = \"a\\\\b\"\ny =\"\\\\b\"\nz = \"a\\\\\"\nt = \"{\\\"[\\\\\\\"*\\\\\\\"]\\\"\"\n";
        let offs = offenses(src, &c);
        assert_eq!(
            offs.iter().map(|o| (o.0, o.1)).collect::<Vec<_>>(),
            vec![(1, 4), (2, 4), (3, 3), (4, 4), (5, 4)]
        );
        assert!(offs.iter().all(|o| o.3 == MSG_SINGLE));
        assert_eq!(
            corrected(src, &c),
            "s = 'abc'\nx = 'a\\\\b'\ny ='\\\\b'\nz = 'a\\\\'\nt = '{\"[\\\"*\\\"]\"'\n"
        );
    }

    #[test]
    fn sq_correct_plus_opposite() {
        let c = cfg(SQ, false);
        assert_eq!(sources("s = \"abc\"\nx = 'abc'\n", &c), vec!["\"abc\""]);
        assert_eq!(
            corrected("s = \"abc\"\nx = 'abc'\n", &c),
            "s = 'abc'\nx = 'abc'\n"
        );
    }

    #[test]
    fn sq_accepts() {
        let c = cfg(SQ, false);
        for src in [
            "a = 'x'",
            "\"hello#{hash['there']}\"",
            "a = %q(x) + %Q[x]",
            "a = %(x)",
            "execute <<-SQL\n  SELECT name from users\nSQL\n",
            "\"\\n\"",
            "\"#{encode_severity}:#{sprintf('%3d', line_number)}: #{m}\"\n",
            "\"\\'\"",
            "\"#@test\"",
            "\"#$test\"",
            "\"#@@test\"",
            "\"\\e\"",
            "\"Espa\\u00f1a\"",
            "s = /\"((?:[^\\\\\"]|\\\\.)*)\"/",
            "g = \"\\xf9\"\ncopyright = \"\\u00A9\"\n",
            "%w(\")",
            "\"foo \\\\\\n bar\"",
            "\"#{\"A\"}\"",
            "if __FILE__ == $PROGRAM_NAME\nend\n",
            "a = ?/",
            "\"España\\n\"",
        ] {
            no_offenses(src, &c);
        }
    }

    #[test]
    fn sq_concatenated() {
        let c = cfg(SQ, false);
        let src = "\"#{x}\" \\\n\"y\"\n";
        assert_eq!(
            offenses(src, &c),
            vec![(2, 0, "\"y\"".into(), MSG_SINGLE.into())]
        );
        assert_eq!(corrected(src, &c), "\"#{x}\" \\\n'y'\n");
    }

    #[test]
    fn sq_escaped_quote_and_backslash() {
        let c = cfg(SQ, false);
        assert_eq!(sources("\"\\\"\"", &c), vec!["\"\\\"\""]);
        assert_eq!(corrected("\"\\\"\"\n", &c), "'\"'\n");
        assert_eq!(sources("\"\\\\\"", &c), vec!["\"\\\\\""]);
        assert_eq!(corrected("\"\\\\\"\n", &c), "'\\\\'\n");
    }

    #[test]
    fn sq_non_ascii() {
        let c = cfg(SQ, false);
        assert_eq!(sources("\"España\"\n", &c), vec!["\"España\""]);
        assert_eq!(corrected("\"España\"\n", &c), "'España'\n");
        // Columns are characters, not bytes.
        assert_eq!(offenses("x = ['é', \"a\"]\n", &c)[0].1, 10);
    }

    // configured with double quotes preferred

    #[test]
    fn dq_single_quotes() {
        let c = cfg(DQ, false);
        assert_eq!(
            offenses("s = 'abc'\n", &c),
            vec![(1, 4, "'abc'".into(), MSG_DOUBLE.into())]
        );
        assert_eq!(corrected("s = 'abc'\n", &c), "s = \"abc\"\n");
        assert_eq!(sources("s = \"abc\"\nx = 'abc'\n", &c), vec!["'abc'"]);
    }

    #[test]
    fn dq_escaped_single_quotes() {
        let c = cfg(DQ, false);
        assert_eq!(sources("'\\''\n'\\\\'\n", &c), vec!["'\\''", "'\\\\'"]);
        assert_eq!(corrected("'\\''\n'\\\\'\n", &c), "\"'\"\n\"\\\\\"\n");
        let src = "'This \\'string\\' has \\'multiple\\' escaped quotes'\n";
        assert_eq!(sources(src, &c).len(), 1);
        assert_eq!(
            corrected(src, &c),
            "\"This 'string' has 'multiple' escaped quotes\"\n"
        );
    }

    #[test]
    fn dq_accepts() {
        let c = cfg(DQ, false);
        for src in [
            "a = \"x\"",
            "\"hello#{hash['there']}\"",
            "a = %q(x) + %Q[x]",
            "a = %(x)",
            "'\\,'\n'100\\%'\n'(\\)'\n",
            "execute <<-SQL\n  SELECT name from users\nSQL\n",
            "'\\n'",
            "'\\'\\n'",
            "a = '\\n'\nb = '\"'\nc = '#{x}'\nd = '#@x'\ne = '#$x'\nf = '\\s'\ng = '\\z'\n",
            "s = /'((?:[^\\\\']|\\\\.)*)'/",
            "%w(')",
            "if __FILE__ == $PROGRAM_NAME\nend\n",
        ] {
            no_offenses(src, &c);
        }
    }

    #[test]
    fn dq_plain_hash() {
        let c = cfg(DQ, false);
        assert_eq!(sources("a = 'blah #'\n", &c), vec!["'blah #'"]);
        assert_eq!(corrected("a = 'blah #'\n", &c), "a = \"blah #\"\n");
    }

    // ConsistentQuotesInMultiline, single quotes

    #[test]
    fn cm_sq() {
        let c = cfg(SQ, true);
        let src = "\"--\nSELECT *\n  LEFT JOIN X on Y\n  FROM Models\"\n";
        let offs = run(src, &c);
        assert_eq!(offs.len(), 1);
        assert_eq!(
            (offs[0].begin, offs[0].end, offs[0].correctable),
            (0, src.len() - 1, false)
        );
        no_offenses("'abc' \\\n'def'\n", &c);
        assert_eq!(
            offenses("'abc' \\\n\"def\"\n", &c),
            vec![(1, 0, "'abc' \\\n\"def\"".into(), MSG_INCONSISTENT.into())]
        );
        assert_eq!(
            offenses("\"abc\" \\\n\"def\"\n", &c),
            vec![(1, 0, "\"abc\" \\\n\"def\"".into(), MSG_SINGLE.into())]
        );
        assert_eq!(
            corrected("\"abc\" \\\n\"def\"\n", &c),
            "\"abc\" \\\n\"def\"\n"
        );
        no_offenses("\"abc\" \\\n\"def#{1}\"\n", &c);
        no_offenses("\"abc'\" \\\n\"def\"\n", &c);
        no_offenses("\"abc\\t\" \\\n\"def\"\n", &c);
        no_offenses("\"abc\\!\" \\\n\"def\"\n", &c);
        no_offenses("<<-QUERY_STRING\n  DEFINE\n    BLAH\nQUERY_STRING\n", &c);
    }

    // ConsistentQuotesInMultiline, double quotes

    #[test]
    fn cm_dq() {
        let c = cfg(DQ, true);
        no_offenses("\"abc\" \\\n\"def\"\n", &c);
        assert_eq!(
            sources("'abc' \\\n\"def\"\n", &c),
            vec!["'abc' \\\n\"def\""]
        );
        assert_eq!(
            offenses("'abs' \\\n'def'\n", &c),
            vec![(1, 0, "'abs' \\\n'def'".into(), MSG_DOUBLE.into())]
        );
        no_offenses("'abc\"' \\\n'def'\n", &c);
    }

    // Parser-AST corner cases, checked against rubocop 1.92.3.

    #[test]
    fn multiline_literals_are_dstr() {
        let src = "a = \"foo\nbar\"\nb = 'foo\nbar'\nc = \"foo\\\nbar\"\nd = 'foo\\\nbar'\ne = \"abc\n\"\nh = \"x\" \"y\nz\"\ni = 'x' \"y\nz\"\nk = \"a\\\\\nb\"\n";
        assert_eq!(sources(src, &cfg(SQ, false)), vec!["\"abc\n\"", "\"x\""]);
        assert_eq!(
            sources(src, &cfg(SQ, true)),
            vec![
                "\"foo\nbar\"",
                "\"abc\n\"",
                "\"y\nz\"",
                "'x' \"y\nz\"",
                "\"y\nz\"",
                "\"a\\\\\nb\""
            ]
        );
        assert_eq!(sources(src, &cfg(DQ, false)), vec!["'x'"]);
        assert_eq!(
            sources(src, &cfg(DQ, true)),
            vec!["'foo\nbar'", "'x' \"y\nz\""]
        );
    }

    #[test]
    fn interpolation_contexts() {
        let src = "a = \"a\" \"b\" \"c\"\nb = \"a\" \"b#{x}\" 'c'\nd = %W[#{\"q\"} a#{\"r\"}]\ne = `ls #{\"z\"}`\nf = :\"s#{\"t\"}\"\ng = /re#{\"u\"}/\nh = ?a\ni = \"#{\"v\" \"w\"}\"\n";
        assert_eq!(
            sources(src, &cfg(SQ, false)),
            vec!["\"a\"", "\"b\"", "\"c\"", "\"a\"", "\"z\""]
        );
        // In-interpolation dstr checked by on_dstr: upstream reports it.
        assert_eq!(
            sources(src, &cfg(SQ, true)),
            vec![
                "\"a\" \"b\" \"c\"",
                "\"a\" \"b#{x}\" 'c'",
                "\"z\"",
                "\"v\" \"w\""
            ]
        );
    }

    #[test]
    fn on_dstr_ignores_regexp_and_interpolation() {
        // Upstream on_dstr checks neither part_of_ignored_node? nor inside_interpolation?.
        let src = "x = /#{\"a\" \"b\"}/\ny = /#{\"c\"}/\n";
        assert_eq!(sources(src, &cfg(SQ, true)), vec!["\"a\" \"b\""]);
        no_offenses(src, &cfg(SQ, false));
    }

    #[test]
    fn heredoc_concatenation_aborts_on_dstr() {
        let src = "c = <<~A \"b\"\n  foo\nA\n";
        assert_eq!(sources(src, &cfg(SQ, true)), vec!["\"b\""]);
    }

    #[test]
    fn multiline_children_checked_per_line() {
        // wrong_quotes? is false for a line chunk starting with `%`.
        no_offenses("x = 'foo\n%bar'\n", &cfg(DQ, true));
        assert_eq!(sources("x = 'foo\nbar'\n", &cfg(DQ, true)).len(), 1);
    }

    #[test]
    fn chunks() {
        let s = b"a\nb\\\nc\n";
        assert_eq!(line_chunks(s, 0, s.len(), true), vec![(0, 2), (2, 7)]);
        assert_eq!(
            line_chunks(s, 0, s.len(), false),
            vec![(0, 2), (2, 5), (5, 7)]
        );
        assert_eq!(line_chunks(b"", 0, 0, true), vec![(0, 0)]);
    }
}
