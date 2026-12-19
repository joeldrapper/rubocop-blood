//! `Lint/PercentStringArray`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `array` whose `loc.begin` is
//! `%w`/`%W` plus a delimiter (`PercentLiteral#process`). It flags the whole
//! array with `MSG_SPLIT_STRING` when some value's source (minus one
//! trailing `,`) opens a quote it does not close and a later value closes
//! it; the correction replaces the array with `[<content>]` when that
//! re-parses (`parse`) as an array of quoted strings with no comments.
//! Otherwise it flags the array with `MSG` when some value's
//! `children.first.to_s.scrub` has an alphanumeric character and matches
//! `/,$/`, `/^'.*'$/` or `/^".*"$/`; the correction, for every value,
//! removes as many trailing characters as `/['"]?,?$/` matched and one
//! leading character when `/^['"]/` matches its source.
//!
//! Parser shapes over Prism:
//!
//! * `array` with a `%w`/`%W` `loc.begin` = an `ArrayNode` whose
//!   `opening_loc`, minus its delimiter, is `%w`/`%W`; its values are the
//!   elements: `str` = `StringNode`, `dstr` (interpolation) =
//!   `InterpolatedStringNode`.
//! * `children.first` of a `str` is its value = Prism's `unescaped` (scrubbed
//!   as UTF-8; ASCII-only `[[:alnum:]]` in a binary file; the decoded source
//!   for a non-UTF-8 file whose value has no escapes). For a `dstr` it is a
//!   child node, whose `to_s` is an S-expression: every line starts with
//!   indentation and `(` and none ends with `,`, so a `dstr` never matches.
//! * Ruby's `^`/`$` are line anchors and `.` excludes `\n`: the patterns
//!   are checked on each `\n`-separated segment, and `/['"]?,?$/` matches at
//!   the first line end (upstream removes that many characters from the end
//!   of the value anyway).
//! * The re-parse: Prism for the target Ruby version (3.3 below 3.3); valid
//!   means no errors. The root is an `array` when the program is a single
//!   `ArrayNode`; a quoted string (`str`/`dstr` with `loc.begin`) is a
//!   `StringNode` / `InterpolatedStringNode` with an `opening_loc` that is
//!   not a heredoc's `<<` (Parser's heredoc map has no `begin`).

use super::util::{byte_at_char, offense};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArrayNode, Node, Version};

pub const COP_NAME: &str = "Lint/PercentStringArray";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PercentStringArray),
    notes: "0 diffs: spec corpus, corpus (own/default config), edge cases \
            (multi-byte, CRLF, escaped newlines, interpolation); autocorrect \
            -a/-A on rails/mastodon/discourse and -A on the spec corpus; no \
            options. The array-literal re-parse uses Prism for every engine",
};

const MSG: &str = "Within `%w`/`%W`, quotes and ',' are unnecessary and may be \
                   unwanted in the resulting strings.";
const MSG_SPLIT_STRING: &str = "Within `%w`/`%W`, quoted strings are split at whitespace; \
                                use an array literal instead.";

pub struct PercentStringArray;

pub struct Cfg {
    version: Version,
}

impl super::NativeCop for PercentStringArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let t = (config.target_ruby_version() * 10.0).round() as i64;
        let version = match t {
            ..=33 => Version::CRuby3_3,
            34 => Version::CRuby3_4,
            35 | 40 => Version::CRuby4_0,
            41 => Version::CRuby4_1,
            _ => Version::Latest,
        };
        Ok(Box::new(Cfg { version }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        if !raw.windows(2).any(|w| w == b"%w" || w == b"%W") {
            return vec![];
        }
        let mut w = Walker {
            cfg: self,
            file,
            offenses: vec![],
        };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_quote(b: u8) -> bool {
    b == b'\'' || b == b'"'
}

/// `unclosed_quote`: the quote `source` opens and does not close.
fn unclosed_quote(source: &[u8]) -> Option<u8> {
    let &quote = source.first()?;
    (is_quote(quote) && source.len() > 1 && !source.ends_with(&[quote])).then_some(quote)
}

/// `closing_quote?`.
fn closing_quote(source: &[u8], quote: u8) -> bool {
    source.ends_with(&[quote]) && (source.len() == 1 || !source.starts_with(&[quote]))
}

/// `QUOTES_AND_COMMAS.any? { |pat| literal.match?(pat) }` on a value's
/// bytes, line by line.
fn quotes_or_commas(literal: &[u8]) -> bool {
    literal.split(|&b| b == b'\n').any(|line| {
        line.ends_with(b",")
            || (line.len() >= 2 && is_quote(line[0]) && line[line.len() - 1] == line[0])
    })
}

/// The byte where the character at offset `chars` starts. (`byte_at_char`
/// gives the smallest byte with that offset, which is a continuation byte of
/// the character before when that one is multi-byte.)
fn char_start(source: &crate::source::SourceFile, chars: usize) -> usize {
    byte_at_char(source, chars + 1).saturating_sub(1)
}

/// The length of `/['"]?,?$/`'s (leftmost) match in `text`.
fn trailing_quote_len(text: &[u8]) -> usize {
    let n = text.iter().position(|&b| b == b'\n').unwrap_or(text.len());
    if n >= 2 && is_quote(text[n - 2]) && text[n - 1] == b',' {
        2
    } else if n >= 1 && (is_quote(text[n - 1]) || text[n - 1] == b',') {
        1
    } else {
        0
    }
}

impl Walker<'_, '_> {
    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let Some(open) = node.opening_loc() else {
            return;
        };
        let open = open.as_slice();
        if !open.starts_with(b"%") || open.len() < 3 {
            return;
        }
        let kind = &open[..open.len() - 1];
        if kind != b"%w" && kind != b"%W" {
            return;
        }
        let values: Vec<Node<'_>> = node.elements().iter().collect();
        let (begin, end) = range(&node.as_node());
        if self.split_quoted_string(&values) {
            let edits = self.array_literal_source(node).map(|text| {
                vec![Edit {
                    begin,
                    end,
                    replacement: text,
                    replacement_json: None,
                }]
            });
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG_SPLIT_STRING.to_string(),
                begin,
                end,
                edits,
            ));
        } else if values.iter().any(|v| self.value_offends(node, v)) {
            let corrector = self.quotes_or_commas_corrector(&values);
            let mut o = offense(
                COP_NAME,
                Severity::Warning,
                MSG.to_string(),
                begin,
                end,
                None,
            );
            // An empty corrector is no correction (`Base#correct`).
            if !corrector.is_empty() {
                o.correctable = true;
                o.corrector = Some(corrector);
            }
            self.offenses.push(o);
        }
    }

    /// `split_quoted_string?`.
    fn split_quoted_string(&self, values: &[Node<'_>]) -> bool {
        let raw = &self.file.source.raw;
        let sources: Vec<&[u8]> = values
            .iter()
            .map(|v| {
                let (b, e) = range(v);
                let s = &raw[b..e];
                s.strip_suffix(b",").unwrap_or(s)
            })
            .collect();
        sources.iter().enumerate().any(|(i, s)| {
            unclosed_quote(s).is_some_and(|q| sources[i + 1..].iter().any(|r| closing_quote(r, q)))
        })
    }

    /// `array_literal_source`: `[<content>]` when it reads as an array of
    /// quoted strings.
    fn array_literal_source(&self, node: &ArrayNode<'_>) -> Option<Vec<u8>> {
        let open = node.opening_loc()?;
        let close = node.closing_loc()?;
        let mut text = vec![b'['];
        self.file
            .source
            .buffer_bytes(open.end() as usize, close.start() as usize, &mut text);
        text.push(b']');
        self.string_array(&text).then_some(text)
    }

    /// `string_array?(parse(array_literal))`.
    fn string_array(&self, text: &[u8]) -> bool {
        let options = ruby_prism::Options::default()
            .version(self.cfg.version)
            .partial_script(true)
            .build();
        let result = ruby_prism::parse_with_options(text, &options);
        if result.errors().next().is_some() || result.comments().next().is_some() {
            return false;
        }
        let root = result.node();
        let Some(program) = root.as_program_node() else {
            return false;
        };
        let body: Vec<Node<'_>> = program.statements().body().iter().collect();
        let [only] = body.as_slice() else {
            return false;
        };
        let Some(array) = only.as_array_node() else {
            return false;
        };
        array.elements().iter().all(|child| {
            let opening = if let Some(s) = child.as_string_node() {
                s.opening_loc()
            } else if let Some(s) = child.as_interpolated_string_node() {
                s.opening_loc()
            } else {
                return false;
            };
            opening.is_some_and(|o| !o.as_slice().starts_with(b"<<"))
        })
    }

    /// Whether the value's `children.first.to_s.scrub` has an alphanumeric
    /// character and matches one of `QUOTES_AND_COMMAS`.
    fn value_offends(&self, array: &ArrayNode<'_>, value: &Node<'_>) -> bool {
        let Some(s) = value.as_string_node() else {
            return false;
        };
        let source = self.file.source;
        let (b, e) = range(value);
        let raw_src = &source.raw[b..e];
        let mut literal: Vec<u8> = s.unescaped().to_vec();
        if raw_src.windows(2).any(|w| w == b"\r\n") {
            // Parser lexes the buffer, whose line breaks are LF.
            let mut out = Vec::with_capacity(literal.len());
            for (i, &c) in literal.iter().enumerate() {
                if !(c == b'\r' && literal.get(i + 1) == Some(&b'\n')) {
                    out.push(c);
                }
            }
            literal = out;
        }
        let encoding = source.encoding();
        if encoding.is_binary() {
            if !literal.iter().any(|c| c.is_ascii_alphanumeric()) {
                return false;
            }
        } else {
            if encoding.name != "UTF-8" && !literal.is_ascii() {
                if !raw_src.contains(&b'\\') {
                    literal = source.text(b, e).into_owned().into_bytes();
                } else if let Some(v) = reparse_value(source, array, b, e) {
                    // Parser unescapes the transcoded (UTF-8) buffer.
                    literal = v;
                }
            }
            let text = String::from_utf8_lossy(&literal);
            if !text.chars().any(crate::unicode::is_alnum) {
                return false;
            }
            literal = text.into_owned().into_bytes();
        }
        quotes_or_commas(&literal)
    }

    /// `register_quotes_or_commas`' corrector block.
    fn quotes_or_commas_corrector(&self, values: &[Node<'_>]) -> Corrector {
        let source = self.file.source;
        let idx = source.line_index();
        let mut corrector = Corrector::new(source.raw.len());
        for v in values {
            let (b, e) = range(v);
            let mut text = Vec::new();
            source.buffer_bytes(b, e, &mut text);
            let n = trailing_quote_len(&text);
            let from = char_start(source, idx.char_offset(e).saturating_sub(n)).clamp(b, e);
            let _ = corrector.remove(from, e);
            let leading = text.first().is_some_and(|&c| is_quote(c))
                || text.windows(2).any(|w| w[0] == b'\n' && is_quote(w[1]));
            if leading {
                let to = char_start(source, idx.char_offset(b) + 1).clamp(b, e);
                let _ = corrector.remove(b, to);
            }
        }
        corrector
    }
}

impl Walker<'_, '_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        for (_, node) in nodes.of(super::nodes::Kind::ArrayNode) {
            self.at_array(&node.as_array_node().unwrap());
        }
    }

    fn at_array(&mut self, node: &ArrayNode<'_>) {
        self.on_array(node);
    }
}

/// The value of the element at `b..e` of `array` as Parser reads it: the
/// element's transcoded source, inside the array's own delimiters, parsed as
/// UTF-8 so escapes apply to the transcoded text.
fn reparse_value(
    source: &crate::source::SourceFile,
    array: &ArrayNode<'_>,
    b: usize,
    e: usize,
) -> Option<Vec<u8>> {
    let open = array.opening_loc()?;
    let close = array.closing_loc()?;
    let mut text = source
        .text(open.start() as usize, open.end() as usize)
        .into_owned();
    text.push_str(&source.text(b, e));
    text.push_str(&source.text(close.start() as usize, close.end() as usize));
    let result = ruby_prism::parse(text.as_bytes());
    if result.errors().next().is_some() {
        return None;
    }
    let program = result.node();
    let stmt = program
        .as_program_node()?
        .statements()
        .body()
        .iter()
        .next()?;
    let elements: Vec<Node<'_>> = stmt.as_array_node()?.elements().iter().collect();
    match elements.as_slice() {
        [only] => Some(only.as_string_node()?.unescaped().to_vec()),
        _ => None,
    }
}
