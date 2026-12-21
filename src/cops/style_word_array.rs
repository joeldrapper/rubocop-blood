//! `Style/WordArray`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `array`: a `[...]` array
//! whose elements are all `str` nodes (`ArraySyntax#bracketed_array_of?`)
//! is reported under `EnforcedStyle: percent` unless it holds a heredoc,
//! a value that is not a word (`complex_content?`: invalid UTF-8, no
//! `WordRegex` match, or a space), or sits in a "matrix of complex content"
//! (a parent array of arrays one of which has complex content); a `%w`/`%W`
//! array is reported under `brackets`, or under either style when a value
//! is invalid UTF-8 or has a space. The `PercentArray` mixin (with the
//! `PercentLiteralCorrector`) is shared with `Style/SymbolArray`:
//! [`crate::cops::style_symbol_array::percent_array`].
//!
//! Parser's node shapes in Prism terms:
//!
//! * A `str` is a `StringNode`: a `%w`/`%W` element (no opening), a `?a`
//!   character literal, or a quoted/`%q`/`%Q`/`%()` literal whose content
//!   does not span several physical lines (a `\`-newline continuation in
//!   an interpolating literal does not split). An empty `''`/`""` is a
//!   `str`, an empty `%()`/`%q()`/`%Q()` a childless `dstr`. A heredoc is a
//!   `str` when its body is one non-empty line. `__FILE__`
//!   (`SourceFileNode`) is a `str` whose value is the file path, so the
//!   correction writes the path (upstream does the same).
//! * An `InterpolatedStringNode` is a `dstr` (`%W(a#{b})`, `'a' 'b'`); its
//!   `EmbeddedVariableNode` parts (`#@a`) are bare `ivar`/`gvar`/`cvar`
//!   children whose source has no `#`, while Prism's element location
//!   already starts at the `#` (upstream's `element_begin` adjustment).
//!   Adjacent `StringNode` parts are one Parser `str`.
//! * A node's Parser `parent` is an `array` for the elements of any
//!   `ArrayNode` (implicit ones too: `x = [a], [b]`) and for the exception
//!   list of a `rescue` (Parser wraps it in an `array`).
//! * `invalid_percent_array_context?` asks for an array whose parent is a
//!   `send` (not `csend`) without `)` that has a literal block, among whose
//!   arguments the array is (`Array#include?`, structural equality): the
//!   array arguments of such a `CallNode`, plus a receiver array Parser-equal
//!   ([`crate::cops::util::ParserEq`]) to one of them.
//! * Parser values are UTF-8 (the buffer is re-encoded) or binary; a value
//!   in another source encoding comes from parsing the array's re-encoded
//!   source again. `complex_content?` forces the value to UTF-8 before
//!   checking it.
//!
//! Both corrections are a single `corrector.replace(node, ...)`, so they
//! are plain edits. `--auto-gen-config` (`array_style_detected`,
//! `no_acceptable_style!`) is not supported by the runner at all.
//!
//! Upstream quirks reproduced on purpose: a `__FILE__` element is
//! corrected to the file's (absolute) path; `WordRegex` is never applied to
//! a `%w` array (only spaces and invalid UTF-8 make it need brackets); a
//! single-line heredoc in a sibling array still counts for the matrix
//! check; `super`/`yield` calls with a block are no ambiguous context (only
//! a `send` is); with `encoding: binary` a `%w` element that is invalid
//! UTF-8 is corrected to a single-quoted literal holding the raw bytes.

use super::nodes::{Kind, NodeIndex};
use crate::config::Value;
use crate::config::value::Regexp;
use crate::cops::style_percent_literal_delimiters::percent_literal::line_chunks;
use crate::cops::style_symbol_array::percent_array::{self, Part, StrEnc, ValueEnc, Word};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, CallNode, Node, NodeList, RescueNode};
use std::collections::HashSet;
use std::sync::Arc;

pub const COP_NAME: &str = "Style/WordArray";

const PERCENT_MSG: &str = "Use `%w` or `%W` for an array of words.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&WordArray),
    notes: "zero diffs: spec corpus, 5 repos src/default, 8 option variants (brackets, MinSize 0/5/10, WordRegex regexp/string/case-insensitive, PreferredDelimiters) on the default repos, -a/-A on rails/mastodon/discourse and the spec corpus, adversarial inputs (CRLF, Latin-1, Shift_JIS, binary, __FILE__, heredocs, matrices, block contexts); unknown styles, non-numeric MinSize, non-compiling WordRegex and bad PreferredDelimiters go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct WordArray;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Percent,
    Brackets,
}

/// The cop with its configuration read.
#[derive(Debug, Clone)]
pub struct Config {
    style: Style,
    /// `MinSize` (an integer or a float; Ruby compares either).
    min_size: f64,
    /// `Regexp.new(cop_config['WordRegex'])`.
    word_regex: Arc<Regexp>,
    /// The `%w` and `%W` delimiters (`PreferredDelimiters#delimiters`),
    /// needed by the `percent` style's correction only.
    delimiters: [Vec<char>; 2],
}

impl super::NativeCop for WordArray {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "percent" => Style::Percent,
            Some(Value::Str(s)) if s == "brackets" => Style::Brackets,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let name = if style == Style::Percent {
            "percent"
        } else {
            "brackets"
        };
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == name)
        {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        let min_size = match cop_config.get("MinSize") {
            Some(Value::Int(i)) => *i as f64,
            Some(Value::Float(f)) => *f,
            other => return Err(format!("unsupported MinSize {other:?}")),
        };
        // `Regexp.new` copies a Regexp (options included) and compiles a
        // String; anything else raises once an array is checked.
        let word_regex = match cop_config.get("WordRegex") {
            Some(Value::Regexp(r)) => Arc::new(Regexp::new(r.source.clone(), r.options)),
            Some(Value::Str(s)) => Arc::new(Regexp::new(s.clone(), 0)),
            other => return Err(format!("unsupported WordRegex {other:?}")),
        };
        if word_regex.compiled().is_none() {
            return Err("WordRegex does not compile".into());
        }
        // The corrector block runs (and raises on a bad configuration) for
        // every offense, corrections or not; brackets style never builds it.
        let delimiters = if style == Style::Percent {
            [
                percent_array::preferred_delimiters(config, "%w")?,
                percent_array::preferred_delimiters(config, "%W")?,
            ]
        } else {
            [vec![], vec![]]
        };
        Ok(Box::new(Config {
            style,
            min_size,
            word_regex,
            delimiters,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.parse, file.nodes(), file.path, self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    parse: &ruby_prism::ParseResult<'_>,
    nodes: &NodeIndex<'_>,
    path: &std::path::Path,
    cfg: &Config,
) -> Vec<Offense> {
    let enc = ValueEnc::of(source);
    let mut v = Checker {
        source,
        cfg,
        enc,
        path: path.to_string_lossy().into_owned().into_bytes(),
        comment_lines: percent_array::comment_lines(parse, source),
        invalid_context: HashSet::new(),
        in_complex_matrix: HashSet::new(),
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::CallNode, Kind::ArrayNode, Kind::RescueNode]) {
        let node = nodes.node(id);
        if let Some(node) = node.as_call_node() {
            v.visit_call_node(&node);
        } else if let Some(node) = node.as_array_node() {
            v.visit_array_node(&node);
        } else if let Some(node) = node.as_rescue_node() {
            v.visit_rescue_node(&node);
        }
    }

    v.offenses
}

/// A Parser `array` element.
#[derive(Debug, Clone)]
struct Elem {
    begin: usize,
    end: usize,
    kind: ElemKind,
    /// A `str` whose value Parser makes UTF-8 (see
    /// [`StrEnc::of_literal`]).
    utf8: bool,
}

#[derive(Debug, Clone)]
enum ElemKind {
    /// A `str` and its value; `heredoc` for `StrNode#heredoc?`.
    Str { value: Vec<u8>, heredoc: bool },
    /// A `dstr` and its children.
    Dstr(Vec<Part>),
    /// Anything else.
    Other,
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    enc: ValueEnc,
    /// The value of `__FILE__`.
    path: Vec<u8>,
    comment_lines: Vec<usize>,
    /// Arrays (by range) in `invalid_percent_array_context?`.
    invalid_context: HashSet<(usize, usize)>,
    /// Arrays (by range) in `within_matrix_of_complex_content?`.
    in_complex_matrix: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// Whether a literal's content `begin..end` is one Parser `str` (not split
/// into lines).
fn one_line(src: &[u8], begin: usize, end: usize, interpolating: bool) -> bool {
    line_chunks(src, begin, end, interpolating).len() == 1
}

/// The Parser element `n` is, with Prism's (source-encoded) values.
fn elem_of(n: &Node<'_>, src: &[u8], path: &[u8]) -> Elem {
    let (begin, end) = range(n);
    let mut utf8 = false;
    let kind = if let Some(s) = n.as_string_node() {
        utf8 = s.is_forced_utf8_encoding();
        let value = s.unescaped().to_vec();
        let content = s.content_loc();
        let (b, e) = (content.start() as usize, content.end() as usize);
        match s.opening_loc().map(|l| l.as_slice()) {
            // A `%w`/`%W` element, or a `?a` character literal.
            None => ElemKind::Str {
                value,
                heredoc: false,
            },
            Some(o) if o.starts_with(b"?") => ElemKind::Str {
                value,
                heredoc: false,
            },
            Some(o) if o.starts_with(b"<<") => {
                let interpolating = !o.contains(&b'\'');
                if b < e && one_line(src, b, e, interpolating) {
                    ElemKind::Str {
                        value,
                        heredoc: true,
                    }
                } else {
                    ElemKind::Dstr(vec![])
                }
            }
            Some(o) => {
                let percent = o.starts_with(b"%");
                let interpolating = !(o.starts_with(b"'") || o.starts_with(b"%q"));
                if (percent && value.is_empty()) || !one_line(src, b, e, interpolating) {
                    // Only the children of `%W` elements are ever read.
                    ElemKind::Dstr(vec![])
                } else {
                    ElemKind::Str {
                        value,
                        heredoc: false,
                    }
                }
            }
        }
    } else if n.as_source_file_node().is_some() {
        ElemKind::Str {
            value: path.to_vec(),
            heredoc: false,
        }
    } else if let Some(d) = n.as_interpolated_string_node() {
        let mut parts: Vec<Part> = vec![];
        for p in d.parts().iter() {
            let (b, e) = range(&p);
            if let Some(s) = p.as_string_node() {
                // Parser has one `str` where Prism may have several.
                let forced = percent_array::forced_utf8(&s);
                if let Some(Part::Str {
                    end, value, utf8, ..
                }) = parts.last_mut()
                    && *end == b
                {
                    *end = e;
                    value.extend_from_slice(s.unescaped());
                    *utf8 |= forced;
                    continue;
                }
                parts.push(Part::Str {
                    begin: b,
                    end: e,
                    value: s.unescaped().to_vec(),
                    utf8: forced,
                });
            } else if p.as_embedded_statements_node().is_some() {
                parts.push(Part::Begin { begin: b, end: e });
            } else if let Some(v) = p.as_embedded_variable_node() {
                let (b, e) = range(&v.variable());
                parts.push(Part::Var { begin: b, end: e });
            } else {
                // A nested string (`'a' "b#{c}"` concatenations): never a
                // `%W` element, whose parts are all that is read.
                parts.clear();
                break;
            }
        }
        ElemKind::Dstr(parts)
    } else {
        ElemKind::Other
    };
    Elem {
        begin,
        end,
        kind,
        utf8,
    }
}

fn elems_of(list: &NodeList<'_>, src: &[u8], path: &[u8]) -> Vec<Elem> {
    list.iter().map(|e| elem_of(&e, src, path)).collect()
}

fn values_ascii(elems: &[Elem]) -> bool {
    elems.iter().all(|e| match &e.kind {
        ElemKind::Str { value, .. } => value.is_ascii(),
        ElemKind::Dstr(parts) => parts.iter().all(|p| match p {
            Part::Str { value, .. } => value.is_ascii(),
            _ => true,
        }),
        ElemKind::Other => true,
    })
}

impl Checker<'_> {
    /// The elements of `list` (spanning `whole`) with Parser's (UTF-8)
    /// values: a source in another encoding has the re-encoded source of
    /// `whole` parsed again.
    fn elems(&self, list: &NodeList<'_>, whole: (usize, usize)) -> Vec<Elem> {
        let src = &self.source.raw;
        let mut elems = elems_of(list, src, &self.path);
        if self.enc != ValueEnc::Transcoded || values_ascii(&elems) {
            return elems;
        }
        let text = percent_array::buffer_bytes(self.source, whole.0, whole.1);
        let result = ruby_prism::parse(&text);
        if result.errors().next().is_some() {
            return elems;
        }
        let Some(array) = result
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next())
            .and_then(|n| n.as_array_node())
        else {
            return elems;
        };
        let reparsed = elems_of(&array.elements(), &text, &self.path);
        if reparsed.len() != elems.len() {
            return elems;
        }
        for (orig, new) in elems.iter_mut().zip(reparsed) {
            match (&mut orig.kind, new.kind) {
                (ElemKind::Str { value, .. }, ElemKind::Str { value: nv, .. }) => *value = nv,
                (ElemKind::Dstr(parts), ElemKind::Dstr(nparts)) if parts.len() == nparts.len() => {
                    for (p, np) in parts.iter_mut().zip(nparts) {
                        if let (Part::Str { value, .. }, Part::Str { value: nv, .. }) = (p, np) {
                            *value = nv;
                        }
                    }
                }
                _ => {}
            }
        }
        elems
    }

    /// `complex_content?(strings, complex_regex:)`; `with_regex` false is
    /// `complex_regex: false`.
    fn complex_content(&self, elems: &[Elem], with_regex: bool) -> bool {
        elems.iter().any(|e| {
            let ElemKind::Str { value, .. } = &e.kind else {
                return false;
            };
            let Ok(string) = std::str::from_utf8(value) else {
                return true;
            };
            (with_regex && !self.cfg.word_regex.is_match(string)) || string.contains(' ')
        })
    }

    /// `matrix_of_complex_content?` for a Parser array whose values are
    /// `list`: every child array whose parent it is gets marked.
    fn mark_matrix(&mut self, list: &NodeList<'_>) {
        let children: Vec<Node<'_>> = list.iter().collect();
        if children.is_empty() || !children.iter().all(|c| c.as_array_node().is_some()) {
            return;
        }
        // Only a bracketed child ever asks.
        if !children.iter().any(|c| {
            c.as_array_node()
                .and_then(|a| a.opening_loc())
                .is_some_and(|o| o.as_slice() == b"[")
        }) {
            return;
        }
        let complex = children.iter().any(|c| {
            let a = c.as_array_node().expect("array");
            let elems = self.elems(&a.elements(), range(c));
            self.complex_content(&elems, true)
        });
        if complex {
            for c in &children {
                self.in_complex_matrix.insert(range(c));
            }
        }
    }

    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let Some(open) = node.opening_loc() else {
            return;
        };
        let open = open.as_slice();
        let whole = range(&node.as_node());
        if open == b"[" {
            let elements = node.elements();
            if elements.is_empty() {
                return;
            }
            let elems = self.elems(&elements, whole);
            // bracketed_array_of?(:str, node)
            if !elems.iter().all(|e| matches!(e.kind, ElemKind::Str { .. })) {
                return;
            }
            if elems
                .iter()
                .any(|e| matches!(e.kind, ElemKind::Str { heredoc: true, .. }))
                || self.complex_content(&elems, true)
                || self.in_complex_matrix.contains(&whole)
            {
                return;
            }
            self.check_bracketed_array(whole, &elems);
        } else if open.starts_with(b"%w") || open.starts_with(b"%W") {
            let elems = self.elems(&node.elements(), whole);
            self.check_percent_array(node, whole, &elems);
        }
    }

    /// `PercentArray#check_bracketed_array(node, 'w')`.
    fn check_bracketed_array(&mut self, (begin, end): (usize, usize), elems: &[Elem]) {
        let lines = self.source.line_index();
        // allowed_bracket_array?
        if percent_array::comments_in_array(
            &self.comment_lines,
            lines.line_of(begin),
            lines.line_of(end),
        ) || (elems.len() as f64) < self.cfg.min_size
            || self.invalid_context.contains(&(begin, end))
        {
            return;
        }
        if self.cfg.style != Style::Percent {
            return;
        }
        let words: Vec<Word> = elems
            .iter()
            .map(|e| Word {
                begin: e.begin,
                end: e.end,
                value: match &e.kind {
                    ElemKind::Str { value, .. } => value.clone(),
                    _ => unreachable!("bracketed arrays of str only"),
                },
                enc: StrEnc::of_literal(self.enc, e.utf8),
            })
            .collect();
        let replacement = percent_array::percent_literal_correction(
            self.source,
            (begin, end),
            &words,
            b'w',
            &self.cfg.delimiters,
        );
        self.add(begin, end, PERCENT_MSG.to_string(), replacement);
    }

    /// `PercentArray#check_percent_array`.
    fn check_percent_array(&mut self, node: &ArrayNode<'_>, whole: (usize, usize), elems: &[Elem]) {
        // invalid_percent_array_contents?
        let brackets_required = self.complex_content(elems, false);
        if !(self.cfg.style == Style::Brackets || brackets_required) {
            return;
        }
        let bracketed = self.build_bracketed_array(node, elems);
        let (prefer, state) = percent_array::preferred_array_code(&bracketed, self.enc);
        let message = format!("Use {prefer} for an array of words.");
        self.add(whole.0, whole.1, message, bracketed);
        if let Some(o) = self.offenses.last_mut() {
            o.message_state = state;
        }
    }

    /// `WordArray#build_bracketed_array`.
    fn build_bracketed_array(&self, node: &ArrayNode<'_>, elems: &[Elem]) -> Vec<u8> {
        if elems.is_empty() {
            return b"[]".to_vec();
        }
        let words: Vec<Vec<u8>> = elems
            .iter()
            .map(|e| match &e.kind {
                ElemKind::Dstr(parts) => {
                    percent_array::build_interpolated_string_literal(self.source, parts, self.enc)
                }
                ElemKind::Str { value, .. } => {
                    percent_array::to_string_literal(value, StrEnc::of_literal(self.enc, e.utf8))
                }
                ElemKind::Other => unreachable!("%w elements are str or dstr"),
            })
            .collect();
        let open_end = node.opening_loc().map_or(0, |l| l.end() as usize);
        let close_start = node.closing_loc().map_or(0, |l| l.start() as usize);
        let ranges: Vec<(usize, usize)> = elems.iter().map(|e| (e.begin, e.end)).collect();
        percent_array::build_bracketed_array_with_appropriate_whitespace(
            self.source,
            &words,
            &ranges,
            open_end,
            close_start,
        )
    }

    fn add(&mut self, begin: usize, end: usize, message: String, replacement: Vec<u8>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    /// Parser `==` of two nodes.
    fn parser_equal(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        let eq = crate::cops::util::ParserEq {
            src: &self.source.raw,
            file_path: Some(&self.path),
            fold_signed_numeric: false,
            legacy_static_regexp: false,
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: self.enc == ValueEnc::Transcoded,
            numblock: true,
        };
        eq.sexp(a) == eq.sexp(b)
    }
}

impl Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        if percent_array::ambiguous_block_call(node)
            && let Some(args) = node.arguments()
        {
            let args: Vec<Node<'_>> = args.arguments().iter().collect();
            for a in &args {
                if a.as_array_node().is_some() {
                    self.invalid_context.insert(range(a));
                }
            }
            // `parent.arguments.include?(node)` compares structurally.
            if let Some(r) = node.receiver()
                && r.as_array_node().is_some()
                && args
                    .iter()
                    .any(|a| a.as_array_node().is_some() && self.parser_equal(&r, a))
            {
                self.invalid_context.insert(range(&r));
            }
        }
    }

    fn visit_array_node(&mut self, node: &ArrayNode<'_>) {
        self.mark_matrix(&node.elements());
        self.on_array(node);
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'_>) {
        // Parser wraps the exception list in an `array`.
        self.mark_matrix(&node.exceptions());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::{Path, PathBuf};

    fn cfg(style: Style, min_size: f64, regex: &str) -> Config {
        Config {
            style,
            min_size,
            word_regex: Arc::new(Regexp::new(regex.to_string(), 0)),
            delimiters: [vec!['(', ')'], vec!['(', ')']],
        }
    }

    const WORD: &str = r"\A(?:\p{Word}|\p{Word}-\p{Word}|\n|\t)+\z";

    /// (source, message) of each offense, and the corrected source.
    fn run(src: &str, cfg: &Config) -> (Vec<(String, String)>, String) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(
            &file,
            &result,
            &NodeIndex::build(&result.node()),
            Path::new("/t/x.rb"),
            cfg,
        );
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
    fn percent_style() {
        let c = cfg(Style::Percent, 0.0, WORD);
        let (offs, out) = run(
            "['a', \"b\"]\n['a b']\nfoo ['x'] do end\n[\"one\", ?\\n]\n['', 'a']\n",
            &c,
        );
        assert_eq!(offs.len(), 2);
        assert_eq!(
            out,
            "%w(a b)\n['a b']\nfoo ['x'] do end\n%W(one \\n)\n['', 'a']\n"
        );
        let (_, out) = run("x = [\n  'a',\n  'b'\n]\n", &c);
        assert_eq!(out, "x = %w(\n  a\n  b\n)\n");
        assert_eq!(run("['a', # c\n 'b']\n[%q(), 'a']\n", &c).0.len(), 0);
        // A matrix with complex content, and a heredoc.
        assert_eq!(
            run("[['a', 'b'], ['c d']]\n['a', <<~A]\n  x\nA\n", &c)
                .0
                .len(),
            0
        );
        assert_eq!(run("[['a', 'b'], ['c', 1]]\n", &c).0.len(), 1);
        assert_eq!(run("['a'].foo ['a'] do end\n", &c).0.len(), 0);
        assert_eq!(run("['a'].foo ['b'] do end\n", &c).0.len(), 1);
        assert_eq!(
            run("%w(a\\ b c)\n", &c).0[0].1,
            "Use `['a b', 'c']` for an array of words."
        );
        assert_eq!(
            run("['a', 'b']\n", &cfg(Style::Percent, 3.0, WORD)).0.len(),
            0
        );
    }

    #[test]
    fn brackets_style() {
        let c = cfg(Style::Brackets, 0.0, WORD);
        let (offs, out) = run("%w[a b]\n%W[a#{b} #@c d]\n%w[]\n['a', 'b']\n", &c);
        assert_eq!(
            offs[0],
            (
                "%w[a b]".into(),
                "Use `['a', 'b']` for an array of words.".into()
            )
        );
        assert_eq!(
            out,
            "['a', 'b']\n[\"a#{b}\", \"#{@c}\", 'd']\n[]\n['a', 'b']\n"
        );
    }

    /// A `\u` escape makes the value UTF-8 in a binary source, as in
    /// Parser: the correction escapes it as `String#inspect` does, not as
    /// raw bytes.
    #[test]
    fn binary_source_unicode_escape() {
        let ascii = !percent_array::utf8_external();
        let src = "# encoding: binary\n[\"\\u00e9\", \"b\"]\n";
        let want = if ascii {
            "%W(\\u00E9 b)"
        } else {
            "%w(\u{e9} b)"
        };
        assert_eq!(
            run(src, &cfg(Style::Percent, 0.0, r"\S+")).1,
            format!("# encoding: binary\n{want}\n")
        );
        // Without the escape the value stays binary.
        let src = "# encoding: binary\n[\"\\xC3\\xA9\", \"b\"]\n";
        assert_eq!(
            run(src, &cfg(Style::Percent, 0.0, r"\S+")).1,
            "# encoding: binary\n%W(\\xC3\\xA9 b)\n"
        );
        let src = "# encoding: binary\n%W(a#{x}\\u0061\\xC3\\xA9 b)\n";
        assert_eq!(
            run(src, &cfg(Style::Brackets, 0.0, WORD)).1,
            "# encoding: binary\n[\"a#{x}a\\xC3\\xA9\", 'b']\n"
        );
        let src = "# encoding: binary\n%W(a#{x}\\u00e9 b)\n";
        let want = if ascii { "\\u00E9" } else { "\u{e9}" };
        assert_eq!(
            run(src, &cfg(Style::Brackets, 0.0, WORD)).1,
            format!("# encoding: binary\n[\"a#{{x}}{want}\", 'b']\n")
        );
    }

    #[test]
    fn file_and_regex() {
        let c = cfg(Style::Percent, 0.0, r"\S+");
        let (_, out) = run("['a', __FILE__]\n", &c);
        assert_eq!(out, "%w(a /t/x.rb)\n");
        assert_eq!(
            run("['a', __FILE__]\n", &cfg(Style::Percent, 0.0, WORD))
                .0
                .len(),
            0
        );
    }
}
