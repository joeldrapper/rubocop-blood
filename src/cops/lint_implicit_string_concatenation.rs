//! `Lint/ImplicitStringConcatenation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `dstr` and each pair of
//! consecutive children that are both `str`/`dstr`, where the first ends on
//! the line the second starts on and the first's source starts with `'` or
//! `"` and ends with that same character. It flags the pair's joined range.
//! Parser-vs-Prism mapping:
//!
//! * Parser `dstr` = a Prism InterpolatedStringNode (adjacent literals,
//!   interpolation, heredocs, `%W` elements), or a StringNode whose content
//!   spans several source lines (Parser splits it into one `str` per line).
//!   The latter's children are content pieces: every piece but the last ends
//!   with a newline, so none can pass the delimiter test, and such a node
//!   never offends.
//! * An InterpolatedStringNode's parts map one to one onto Parser's
//!   children, except that a content part (a StringNode without an opening)
//!   is split per line in Parser. Content pieces never pass the delimiter
//!   test either (Parser splits only after a newline, and a content piece
//!   followed by another `str`/`dstr` on its line does not occur), so the
//!   only possible left-hand sides are parts with an opening `'` or `"`
//!   (adjacent literals), which always end with their quote. Either side is
//!   a "string literal" when it is a StringNode or InterpolatedStringNode
//!   (a part is never anything else but EmbeddedStatements/Variable).
//! * `last_line == first_line`: no newline between the two parts (Parser's
//!   `last_line` of a range ending after a newline is the next line, which
//!   only matters for content pieces).
//! * The message suffix comes from the outer `dstr`'s Parser parent:
//!   `array` = an ArrayNode element (`[...]`, `%W`, `a = x, y`, `a, b = x,
//!   y`) or a `rescue` exception list (Parser wraps it in an `array`);
//!   `send` (not `csend`) = the receiver or a direct argument of a CallNode
//!   without `&.` (but not the CallNode of a `match_with_lvasgn`, Prism's
//!   MatchWriteNode), the receiver or index arguments of the `send` Parser
//!   nests in `a[i] += 1` / `a.b += 1` / `a[i], b = ...` / `a.b, c = ...`.
//! * `display_str`: a node whose source spans lines is shown as
//!   `str_content(node).inspect`, where `str_content` joins the values of
//!   every Parser `str` in the subtree: StringNode (`unescaped`), XString,
//!   regexp contents (raw source, as Parser's `regexp` holds them),
//!   `__FILE__` (the file path).
//! * Correction: `remove` the side whose value is `''` (only an empty
//!   StringNode: a `dstr` value is never empty), otherwise `replace` the gap
//!   with ` + `; all are plain edits.

use super::nodes::Kind;
use super::style_string_literals::ValueEncoding;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    ArrayNode, InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode,
    InterpolatedStringNode, MatchLastLineNode, Node, RegularExpressionNode, RescueNode,
    SourceFileNode, StringNode, Visit, XStringNode,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/ImplicitStringConcatenation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ImplicitStringConcatenation),
    notes: "No options. 0 diffs: spec corpus (11 offenses), rails/mastodon/discourse/sinatra/rubocop-rspec own and default config (0 offenses), difftest -a/-A on rails/mastodon/discourse and -A on the rubocop spec corpus (54 offenses, 37 files corrected).",
};

const FOR_ARRAY: &str =
    " Or, if they were intended to be separate array elements, separate them with a comma.";
const FOR_METHOD: &str =
    " Or, if they were intended to be separate method arguments, separate them with a comma.";

pub struct ImplicitStringConcatenation;

pub struct Cfg;

impl super::NativeCop for ImplicitStringConcatenation {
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

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            parents: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::InterpolatedStringNode,
            Kind::ArrayNode,
            Kind::RescueNode,
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::InterpolatedStringNode => {
                    w.on_dstr(&node.as_interpolated_string_node().unwrap())
                }
                Kind::ArrayNode => w.visit_array_node(&node.as_array_node().unwrap()),
                Kind::RescueNode => w.visit_rescue_node(&node.as_rescue_node().unwrap()),
                Kind::CallNode => {
                    // The call of a MatchWriteNode (a `match_with_lvasgn`)
                    // is not a `send`.
                    if nodes.parent(id).map(|p| nodes.kind(p)) != Some(Kind::MatchWriteNode) {
                        let node = node.as_call_node().unwrap();
                        w.mark_send(node.receiver(), node.arguments(), node.is_safe_navigation());
                    }
                }
                Kind::CallOperatorWriteNode => {
                    let node = node.as_call_operator_write_node().unwrap();
                    w.mark_send(node.receiver(), None, node.is_safe_navigation());
                }
                Kind::CallOrWriteNode => {
                    let node = node.as_call_or_write_node().unwrap();
                    w.mark_send(node.receiver(), None, node.is_safe_navigation());
                }
                Kind::CallAndWriteNode => {
                    let node = node.as_call_and_write_node().unwrap();
                    w.mark_send(node.receiver(), None, node.is_safe_navigation());
                }
                Kind::CallTargetNode => {
                    let node = node.as_call_target_node().unwrap();
                    w.mark_send(Some(node.receiver()), None, node.is_safe_navigation());
                }
                Kind::IndexOperatorWriteNode => {
                    let node = node.as_index_operator_write_node().unwrap();
                    w.mark_send(node.receiver(), node.arguments(), node.is_safe_navigation());
                }
                Kind::IndexOrWriteNode => {
                    let node = node.as_index_or_write_node().unwrap();
                    w.mark_send(node.receiver(), node.arguments(), node.is_safe_navigation());
                }
                Kind::IndexAndWriteNode => {
                    let node = node.as_index_and_write_node().unwrap();
                    w.mark_send(node.receiver(), node.arguments(), node.is_safe_navigation());
                }
                Kind::IndexTargetNode => {
                    let node = node.as_index_target_node().unwrap();
                    w.mark_send(
                        Some(node.receiver()),
                        node.arguments(),
                        node.is_safe_navigation(),
                    );
                }
                _ => {}
            }
        }
        w.offenses
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent {
    Array,
    Send,
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// Parser parent kinds of the InterpolatedStringNodes about to be
    /// visited, by location.
    parents: HashMap<(usize, usize), Parent>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_string_literal(node: &Node<'_>) -> bool {
    node.as_string_node().is_some() || node.as_interpolated_string_node().is_some()
}

/// The source's first byte when it is a quote that implicit concatenation
/// can end with (`ending_delimiter`), and the source ends with it.
fn quoted(node: &Node<'_>) -> bool {
    let s = node.location().as_slice();
    matches!(s.first(), Some(b'\'' | b'"')) && s.last() == s.first()
}

impl<'a, 'f> Walker<'a, 'f> {
    fn mark(&mut self, node: &Node<'_>, parent: Parent) {
        if node.as_interpolated_string_node().is_some() {
            self.parents.insert(range(node), parent);
        }
    }

    fn mark_args(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>, parent: Parent) {
        if let Some(args) = args {
            for a in args.arguments().iter() {
                self.mark(&a, parent);
            }
        }
    }

    fn mark_send(
        &mut self,
        receiver: Option<Node<'_>>,
        args: Option<ruby_prism::ArgumentsNode<'_>>,
        safe_nav: bool,
    ) {
        if safe_nav {
            return;
        }
        if let Some(r) = receiver {
            self.mark(&r, Parent::Send);
        }
        self.mark_args(args, Parent::Send);
    }

    fn on_dstr(&mut self, node: &InterpolatedStringNode<'_>) {
        let loc = node.location();
        let parent = self
            .parents
            .remove(&(loc.start() as usize, loc.end() as usize));
        let parts: Vec<Node<'_>> = node.parts().iter().collect();
        let src = &self.file.source.raw;
        for pair in parts.windows(2) {
            let (lhs, rhs) = (&pair[0], &pair[1]);
            if !is_string_literal(lhs) || !is_string_literal(rhs) {
                continue;
            }
            let (lb, le) = range(lhs);
            let (rb, re) = range(rhs);
            if src[le..rb].contains(&b'\n') {
                continue;
            }
            if !quoted(lhs) {
                continue;
            }
            let (lq, rq) = (self.display_str(lhs), self.display_str(rhs));
            let mut message = format!(
                "Combine {} and {} into a single string literal, rather than using implicit string concatenation.",
                lq.text, rq.text
            );
            // `format`, then `<<` of ASCII text, which keeps its state.
            let message_state =
                crate::source::Quote::state_of([&lq, &rq], crate::rstring::State::FORMATTED_BINARY);
            match parent {
                Some(Parent::Array) => message.push_str(FOR_ARRAY),
                Some(Parent::Send) => message.push_str(FOR_METHOD),
                None => {}
            }
            let empty = |n: &Node<'_>| n.as_string_node().is_some_and(|s| s.unescaped().is_empty());
            let edit = if empty(lhs) {
                Edit {
                    begin: lb,
                    end: le,
                    replacement: vec![],
                    replacement_json: None,
                }
            } else if empty(rhs) {
                Edit {
                    begin: rb,
                    end: re,
                    replacement: vec![],
                    replacement_json: None,
                }
            } else {
                Edit {
                    begin: le,
                    end: rb,
                    replacement: b" + ".to_vec(),
                    replacement_json: None,
                }
            };
            self.offenses.push(
                offense(
                    COP_NAME,
                    Severity::Warning,
                    message,
                    lb,
                    re,
                    Some(vec![edit]),
                )
                .with_message_state(message_state),
            );
        }
    }

    fn display_str(&self, node: &Node<'_>) -> crate::source::Quote {
        let (b, e) = range(node);
        let source = &self.file.source.raw[b..e];
        if !source.contains(&b'\n') {
            return self.file.source.quote(b, e);
        }
        let mut c = Collector {
            path: self.file.path.as_os_str().as_encoded_bytes(),
            out: vec![],
        };
        c.visit(node);
        let text = match ValueEncoding::of(self.file.source) {
            ValueEncoding::Binary => binary_inspect(&c.out),
            _ => utf8_inspect(&c.out, utf8_external()),
        };
        crate::source::Quote {
            text,
            binary: false,
        }
    }
}

impl Walker<'_, '_> {
    fn visit_array_node(&mut self, node: &ArrayNode<'_>) {
        for e in node.elements().iter() {
            self.mark(&e, Parent::Array);
        }
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'_>) {
        for e in node.exceptions().iter() {
            self.mark(&e, Parent::Array);
        }
    }
}

/// `str_content`: the values of every Parser `str` in a subtree, joined.
struct Collector<'a> {
    path: &'a [u8],
    out: Vec<u8>,
}

impl Collector<'_> {
    /// The parts of an interpolated regexp: its `str` children hold the raw
    /// source.
    fn regexp_parts(&mut self, parts: ruby_prism::NodeList<'_>) {
        for p in parts.iter() {
            if let Some(s) = p.as_string_node() {
                self.out.extend_from_slice(s.location().as_slice());
            } else {
                self.visit(&p);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Collector<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.out.extend_from_slice(node.unescaped());
    }

    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.out.extend_from_slice(node.unescaped());
    }

    fn visit_source_file_node(&mut self, _node: &SourceFileNode<'pr>) {
        self.out.extend_from_slice(self.path);
    }

    fn visit_regular_expression_node(&mut self, node: &RegularExpressionNode<'pr>) {
        self.out.extend_from_slice(node.content_loc().as_slice());
    }

    fn visit_match_last_line_node(&mut self, node: &MatchLastLineNode<'pr>) {
        self.out.extend_from_slice(node.content_loc().as_slice());
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.regexp_parts(node.parts());
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.regexp_parts(node.parts());
    }
}

/// Whether Ruby's `Encoding.default_external` is UTF-8 (otherwise
/// US-ASCII); a private copy of `Style/StringLiterals`' helper.
fn utf8_external() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("external"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

/// Whether `String#inspect` prints the character as is: `[[:print:]]`,
/// and only ASCII when the external encoding is not UTF-8.
fn printable(c: char, utf8_external: bool) -> bool {
    (utf8_external || c.is_ascii()) && crate::unicode::is_print(c)
}

/// Ruby's `String#inspect` for a UTF-8 string, invalid bytes as `\xNN`
/// (a private copy of `Lint/LiteralInInterpolation`'s).
fn utf8_inspect(s: &[u8], utf8_external: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for chunk in s.utf8_chunks() {
        let mut chars = chunk.valid().chars().peekable();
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
                c if printable(c, utf8_external) => out.push(c),
                c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
                c => out.push_str(&format!("\\u{:04X}", c as u32)),
            }
        }
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{b:02X}"));
        }
    }
    out.push('"');
    out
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
