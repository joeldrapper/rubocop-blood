//! `Lint/PercentSymbolArray`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `array` whose `loc.begin`
//! is `%i…` or `%I…` (the `PercentLiteral` mixin) and flags the whole array
//! when one of its children has a first child whose `to_s` contains an
//! alphanumeric character and starts with `:` or ends with `,`. The
//! correction removes a trailing `,` and a leading `:` from every child's
//! source. Parser-vs-Prism mapping:
//!
//! * The `array` = a Prism ArrayNode whose `opening_loc` starts with `%i` or
//!   `%I` (`type` is `loc.begin.source[0..-2]`, so the delimiter does not
//!   matter).
//! * Its children are `sym` (Prism's SymbolNode, no `opening_loc`) and, in
//!   `%I` only, `dsym` (InterpolatedSymbolNode) for elements with
//!   interpolation. A `sym`'s first child is its value (Prism's
//!   `unescaped`; an escaped newline in an element stays one `sym`). A
//!   `dsym`'s first child is a node, whose `to_s` is its S-expression
//!   (`(str "a")`, `(begin ...)`), which always ends with `)` and never
//!   starts with `:`, so a `dsym` never makes an offense; it is still
//!   corrected by source.
//! * The value's encoding: in a binary file it is ASCII-8BIT, where
//!   `[[:alnum:]]` only matches ASCII; in a UTF-8 file it is Prism's
//!   `unescaped` as is; in another encoding Parser lexes the buffer
//!   transcoded to UTF-8, so a non-ASCII value is taken from a reparse of
//!   the array's transcoded source.
//! * The correction calls only `remove_trailing`/`remove_leading` of one
//!   ASCII character, so it is `edits` with empty replacements, sorted by
//!   position as `Offense#corrections` lists them.

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::ArrayNode;

pub const COP_NAME: &str = "Lint/PercentSymbolArray";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PercentSymbolArray),
    notes: "zero diffs (offenses + edits, -a/-A) on the spec corpus, 5 repos x default/own config (no offenses there), and adversarial inputs (binary, ISO-8859-1, Shift_JIS, CRLF, escapes, dsym elements, non-ASCII alnum); no config options",
};

const MSG: &str =
    "Within `%i`/`%I`, ':' and ',' are unnecessary and may be unwanted in the resulting symbols.";

pub struct PercentSymbolArray;

pub struct Cfg;

impl super::NativeCop for PercentSymbolArray {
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
        check(file.source, file.nodes())
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, nodes: &super::nodes::NodeIndex<'_>) -> Vec<Offense> {
    let mut w = Walker {
        source,
        offenses: vec![],
    };
    w.walk(nodes);
    w.offenses
}

struct Walker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

/// A `sym` value as upstream's `child.children.first.to_s`.
enum Value {
    /// ASCII-8BIT bytes.
    Binary(Vec<u8>),
    Text(String),
}

impl Value {
    /// `literal.start_with?(':') || literal.end_with?(',')`, unless
    /// `non_alphanumeric_literal?`.
    fn suspicious(&self) -> bool {
        match self {
            Value::Binary(b) => {
                b.iter().any(u8::is_ascii_alphanumeric)
                    && (b.first() == Some(&b':') || b.last() == Some(&b','))
            }
            Value::Text(s) => {
                s.chars().any(crate::unicode::is_alnum) && (s.starts_with(':') || s.ends_with(','))
            }
        }
    }
}

impl Walker<'_> {
    /// The values of the array's `sym` elements, by element index (`None`
    /// for a `dsym`).
    fn values(&self, node: &ArrayNode<'_>) -> Vec<Option<Value>> {
        let enc = self.source.encoding();
        let raw: Vec<Option<Vec<u8>>> = node
            .elements()
            .iter()
            .map(|e| e.as_symbol_node().map(|s| s.unescaped().to_vec()))
            .collect();
        if enc.is_binary() {
            return raw.into_iter().map(|v| v.map(Value::Binary)).collect();
        }
        let transcoded = !matches!(enc.name, "UTF-8" | "US-ASCII")
            && raw.iter().flatten().any(|v| !v.is_ascii());
        if transcoded {
            let loc = node.location();
            let text = self.source.text(loc.start() as usize, loc.end() as usize);
            if let Some(values) = reparse(text.as_bytes())
                && values.len() == raw.len()
            {
                return values;
            }
        }
        raw.into_iter()
            .map(|v| v.map(|b| Value::Text(String::from_utf8_lossy(&b).into_owned())))
            .collect()
    }

    fn on_array(&mut self, node: &ArrayNode<'_>) {
        let Some(open) = node.opening_loc() else {
            return;
        };
        let open = open.as_slice();
        // `percent_literal?(node) && %w[%i %I].include?(type(node))`
        if !(open.starts_with(b"%i") || open.starts_with(b"%I")) {
            return;
        }
        let values = self.values(node);
        if !values.iter().flatten().any(Value::suspicious) {
            return;
        }
        let mut edits = vec![];
        for child in node.elements().iter() {
            let loc = child.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            let text = self.source.text(b, e);
            if text.ends_with(',') {
                edits.push(remove(e - 1, e));
            }
            if text.starts_with(':') {
                edits.push(remove(b, b + 1));
            }
        }
        // `Offense#corrections` lists the corrector's replacements by position.
        edits.sort_by_key(|e| e.begin);
        let loc = node.location();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Warning,
            message: MSG.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            // A corrector that makes no change is not a correction.
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }
}

fn remove(begin: usize, end: usize) -> Edit {
    Edit {
        begin,
        end,
        replacement: vec![],
        replacement_json: None,
    }
}

/// The `sym` values of the array literal `text` (UTF-8), parsed alone.
fn reparse(text: &[u8]) -> Option<Vec<Option<Value>>> {
    let result = ruby_prism::parse(text);
    if result.errors().next().is_some() {
        return None;
    }
    let program = result.node();
    let first = program
        .as_program_node()?
        .statements()
        .body()
        .iter()
        .next()?;
    let array = first.as_array_node()?;
    Some(
        array
            .elements()
            .iter()
            .map(|e| {
                e.as_symbol_node()
                    .map(|s| Value::Text(String::from_utf8_lossy(s.unescaped()).into_owned()))
            })
            .collect(),
    )
}

impl Walker<'_> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// (source, corrected source) of each offense.
    fn run(src: &[u8]) -> (Vec<String>, Vec<u8>) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.to_vec());
        let result = ruby_prism::parse(src);
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &crate::cops::nodes::NodeIndex::build(&result.node()));
        offs.sort_by_key(|o| o.begin);
        let mut out = src.to_vec();
        let mut edits: Vec<Edit> = offs.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.splice(e.begin..e.end, e.replacement);
        }
        let offs = offs
            .into_iter()
            .map(|o| String::from_utf8_lossy(&src[o.begin..o.end]).into_owned())
            .collect();
        (offs, out)
    }

    #[test]
    fn offenses_and_corrections() {
        let (offs, out) = run(b"%i(:foo, :bar)\n%I[foo, b#{1}, :c]\n%i(foo bar)\n%i{$,}\n");
        assert_eq!(offs, vec!["%i(:foo, :bar)", "%I[foo, b#{1}, :c]"]);
        assert_eq!(out, b"%i(foo bar)\n%I[foo b#{1} c]\n%i(foo bar)\n%i{$,}\n");
    }

    #[test]
    fn values() {
        // A dsym never counts; escapes count as their value.
        let (offs, _) = run(b"%I[:a#{1}]\n%I[\\x3afoo]\n%i[\\x3afoo]\n%w[:a]\n%i[: ,]\n");
        assert_eq!(offs, vec!["%I[\\x3afoo]"]);
        // Binary: only ASCII is alphanumeric.
        let (offs, out) = run(b"# encoding: BINARY\n%i[\xC0 :foo]\n%i[:\xC0]\n");
        assert_eq!(offs, vec!["%i[\u{FFFD} :foo]"]);
        assert_eq!(out, b"# encoding: BINARY\n%i[\xC0 foo]\n%i[:\xC0]\n");
        // Other encodings: the transcoded value.
        let (offs, _) = run("%i[:é]\n".as_bytes());
        assert_eq!(offs, vec!["%i[:é]"]);
        let (offs, _) = run(b"# encoding: ISO-8859-1\n%i[:\xE9]\n");
        assert_eq!(offs.len(), 1);
    }
}
