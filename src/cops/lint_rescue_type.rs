//! `Lint/RescueType`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `resbody` whose
//! `exceptions` include a literal of a type in `INVALID_TYPES` (`array
//! complex dstr false float hash nil int rational str sym true`). It flags
//! from the `rescue` keyword through the end of the exception list and
//! corrects by replacing the range from the keyword's end through the end of
//! the list with the remaining (valid) exceptions' sources joined by `, `,
//! prefixed by a space (or nothing when none remain). Parser-vs-Prism
//! mapping:
//!
//! * `resbody` = a Prism RescueNode (`begin`/`def`/block bodies, every
//!   `rescue` clause of a chain via `subsequent`). The rescue modifier
//!   (RescueModifierNode) is a `resbody` with no exceptions in Parser, so it
//!   never offends and is not visited as one.
//! * The `resbody`'s first child is an `array` of the exceptions whose
//!   range runs from the first exception's start to the last one's end =
//!   Prism's `exceptions` list; no exceptions = no array, no offense.
//! * Invalid types: `array` = ArrayNode, `hash` = HashNode, `str` =
//!   StringNode (including `?a` and single-line heredocs) or SourceFileNode
//!   (`__FILE__`), `dstr` = InterpolatedStringNode (interpolation, `"a" "b"`
//!   concatenation, multi-line heredocs), `int` = IntegerNode or
//!   SourceLineNode (`__LINE__`), `float` = FloatNode, `rational` =
//!   RationalNode, `complex` = ImaginaryNode, `sym` = SymbolNode (not
//!   InterpolatedSymbolNode, which is `dsym`), `nil`/`true`/`false` =
//!   Nil/True/FalseNode. A parenthesized literal is a `begin`
//!   (ParenthesesNode) and a splat is a `splat`: both valid.
//! * A node's `source` is its Prism location (a heredoc's is its opening,
//!   as in Parser): read with `SourceFile::text` for the message and
//!   copied with `SourceFile::buffer_bytes` into the correction. The
//!   correction is one `replace`, hence `edits`.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, RescueNode, Visit};

pub const COP_NAME: &str = "Lint/RescueType";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&RescueType),
    notes: "0 diffs: spec corpus (72), 10 repo runs (0 offenses), -a/-A on rails/mastodon/discourse, -A on the rubocop spec corpus (73 corrected), edge files at Ruby 2.7 and 3.4 incl. CRLF, ISO-8859-1, Shift_JIS and binary corrections; no options. One diff: a binary (ASCII-8BIT) file's message keeps raw non-UTF-8 bytes upstream, U+FFFD here (Offense::message is a String).",
};

pub struct RescueType;

pub struct Cfg;

impl super::NativeCop for RescueType {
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
            src: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
}

/// Whether the exception's Parser type is in `INVALID_TYPES`.
fn invalid_type(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::ArrayNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::FalseNode { .. }
            | Node::FloatNode { .. }
            | Node::HashNode { .. }
            | Node::NilNode { .. }
            | Node::IntegerNode { .. }
            | Node::SourceLineNode { .. }
            | Node::RationalNode { .. }
            | Node::StringNode { .. }
            | Node::SourceFileNode { .. }
            | Node::SymbolNode { .. }
            | Node::TrueNode { .. }
    )
}

impl Walker<'_> {
    fn source(&self, node: &Node<'_>) -> std::borrow::Cow<'_, str> {
        let loc = node.location();
        self.src.text(loc.start() as usize, loc.end() as usize)
    }

    fn on_resbody(&mut self, node: &RescueNode<'_>) {
        let exceptions: Vec<Node<'_>> = node.exceptions().iter().collect();
        let Some(last) = exceptions.last() else {
            return;
        };
        let (invalid, valid): (Vec<&Node<'_>>, Vec<&Node<'_>>) =
            exceptions.iter().partition(|e| invalid_type(e));
        if invalid.is_empty() {
            return;
        }
        let join = |nodes: &[&Node<'_>]| -> String {
            nodes
                .iter()
                .map(|n| self.source(n))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let message = format!(
            "Rescuing from `{}` will raise a `TypeError` instead of catching the actual exception.",
            join(&invalid)
        );
        let keyword = node.keyword_loc();
        let list_end = last.location().end() as usize;
        // `correction`: the valid exceptions' sources joined by `, `, with a
        // leading space unless none remain, copied from Parser's buffer.
        let mut replacement = Vec::new();
        for (i, n) in valid.iter().enumerate() {
            replacement.extend_from_slice(if i == 0 { b" " } else { b", " });
            let loc = n.location();
            self.src
                .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut replacement);
        }
        let edit = Edit {
            begin: keyword.end() as usize,
            end: list_end,
            replacement,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            keyword.start() as usize,
            list_end,
            Some(vec![edit]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.on_resbody(node);
        ruby_prism::visit_rescue_node(self, node);
    }
}
