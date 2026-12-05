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
//! * Under parser_whitequark (any engine but parser_prism), Parser lexes a
//!   unary sign followed by whitespace and an unsigned numeric literal
//!   (`- 1`, `+ 1.5`, `- 1r`, `- 1i`) as one `int`/`float`/`rational`/
//!   `complex` whose range starts at the sign; Prism keeps a `-@`/`+@`
//!   CallNode with the same range (`util::signed_numeric`). parser_prism
//!   keeps the `send`, which is valid.
//! * A node's `source` is its Prism location (a heredoc's is its opening,
//!   as in Parser): read with `SourceFile::quote` for the message and
//!   copied with `SourceFile::buffer_bytes` into the correction. The
//!   correction is one `replace`, hence `edits`.
//! * In a `# encoding: binary` source the sources are `ASCII-8BIT`
//!   strings; their `join(', ')` stays binary and `format` of it into the
//!   ASCII `MSG` gives a binary string flagged 7-bit
//!   (`State::FORMATTED_BINARY`) when it quotes non-ASCII bytes. Other
//!   encodings are UTF-8 in Parser's buffer, so their messages are plain.

use super::util::{offense, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::Quote;
use ruby_prism::{Node, RescueNode, Visit};

pub const COP_NAME: &str = "Lint/RescueType";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RescueType),
    notes: "Verified against 1.92.3: 0 diffs on offenses, -a and -A for the spec corpus (73 offenses, 73 files corrected) and the 10 corpus variants (0 offenses); spaced signed numerics (`- 1`, `+ 1.5`, `- 1r`, `- 1i`) at 2.7, 3.3/3.4 parser_whitequark and 3.4 parser_prism; edge files at Ruby 2.7 and 3.4 incl. CRLF, ISO-8859-1, Shift_JIS and UTF-8, and `# encoding: binary`/ascii-8bit sources whose message quotes raw non-UTF-8 bytes (a binary `format`ted message, 7-bit flagged), byte for byte in the default and json formatters with -a/-A, including upstream's crashes (progress raises `invalid byte sequence in UTF-8` on such a message, json `source sequence is illegal/malformed utf-8` on such a correction: exit 2); no options",
};

pub struct RescueType;

pub struct Cfg {
    /// Parser (not parser_prism) folds a spaced sign into a numeric literal.
    whitequark: bool,
}

impl super::NativeCop for RescueType {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            whitequark: config.parser_engine() != "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: file.source,
            whitequark: self.whitequark,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s crate::source::SourceFile,
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// Whether the exception's Parser type is in `INVALID_TYPES`. Under
/// Parser, `- 1`/`+ 1.5` (a Prism unary CallNode) is one numeric literal
/// spanning the sign, so it is invalid too.
fn invalid_type(node: &Node<'_>, whitequark: bool) -> bool {
    if whitequark
        && node
            .as_call_node()
            .is_some_and(|c| signed_numeric(&c).is_some())
    {
        return true;
    }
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
    fn source(&self, node: &Node<'_>) -> Quote {
        let loc = node.location();
        self.src.quote(loc.start() as usize, loc.end() as usize)
    }

    fn on_resbody(&mut self, node: &RescueNode<'_>) {
        let exceptions: Vec<Node<'_>> = node.exceptions().iter().collect();
        let Some(last) = exceptions.last() else {
            return;
        };
        let (invalid, valid): (Vec<&Node<'_>>, Vec<&Node<'_>>) = exceptions
            .iter()
            .partition(|e| invalid_type(e, self.whitequark));
        if invalid.is_empty() {
            return;
        }
        let quotes: Vec<Quote> = invalid.iter().map(|n| self.source(n)).collect();
        let message = format!(
            "Rescuing from `{}` will raise a `TypeError` instead of catching the actual exception.",
            quotes
                .iter()
                .map(|q| q.text.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
        // `join` of binary sources stays binary; `format` flags it 7-bit.
        let message_state = Quote::state_of(&quotes, State::FORMATTED_BINARY);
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
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Warning,
                message,
                keyword.start() as usize,
                list_end,
                Some(vec![edit]),
            )
            .with_message_state(message_state),
        );
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.on_resbody(node);
        ruby_prism::visit_rescue_node(self, node);
    }
}
