//! `Lint/TripleQuotes`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `dstr` whose source starts
//! with at least three quote characters (`'` or `"`, mixed) and that has at
//! least one direct `str` child with an empty value. It flags the whole
//! `dstr` and removes each empty `str` child, keeping the first one when
//! every child is an empty `str`.
//!
//! Parser-vs-Prism mapping. Only an `InterpolatedStringNode` can be a `dstr`
//! with an empty `str` child: a multi-line plain literal (a `dstr` of one
//! non-empty `str` per line in Parser, a `StringNode` in Prism) never has
//! one, and a heredoc's source starts with `<<`. The `dstr`'s range is the
//! Prism node's location, and each child's range is its part's location.
//!
//! * Adjacent literals (`"" "a" ""`, `"""a"""`) are one flat `dstr` in
//!   Parser; Prism keeps the chain flat too (an `InterpolatedStringNode`
//!   without an opening), and each part, which has its own opening, is
//!   exactly one Parser child. A `StringNode` part with an empty `unescaped`
//!   is an empty `str`, except:
//!   - a `%` literal (`%()`, `%q()`) is a childless `dstr` under both
//!     engines;
//!   - under `parser_prism` (the default from Ruby 3.3), a literal whose
//!     content holds a newline is rebuilt line by line, and a literal whose
//!     content is only line continuations (`"\` newline `"`) becomes a
//!     childless `dstr`; under `parser_whitequark` it is `str ""`.
//! * An interpolating literal (`"a#{b}"`, `%W` elements) has content chunks
//!   (`StringNode` parts without an opening) besides its `begin`s. An empty
//!   chunk (`\` newline, or `\u{}` from Ruby 3.3) is no child at all under
//!   `parser_whitequark`. Under `parser_prism` a chunk holding a newline is
//!   split into non-empty lines (none when it is empty), and any other chunk
//!   is a `str` with its value, so `\u{}` is an empty `str`
//!   (`"''#{a}\u{}"` offends).
//!
//! The correction only calls `corrector.remove`, so it is a list of edits.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{InterpolatedStringNode, Node, Visit};

pub const COP_NAME: &str = "Lint/TripleQuotes";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TripleQuotes),
    notes: "Verified: spec corpus, 5 repos (own + default config), autocorrect -a/-A on rails/mastodon/discourse and the spec corpus.",
};

const MSG: &str =
    "Delimiting a string with multiple quotes has no effect, use a single quote instead.";

pub struct TripleQuotes;

pub struct Cfg {
    whitequark: bool,
}

impl super::NativeCop for TripleQuotes {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let whitequark = match config.parser_engine().as_str() {
            "parser_whitequark" => true,
            "parser_prism" => false,
            _ => return Err("unsupported ParserEngine".into()),
        };
        Ok(Box::new(Cfg { whitequark }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            whitequark: self.whitequark,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// What a Prism part of an `InterpolatedStringNode` is among the Parser
/// `dstr`'s children.
enum Child {
    /// An empty `str`.
    Empty,
    /// No child at all (an empty content chunk Parser drops).
    None,
    /// Children that are not empty `str`s.
    Other,
}

impl Walker<'_> {
    fn child(&self, part: &Node<'_>) -> Child {
        let Some(s) = part.as_string_node() else {
            return Child::Other;
        };
        let empty = s.unescaped().is_empty();
        let multiline = s.content_loc().as_slice().contains(&b'\n');
        match s.opening_loc() {
            Some(open) => {
                let percent = open.as_slice().starts_with(b"%");
                if empty && !percent && (self.whitequark || !multiline) {
                    Child::Empty
                } else {
                    Child::Other
                }
            }
            None if !empty => Child::Other,
            None if self.whitequark || multiline => Child::None,
            None => Child::Empty,
        }
    }

    fn on_dstr(&mut self, node: &InterpolatedStringNode<'_>) {
        let mut empty: Vec<Edit> = vec![];
        let mut other = false;
        for part in node.parts().iter() {
            match self.child(&part) {
                Child::Empty => empty.push(Edit {
                    begin: part.location().start() as usize,
                    end: part.location().end() as usize,
                    replacement: vec![],
                    replacement_json: None,
                }),
                Child::None => {}
                Child::Other => other = true,
            }
        }
        if empty.is_empty() {
            return;
        }
        let begin = node.location().start() as usize;
        let end = node.location().end() as usize;
        let opening_quotes = self.src[begin..end]
            .iter()
            .take_while(|&&b| b == b'\'' || b == b'"')
            .count();
        if opening_quotes < 3 {
            return;
        }
        // If the node is composed of only empty `str` nodes, keep one.
        if !other {
            empty.remove(0);
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(empty),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.on_dstr(node);
        ruby_prism::visit_interpolated_string_node(self, node);
    }
}
