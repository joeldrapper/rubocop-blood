//! `Naming/HeredocDelimiterNaming`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) includes the `Heredoc` mixin: every Parser
//! `str`/`dstr`/`xstr` whose location is a `Map::Heredoc` goes to
//! `on_heredoc`. The delimiter is `OPENING_DELIMITER`'s second capture on the
//! node's source (the opening `<<~EOS`, quotes stripped); it is meaningful
//! when it has an ASCII word character and no `ForbiddenDelimiters` regexp
//! matches it. Otherwise the offense covers the closing delimiter
//! (`loc.heredoc_end`), or the opening when the node has no children.
//! Parser-vs-Prism mapping:
//!
//! * A heredoc `str`/`dstr`/`xstr` = a Prism StringNode,
//!   InterpolatedStringNode, XStringNode or InterpolatedXStringNode whose
//!   `opening_loc` starts with `<<`. The pieces of a heredoc's body (plain
//!   `str` children in Parser, StringNodes without an opening in Prism) are
//!   not heredocs in either.
//! * The node's source (`loc.expression`) = Prism's `opening_loc`.
//! * `loc.heredoc_end` = Prism's `closing_loc` (the terminator line, with
//!   its indentation) without the line break Prism includes (`\n`, or
//!   `\r\n` in the raw source).
//! * `node.children.empty?` (an empty body, Parser's childless `dstr` or
//!   `xstr`) = an empty `content_loc` (StringNode, XStringNode) or no
//!   `parts` (the interpolated nodes). A body whose last line ends in a
//!   line continuation never terminates, so Parser dropping empty `str`
//!   pieces cannot empty a body Prism sees as non-empty.
//!
//! `ForbiddenDelimiters` is `cop_config['ForbiddenDelimiters'] || []`, each
//! entry passed to `Regexp.new` (a regexp keeps its options, a string gets
//! none); anything upstream would raise on goes to the bridge.

use super::util::offense;
use crate::config::value::{Regexp, Value};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::sync::Arc;

pub const COP_NAME: &str = "Naming/HeredocDelimiterNaming";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HeredocDelimiterNaming),
    notes: "0 diffs: spec corpus; rails, mastodon, discourse, sinatra, rubocop-rspec with own and default config; default repos with ForbiddenDelimiters as strings, [], nil, and mixed regexps (with options) and strings; edge cases (empty, quoted, backtick, interpolated, nested, CRLF, ISO-8859-1, non-ASCII and non-word delimiters). A non-array ForbiddenDelimiters or an invalid regexp goes to the bridge (upstream raises)",
};

const MSG: &str = "Use meaningful heredoc delimiters.";

/// `Heredoc::OPENING_DELIMITER`.
static OPENING_DELIMITER: crate::config::regex::Lazy =
    crate::config::regex::Lazy::new(r#"(<<[~-]?)['"`]?([^'"`]+)['"`]?"#);

pub struct HeredocDelimiterNaming;

pub struct Cfg {
    forbidden: Vec<Arc<Regexp>>,
}

impl super::NativeCop for HeredocDelimiterNaming {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let values = match cop_config.get("ForbiddenDelimiters") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => Vec::new(),
            Some(Value::Array(a)) => a.iter().cloned().collect(),
            Some(v) => return Err(format!("unsupported ForbiddenDelimiters {}", v.inspect())),
        };
        let mut forbidden = vec![];
        for v in values {
            let r = match v {
                Value::Regexp(r) => r,
                Value::Str(s) => Arc::new(Regexp::new(s, 0)),
                other => {
                    return Err(format!(
                        "unsupported ForbiddenDelimiters entry {}",
                        other.inspect()
                    ));
                }
            };
            if r.compiled().is_none() {
                return Err(format!("invalid ForbiddenDelimiters entry {}", r.source));
            }
            forbidden.push(r);
        }
        Ok(Box::new(Cfg { forbidden }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            raw: &file.source.raw,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::StringNode,
            super::nodes::Kind::InterpolatedStringNode,
            super::nodes::Kind::XStringNode,
            super::nodes::Kind::InterpolatedXStringNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    raw: &'a [u8],
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// `on_heredoc`, for a node with these locations; `empty` is
    /// `node.children.empty?`.
    fn on_string(
        &mut self,
        opening: Option<Location<'_>>,
        closing: Option<Location<'_>>,
        empty: bool,
    ) {
        let Some(opening) = opening.filter(|o| o.as_slice().starts_with(b"<<")) else {
            return;
        };
        if self.meaningful_delimiters(opening.as_slice()) {
            return;
        }
        let (begin, end) = if empty {
            (opening.start() as usize, opening.end() as usize)
        } else {
            let Some(closing) = closing else { return };
            let start = closing.start() as usize;
            let mut end = closing.end() as usize;
            let raw = self.raw;
            if end > start && raw[end - 1] == b'\n' {
                end -= 1;
                if end > start && raw[end - 1] == b'\r' {
                    end -= 1;
                }
            }
            (start, end)
        };
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    fn meaningful_delimiters(&self, source: &[u8]) -> bool {
        let source = String::from_utf8_lossy(source);
        // `delimiter_string`: '' without a match.
        let delimiters = OPENING_DELIMITER
            .get()
            .captures(&source)
            .and_then(|c| c.at(2).map(str::to_string))
            .unwrap_or_default();
        // `/\w/` is ASCII.
        if !delimiters
            .bytes()
            .any(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return false;
        }
        !self.cfg.forbidden.iter().any(|r| r.is_match(&delimiters))
    }
}

impl Walker<'_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_string_node() {
            let node = &node;
            let empty = node.content_loc().start() == node.content_loc().end();
            self.on_string(node.opening_loc(), node.closing_loc(), empty);
        } else if let Some(node) = node.as_interpolated_string_node() {
            let node = &node;
            let empty = node.parts().iter().next().is_none();
            self.on_string(node.opening_loc(), node.closing_loc(), empty);
        } else if let Some(node) = node.as_x_string_node() {
            let node = &node;
            let empty = node.content_loc().start() == node.content_loc().end();
            self.on_string(Some(node.opening_loc()), Some(node.closing_loc()), empty);
        } else if let Some(node) = node.as_interpolated_x_string_node() {
            let node = &node;
            let empty = node.parts().iter().next().is_none();
            self.on_string(Some(node.opening_loc()), Some(node.closing_loc()), empty);
        }
    }
}
