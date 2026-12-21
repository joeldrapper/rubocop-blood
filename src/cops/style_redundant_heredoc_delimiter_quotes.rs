//! `Style/RedundantHeredocDelimiterQuotes`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, `Heredoc` mixin) runs `on_heredoc` for every
//! `str`/`dstr`/`xstr` with a heredoc map. It reports the opener
//! (`loc.expression`, e.g. `<<~'EOS'`) unless
//! `need_heredoc_delimiter_quotes?`:
//!
//! * the opener with the characters of `heredoc_type` deleted
//!   (`String#delete`, a character set) does not start with `'` or `"`
//!   (an unquoted or backtick heredoc, so every `xstr`);
//! * `loc.heredoc_end.source.strip` matches `/\W/` (Ruby's `\w` is ASCII
//!   only, so any non-ASCII byte counts);
//! * the delimiter is single-quoted and `loc.heredoc_body` matches
//!   `/#(\{|@|\$)|\\/`.
//!
//! When the terminator is all ASCII word characters, the opener is
//! `<<[~-]?` + quote + that word + quote, so `OPENING_DELIMITER` matches at
//! its start and the replacement (and message) is the opener's `<<[~-]?`
//! followed by the word. The correction is a plain `replace` of the opener.
//!
//! Parser-vs-Prism mapping (as in `naming_heredoc_delimiter_case.rs`): a
//! heredoc is a StringNode or InterpolatedStringNode whose `opening_loc`
//! starts with `<<`; `loc.heredoc_end` is `closing_loc` without its line
//! break; `loc.heredoc_body` runs from the start of the line of the first
//! part (or `content_loc`) to the start of `closing_loc`. The body is
//! searched in its re-encoded (buffer) text, so a Shift_JIS trail byte `0x5C`
//! is not a backslash.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Style/RedundantHeredocDelimiterQuotes";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantHeredocDelimiterQuotes),
    notes: "0 diffs: spec corpus, copdiff default/src repos (90 offenses), repo difftest, full spec suite (67), autocorrect -a/-A on repos and mini spec corpus; edge cases (CRLF, Shift_JIS, binary, nested, adjacent heredocs)",
};

pub struct RedundantHeredocDelimiterQuotes;

impl super::NativeCop for RedundantHeredocDelimiterQuotes {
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

struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !file.source.raw.windows(2).any(|w| w == b"<<") {
            return vec![];
        }
        let mut w = Walker {
            src: file.source,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::StringNode, Kind::InterpolatedStringNode]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a SourceFile,
    offenses: Vec<Offense>,
}

/// Ruby's `String#strip`: `\0` and whitespace off both ends.
fn ruby_strip(s: &str) -> &str {
    s.trim_matches(|c: char| matches!(c, '\0' | ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
}

/// `STRING_INTERPOLATION_OR_ESCAPED_CHARACTER_PATTERN`: `/#(\{|@|\$)|\\/`.
fn interpolation_or_escape(body: &str) -> bool {
    let b = body.as_bytes();
    b.contains(&b'\\')
        || b.windows(2)
            .any(|w| w[0] == b'#' && matches!(w[1], b'{' | b'@' | b'$'))
}

impl Walker<'_> {
    fn on_heredoc(&mut self, opening: Location<'_>, closing: Option<Location<'_>>, first: usize) {
        let open = opening.as_slice();
        // `heredoc_type`: `<<` plus an optional `~`/`-`.
        let type_len = if matches!(open.get(2), Some(b'~' | b'-')) {
            3
        } else {
            2
        };
        let quote = match open.get(type_len) {
            Some(q @ (b'\'' | b'"')) => *q,
            _ => return,
        };
        let Some(closing) = closing else { return };
        let raw = &self.src.raw;
        let end_begin = closing.start() as usize;
        let mut end_end = closing.end() as usize;
        if end_end > end_begin && raw[end_end - 1] == b'\n' {
            end_end -= 1;
            if end_end > end_begin && raw[end_end - 1] == b'\r' {
                end_end -= 1;
            }
        }
        let end_source = self.src.text(end_begin, end_end);
        let delimiter = ruby_strip(&end_source);
        if !delimiter
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_')
        {
            return;
        }
        if quote == b'\'' {
            let body_begin = super::util::line_start_of(self.src, first.min(end_begin));
            if interpolation_or_escape(&self.src.text(body_begin, end_begin)) {
                return;
            }
        }
        // `delimiter_string`: the opener's word between the quotes.
        let word = &open[type_len + 1..open.len().saturating_sub(1).max(type_len + 1)];
        let mut replacement = open[..type_len].to_vec();
        replacement.extend_from_slice(word);
        let replacement = String::from_utf8_lossy(&replacement).into_owned();
        let message =
            format!("Remove the redundant heredoc delimiter quotes, use `{replacement}` instead.");
        let (begin, end) = (opening.start() as usize, opening.end() as usize);
        let edits = vec![Edit {
            begin,
            end,
            replacement: replacement.into_bytes(),
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        ));
    }
}

fn heredoc_opening(opening: Option<Location<'_>>) -> Option<Location<'_>> {
    opening.filter(|o| o.as_slice().starts_with(b"<<"))
}

/// Where the first of `parts` starts (the closing's start when there are
/// none, i.e. an empty body).
fn first_part_start(parts: ruby_prism::NodeList<'_>, closing: &Option<Location<'_>>) -> usize {
    parts
        .iter()
        .next()
        .map(|p: Node<'_>| p.location().start() as usize)
        .or_else(|| closing.as_ref().map(|c| c.start() as usize))
        .unwrap_or(0)
}

impl Walker<'_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'_>) {
        if let Some(node) = n.as_string_node() {
            if let Some(opening) = heredoc_opening(node.opening_loc()) {
                self.on_heredoc(
                    opening,
                    node.closing_loc(),
                    node.content_loc().start() as usize,
                );
            }
        } else if let Some(node) = n.as_interpolated_string_node()
            && let Some(opening) = heredoc_opening(node.opening_loc())
        {
            let closing = node.closing_loc();
            let first = first_part_start(node.parts(), &closing);
            self.on_heredoc(opening, closing, first);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::interpolation_or_escape;

    #[test]
    fn pattern() {
        assert!(interpolation_or_escape("a #{b}"));
        assert!(interpolation_or_escape("#@a"));
        assert!(interpolation_or_escape("#$a"));
        assert!(interpolation_or_escape("a \\\n"));
        assert!(!interpolation_or_escape("a # b {}"));
    }
}
