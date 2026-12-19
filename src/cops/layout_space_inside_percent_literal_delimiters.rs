//! `Layout/SpaceInsidePercentLiteralDelimiters`, matched directly on Prism's
//! AST.
//!
//! Upstream (rubocop 1.92.3) checks every `array` whose `loc.begin` is `%i(`,
//! `%I(`, `%w(` or `%W(` (any delimiter) and every `xstr` whose `loc.begin`
//! is `%x(` (`PercentLiteral#process`). The body between the delimiters is
//! an offense when it is non-empty and only whitespace
//! (`add_offenses_for_blank_spaces`), and, for a single-line literal, its
//! leading spaces and its trailing spaces not escaped by a backslash are
//! offenses (`add_offenses_for_unnecessary_spaces`). Each is corrected by
//! removing its range.
//!
//! In Prism the arrays are the `ArrayNode`s with a `%` opening and the
//! xstrs are `XStringNode`/`InterpolatedXStringNode` with a `%x` opening
//! (a backtick xstr is not a percent literal). No tokens: the cop only uses
//! node locations and the source.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, InterpolatedXStringNode, Location, XStringNode};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/SpaceInsidePercentLiteralDelimiters";

const MSG: &str = "Do not use spaces inside percent literal delimiters.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpaceInsidePercentLiteralDelimiters),
    notes: "0 diffs incl. -a/-A: spec corpus (180 offenses), 5 repos default config, 2 config variants on 3 repos (625), edge cases (CRLF, BOM, Shift_JIS, binary, NUL/VT/FF, tabs, heredoc, pattern, numbered/it blocks)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SpaceInsidePercentLiteralDelimiters;

struct Settings;

impl super::NativeCop for SpaceInsidePercentLiteralDelimiters {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::ArrayNode,
            Kind::XStringNode,
            Kind::InterpolatedXStringNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_array_node() {
                v.visit_array_node(&n);
            } else if let Some(n) = node.as_x_string_node() {
                v.visit_x_string_node(&n);
            } else if let Some(n) = node.as_interpolated_x_string_node() {
                v.visit_interpolated_x_string_node(&n);
            }
        }
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

/// Ruby's `String#strip` whitespace: NUL, `\t`, `\n`, `\v`, `\f`, `\r`,
/// space.
fn strip_space(c: char) -> bool {
    matches!(c, '\0' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' ')
}

impl Checker<'_> {
    /// `PercentLiteral#process`: `open` is `loc.begin` (`%w(`), `close`
    /// `loc.end`, `expression` the node's whole range; `types` are the
    /// accepted `PercentLiteral#type`s (`loc.begin.source[0..-2]`).
    fn process(
        &mut self,
        expression: Location<'_>,
        open: Location<'_>,
        close: Location<'_>,
        types: &[&[u8]],
    ) {
        let begin = open.as_slice();
        // `percent_literal?`, then `types.include?(type(node))`.
        if !begin.starts_with(b"%") || !types.contains(&&begin[..begin.len() - 1]) {
            return;
        }
        self.on_percent_literal(expression, open.end() as usize, close.start() as usize);
    }

    /// `on_percent_literal`, on the body `begin..end` (`body_range` and
    /// `contents_range`, both between `loc.begin` and `loc.end`).
    fn on_percent_literal(&mut self, expression: Location<'_>, begin: usize, end: usize) {
        // Upstream matches on the decoded source (`Range#source`); the
        // spaces and backslashes it looks for are single bytes at the same
        // place in the raw source, but in a multi-byte encoding a raw
        // trailing byte can look like a backslash.
        let source = self.source;
        let text = source.text(begin, end);

        // add_offenses_for_blank_spaces: `range.source.empty? ||
        // !range.source.strip.empty?` returns.
        if !text.is_empty() && text.chars().all(strip_space) {
            self.add_offense(begin, end);
        }

        // add_offenses_for_unnecessary_spaces: `node.single_line?`.
        let first_line = super::util::line0(source, expression.start() as usize);
        let last_line = super::util::line0(source, expression.end() as usize);
        if first_line != last_line {
            return;
        }
        // regex_matches: BEGIN_REGEX `/\A( +)/`.
        let lead = text.bytes().take_while(|&b| b == b' ').count();
        if lead > 0 {
            self.add_offense(begin, begin + lead);
        }
        // END_REGEX `/(?<!\\)( +)\z/`: the trailing run of spaces, less its
        // first space when a backslash escapes it.
        let bytes = text.as_bytes();
        let mut trail = bytes.iter().rev().take_while(|&&b| b == b' ').count();
        if trail > 0 && trail < bytes.len() && bytes[bytes.len() - trail - 1] == b'\\' {
            trail -= 1;
        }
        if trail > 0 {
            self.add_offense(end - trail, end);
        }
    }

    /// `add_offense(range) { |corrector| corrector.remove(range) }`.
    fn add_offense(&mut self, begin: usize, end: usize) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: vec![],
                replacement_json: None,
            }],
            ..Offense::default()
        });
    }
}

impl<'pr> Checker<'_> {
    /// `on_array`: `process(node, '%i', '%I', '%w', '%W')`.
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        if let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc()) {
            self.process(node.location(), open, close, &[b"%i", b"%I", b"%w", b"%W"]);
        }
    }

    /// `on_xstr`: `process(node, '%x')`.
    fn visit_x_string_node(&mut self, node: &XStringNode<'pr>) {
        self.process(
            node.location(),
            node.opening_loc(),
            node.closing_loc(),
            &[b"%x"],
        );
    }

    /// `on_xstr` for an xstr with interpolation.
    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.process(
            node.location(),
            node.opening_loc(),
            node.closing_loc(),
            &[b"%x"],
        );
    }
}
