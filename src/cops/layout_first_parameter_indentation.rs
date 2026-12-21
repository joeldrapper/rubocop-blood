//! `Layout/FirstParameterIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `MultilineElementIndentation`,
//! `Alignment`, `AlignmentCorrector`) checks, on every `def`/`defs` whose
//! parameters are parenthesised and not empty, that the first parameter
//! (when not on the `(` line) starts `configured_indentation_width` columns
//! right of the `(` line's first non-blank character (`consistent`) or of
//! the `(` itself (`align_parentheses`). With `align_parentheses`, a
//! definition of two or more parameters is skipped when an enabled
//! `Layout/ParameterAlignment` is `with_fixed_indentation`.
//!
//! Of `MultilineElementIndentation#check_first`, only the
//! `start_of_line`/`left_brace_or_bracket` bases apply: the first
//! parameter's parent is the `args` node, never a hash pair, and no
//! parenthesis is passed. The small parts needed are copied here rather
//! than shared with `Layout/FirstHashElementIndentation`. The correction is
//! `AlignmentCorrector.correct` on the parameter node, made on a corrector
//! call by call.

use super::nodes::{Kind, NodeIndex};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{column, is_space, line_start_of, line0};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, ParseResult};

pub const COP_NAME: &str = "Layout/FirstParameterIndentation";

pub struct FirstParameterIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FirstParameterIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g09, 7 offenses), 5 edge configs (both styles, IndentationWidth, ParameterAlignment fixed on/off, tabs, CRLF; 46 offenses, -a/-A identical) and all 10 corpus variants plain/-a/-A (no offenses there); cargo test and clippy clean",
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Consistent,
    AlignParentheses,
}

#[derive(Debug)]
struct Settings {
    style: Style,
    /// `configured_indentation_width`.
    width: i64,
    /// `enforce_parameter_with_fixed_indentation?`.
    fixed_parameters: bool,
    indentation: Indentation,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(cop_config: &CopConfig, config: &Config) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

fn is_str(v: Option<&Value>, s: &str) -> bool {
    matches!(v, Some(Value::Str(x)) if x == s)
}

impl super::NativeCop for FirstParameterIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "consistent" => Style::Consistent,
            Some(Value::Str(s)) if s == "align_parentheses" => Style::AlignParentheses,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let width = configured_indentation_width(cop_config, config)?;
        // `config.for_enabled_cop('Layout/ParameterAlignment')['EnforcedStyle']`.
        let fixed_parameters = config.cop_enabled_in_config("Layout/ParameterAlignment")
            && is_str(
                config
                    .for_cop("Layout/ParameterAlignment")
                    .and_then(|c| c.get("EnforcedStyle")),
                "with_fixed_indentation",
            );
        let using_tabs = is_str(
            config
                .for_cop("Layout/IndentationStyle")
                .and_then(|c| c.get("EnforcedStyle")),
            "tabs",
        );
        Ok(Box::new(Settings {
            style,
            width,
            fixed_parameters,
            // Tab correction is never asked for, so its width is unused.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check_file(self, file.source, file.parse, file.nodes())
    }
}

fn check_file(
    cfg: &Settings,
    source: &SourceFile,
    parse: &ParseResult<'_>,
    nodes: &NodeIndex<'_>,
) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        source,
        parse,
        strings: None,
        offenses: vec![],
    };
    for (_, node) in nodes.of(Kind::DefNode) {
        v.on_def(&node.as_def_node().unwrap());
    }
    v.offenses
}

struct Checker<'a, 'p> {
    cfg: &'a Settings,
    source: &'a SourceFile,
    parse: &'a ParseResult<'p>,
    /// Built on the first offense.
    strings: Option<StringRanges>,
    offenses: Vec<Offense>,
}

/// The Parser `args` children of a parameter list, in source order.
fn parameters<'pr>(p: &ruby_prism::ParametersNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = p.requireds().iter().collect();
    v.extend(p.optionals().iter());
    v.extend(p.rest());
    v.extend(p.posts().iter());
    v.extend(p.keywords().iter());
    v.extend(p.keyword_rest());
    v.extend(p.block());
    v.sort_by_key(|n| n.location().start());
    v
}

/// `left_brace.source_line =~ /\S/`.
fn start_of_line_column(src: &SourceFile, byte: usize) -> i64 {
    let start = line_start_of(src, byte);
    src.raw[start..]
        .iter()
        .take_while(|&&b| is_space(b))
        .count() as i64
}

impl Checker<'_, '_> {
    /// `on_def`/`on_defs`.
    fn on_def(&mut self, node: &DefNode<'_>) {
        // `node.arguments.empty?` / `node.arguments.loc.begin.nil?`.
        let Some(params) = node.parameters() else {
            return;
        };
        let Some(lparen) = node.lparen_loc() else {
            return;
        };
        let params = parameters(&params);
        let Some(first) = params.first() else {
            return;
        };
        // `autocorrect_incompatible_with_other_cops?`.
        if params.len() >= 2
            && self.cfg.style == Style::AlignParentheses
            && self.cfg.fixed_parameters
        {
            return;
        }
        let left_paren = lparen.start() as usize;
        let (begin, end) = (
            first.location().start() as usize,
            first.location().end() as usize,
        );
        let src = self.source;
        if line0(src, begin) == line0(src, left_paren) {
            return;
        }
        // `check_first(first_elem, left_parenthesis, nil, 0)`.
        let actual = column(src, begin) as i64;
        let (base, description) = match self.cfg.style {
            Style::AlignParentheses => (
                column(src, left_paren) as i64,
                "the position of the opening parenthesis",
            ),
            Style::Consistent => (
                start_of_line_column(src, left_paren),
                "the start of the line where the left parenthesis is",
            ),
        };
        let delta = base + self.cfg.width - actual;
        if delta == 0 {
            return;
        }
        let message = format!(
            "Use {} spaces for indentation in method args, relative to {}.",
            self.cfg.width, description
        );
        let raw = &self.source.raw;
        let parse = self.parse;
        let strings = self
            .strings
            .get_or_insert_with(|| StringRanges::new(raw, parse));
        let ind = self.cfg.indentation;
        let edits = alignment_corrector::correct(raw, strings, begin, end, delta, false, ind);
        let corrector = alignment_corrector::corrector(raw, |c| {
            alignment_corrector::correct_into(c, raw, strings, begin, end, delta, false, ind)
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    type Found = (String, usize, usize, Vec<(usize, usize, Vec<u8>)>);

    fn run(src: &str, style: Style, width: i64, fixed: bool, tabs: bool) -> Vec<Found> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let cfg = Settings {
            style,
            width,
            fixed_parameters: fixed,
            indentation: Indentation {
                using_tabs: tabs,
                width: 2,
            },
        };
        check_file(&cfg, &file, &parse, &NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| {
                assert_eq!(o.correctable, !o.edits.is_empty());
                let edits = o
                    .edits
                    .into_iter()
                    .map(|e| (e.begin, e.end, e.replacement))
                    .collect();
                (o.message, o.begin, o.end, edits)
            })
            .collect()
    }

    const CONSISTENT: &str = "Use 2 spaces for indentation in method args, relative to the start of the line where the left parenthesis is.";

    #[test]
    fn consistent_style() {
        let r = run(
            "  def foo(\na, b)\n  end\n",
            Style::Consistent,
            2,
            false,
            false,
        );
        assert_eq!(
            r,
            vec![(
                CONSISTENT.to_string(),
                11,
                12,
                vec![(11, 11, b"    ".to_vec())]
            )]
        );
        // Over-indented: whitespace is removed.
        let r = run(
            "def foo(\n      *rest)\nend\n",
            Style::Consistent,
            2,
            false,
            false,
        );
        assert_eq!(r[0].1, 15);
        assert_eq!(r[0].3, vec![(11, 15, vec![])]);
        assert!(run("def foo(\n  a)\nend\n", Style::Consistent, 2, false, false).is_empty());
        // Same line as `(`, no parentheses, and empty parentheses are skipped.
        assert!(run("def foo(a,\nb)\nend\n", Style::Consistent, 2, false, false).is_empty());
        assert!(run("def foo a,\nb\nend\n", Style::Consistent, 2, false, false).is_empty());
        assert!(run("def foo(\n)\nend\n", Style::Consistent, 2, false, false).is_empty());
    }

    #[test]
    fn align_parentheses_style() {
        let msg = "Use 4 spaces for indentation in method args, relative to the position of the opening parenthesis.";
        let src = "def self.baz(\n**opts)\nend\n";
        let r = run(src, Style::AlignParentheses, 4, false, false);
        assert_eq!(
            r,
            vec![(msg.to_string(), 14, 20, vec![(14, 14, vec![b' '; 16])])]
        );
        // An enabled `with_fixed_indentation` ParameterAlignment skips two or more parameters.
        assert_eq!(run(src, Style::AlignParentheses, 4, true, false).len(), 1);
        let two = "def baz(\na, b)\nend\n";
        assert!(run(two, Style::AlignParentheses, 2, true, false).is_empty());
        assert_eq!(run(two, Style::Consistent, 2, true, false).len(), 1);
    }

    #[test]
    fn tabs_report_without_correction() {
        let r = run("\tdef t(\n\ta)\n\tend\n", Style::Consistent, 2, false, true);
        assert_eq!(r.len(), 1);
        assert!(r[0].3.is_empty());
    }
}
