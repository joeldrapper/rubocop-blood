//! `Layout/CaseIndentation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the `when`s of every multi-line `case`
//! (Prism `CaseNode`) and the `in`s of every multi-line `case_match`
//! (`CaseMatchNode`): each keyword's column must be the `case` keyword's (or
//! the `end` keyword's) column plus one step under `IndentOneStep`.
//!
//! Under `EnforcedStyle: end` a node is skipped when its `end` shares a line
//! with the `else` keyword or, without `else`, with the last branch's
//! `loc.begin`: Parser's `then` token, which is the `then` keyword or a `;`
//! ending the branch's patterns (a newline gives none). Prism records only
//! the keyword, so the `;` is found in the source after the last pattern.
//!
//! Columns are characters (`Range#column`); the correction replaces the
//! text between the line start and the keyword when it is blank.

use super::nodes::Kind;
use super::util::{column, is_space, line_start_of, line0};
use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node};

pub const COP_NAME: &str = "Layout/CaseIndentation";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Case,
    End,
}

impl Style {
    fn name(self) -> &'static str {
        match self {
            Style::Case => "case",
            Style::End => "end",
        }
    }
}

#[derive(Debug)]
pub struct Config {
    style: Style,
    indent_one_step: bool,
    /// `indentation_width`: 0 unless `IndentOneStep`, then 1 under tabs or
    /// `configured_indentation_width`.
    width: i64,
    /// `Alignment#using_tabs?`.
    using_tabs: bool,
}

pub struct CaseIndentation;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CaseIndentation),
    notes: "0 diffs incl. edits: spec corpus (g01-g13, 34 offenses) and 35 edge configs at Ruby 2.7/3.3/3.4 (Prism), and all 10 corpus variants plain, -a and -A.",
};

impl super::NativeCop for CaseIndentation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "case" => Style::Case,
            Some(Value::Str(s)) if s == "end" => Style::End,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        // `alternative_style` (in the corrector block) needs exactly the two
        // supported styles.
        let mut supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) if a.iter().all(|v| matches!(v, Value::Str(_))) => {
                cop_config.strings("SupportedStyles")
            }
            other => return Err(format!("unsupported SupportedStyles {other:?}")),
        };
        supported.sort();
        if supported != ["case", "end"] {
            return Err(format!("unsupported SupportedStyles {supported:?}"));
        }
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.get("EnforcedStyle"))
            .is_some_and(|v| matches!(v, Value::Str(s) if s == "tabs"));
        let indent_one_step = cop_config.get("IndentOneStep").is_some_and(Value::truthy);
        let width = if !indent_one_step {
            0
        } else if using_tabs {
            1
        } else {
            // `cop_config['IndentationWidth'] ||
            //  config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
            let value = [
                cop_config.get("IndentationWidth"),
                config
                    .for_cop("Layout/IndentationWidth")
                    .and_then(|c| c.get("Width")),
            ]
            .into_iter()
            .flatten()
            .find(|v| v.truthy());
            match value {
                None => 2,
                Some(Value::Int(i)) if *i >= 0 => *i,
                Some(v) => return Err(format!("unsupported indentation width {}", v.to_s())),
            }
        };
        Ok(Box::new(Config {
            style,
            indent_one_step,
            width,
            using_tabs,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CaseNode, Kind::CaseMatchNode]) {
            let n = nodes.node(id);
            if let Some(c) = n.as_case_node() {
                v.check_case_node(&c);
            } else if let Some(c) = n.as_case_match_node() {
                v.check_case_match_node(&c);
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Config,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// One `case`/`case_match` as the checks see it.
struct CaseShape {
    /// The node's start and end.
    start: usize,
    end: usize,
    /// Starts of the `case`, `end` and `else` keywords.
    keyword: usize,
    end_keyword: usize,
    else_keyword: Option<usize>,
    /// The last branch's Parser `loc.begin` start, if any.
    last_begin: Option<usize>,
}

impl Checker<'_, '_> {
    /// The start of the `;` Parser takes as a branch's `then` token: the
    /// first token after the branch's patterns, ending at `after`. A `;`
    /// that follows a backslash line continuation has no location in
    /// Parser (`loc.begin` is nil), so it gives none here either.
    fn semicolon_after(&self, after: usize) -> Option<usize> {
        let src = &self.file.source.raw;
        let mut i = after;
        let mut continued = false;
        while i < src.len() {
            match src[i] {
                b'\r' if src.get(i + 1) == Some(&b'\n') => return None,
                b' ' | b'\t' | 0x0b | 0x0c | b'\r' => i += 1,
                b'\\' if src.get(i + 1) == Some(&b'\n') => {
                    continued = true;
                    i += 2;
                }
                b'\\' if src.get(i + 1) == Some(&b'\r') && src.get(i + 2) == Some(&b'\n') => {
                    continued = true;
                    i += 3;
                }
                // Parser gives a `;` after a line continuation no location.
                b';' if !continued => return Some(i),
                _ => return None,
            }
        }
        None
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.file.source, byte)
    }

    /// `on_case`/`on_case_match`: checks each branch keyword of a case.
    fn check_case(&mut self, shape: &CaseShape, keywords: &[(usize, usize)], branch_type: &str) {
        if self.line(shape.start) == self.line(shape.end) {
            return;
        }
        if self.cfg.style == Style::End {
            let end_line = self.line(shape.end_keyword);
            let last = shape.else_keyword.or(shape.last_begin);
            if last.is_some_and(|b| self.line(b) == end_line) {
                return;
            }
        }
        for &kw in keywords {
            self.check_when(shape, kw, branch_type);
        }
    }

    fn base(&self, shape: &CaseShape) -> usize {
        match self.cfg.style {
            Style::Case => shape.keyword,
            Style::End => shape.end_keyword,
        }
    }

    fn check_when(&mut self, shape: &CaseShape, kw: (usize, usize), branch_type: &str) {
        let src = self.file.source;
        let (kw_start, kw_end) = kw;
        let when_column = column(src, kw_start) as i64;
        let base = self.base(shape);
        let base_column = column(src, base) as i64;
        if when_column == base_column + self.cfg.width {
            return;
        }
        let depth = if self.cfg.indent_one_step {
            "one step more than"
        } else {
            "as deep as"
        };
        let message = format!(
            "Indent `{branch_type}` {depth} `{}`.",
            self.cfg.style.name()
        );
        let line_start = line_start_of(src, kw_start);
        let blank = src.raw[line_start..kw_start]
            .iter()
            .all(|&b| b == 0 || is_space(b));
        let mut edits = vec![];
        if blank
            && let Some(indentation) = self.replacement(base, base_column)
            && !(line_start == kw_start && indentation.is_empty())
        {
            edits.push(Edit {
                begin: line_start,
                end: kw_start,
                replacement: indentation,
                replacement_json: None,
            });
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: kw_start,
            end: kw_end,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }

    /// `replacement(node)` for the base keyword at `base`.
    fn replacement(&self, base: usize, base_column: i64) -> Option<Vec<u8>> {
        if !self.cfg.using_tabs {
            return Some(vec![b' '; (base_column + self.cfg.width) as usize]);
        }
        let src = self.file.source;
        let start = line_start_of(src, base);
        let lead = &src.raw[start..base];
        if !lead.iter().all(|&b| is_space(b)) {
            return None;
        }
        // `source_line[/\A\s*/]`: the base line's leading whitespace, as
        // Parser's buffer holds it.
        let mut out = vec![];
        src.buffer_bytes(start, base, &mut out);
        out.extend(std::iter::repeat_n(b'\t', self.cfg.width as usize));
        Some(out)
    }
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_, '_> {
    fn check_case_node<'pr>(&mut self, node: &ruby_prism::CaseNode<'pr>) {
        let conditions: Vec<Node<'pr>> = node.conditions().iter().collect();
        let whens: Vec<ruby_prism::WhenNode<'pr>> =
            conditions.iter().filter_map(|c| c.as_when_node()).collect();
        let last_begin = whens.last().and_then(|w| match w.then_keyword_loc() {
            Some(t) => Some(t.start() as usize),
            None => w
                .conditions()
                .iter()
                .last()
                .and_then(|c| self.semicolon_after(c.location().end() as usize)),
        });
        let loc = node.location();
        let shape = CaseShape {
            start: loc.start() as usize,
            end: loc.end() as usize,
            keyword: node.case_keyword_loc().start() as usize,
            end_keyword: node.end_keyword_loc().start() as usize,
            else_keyword: node
                .else_clause()
                .map(|e| e.else_keyword_loc().start() as usize),
            last_begin,
        };
        let keywords: Vec<(usize, usize)> =
            whens.iter().map(|w| span(&w.when_keyword_loc())).collect();
        self.check_case(&shape, &keywords, "when");
    }

    fn check_case_match_node<'pr>(&mut self, node: &ruby_prism::CaseMatchNode<'pr>) {
        let conditions: Vec<Node<'pr>> = node.conditions().iter().collect();
        let ins: Vec<ruby_prism::InNode<'pr>> =
            conditions.iter().filter_map(|c| c.as_in_node()).collect();
        let last_begin = ins.last().and_then(|i| match i.then_keyword_loc() {
            Some(t) => Some(t.start() as usize),
            None => self.semicolon_after(i.pattern().location().end() as usize),
        });
        let loc = node.location();
        let shape = CaseShape {
            start: loc.start() as usize,
            end: loc.end() as usize,
            keyword: node.case_keyword_loc().start() as usize,
            end_keyword: node.end_keyword_loc().start() as usize,
            else_keyword: node
                .else_clause()
                .map(|e| e.else_keyword_loc().start() as usize),
            last_begin,
        };
        let keywords: Vec<(usize, usize)> = ins.iter().map(|i| span(&i.in_keyword_loc())).collect();
        self.check_case(&shape, &keywords, "in");
    }
}
