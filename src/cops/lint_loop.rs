//! `Lint/Loop`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the keyword of every `while_post` and
//! `until_post` node (`begin ... end while cond`) and corrects it into
//! `loop do ... break unless/if cond end`. Parser-vs-Prism mapping:
//!
//! * Parser's `while_post`/`until_post` = a Prism WhileNode/UntilNode with
//!   the `begin_modifier` flag. Prism sets it exactly when the modified
//!   statement is a bare `begin ... end` (a BeginNode with a `begin`
//!   keyword, `rescue`/`ensure` clauses included). `x = begin ... end while
//!   c`, `(begin ... end) while c` and `begin ... end.foo while c` are plain
//!   `while` in both parsers.
//! * `node.body` = the `kwbegin` = the flagged node's single statement, a
//!   BeginNode: `body.loc.begin`/`body.loc.end` = its `begin_keyword_loc` /
//!   `end_keyword_loc`, and `body.single_line?` compares the lines of its
//!   location (which runs from `begin` to `end`).
//! * `node.loc.keyword` = `while_keyword_loc`/`until_keyword_loc`;
//!   `node.condition` = `predicate` (a parenthesized condition is a ParenthesesNode in Prism and a `begin`
//!   in Parser, with the same source; a heredoc's body is outside both);
//!   `node.source_range.end` = the end of the flagged node's location (the
//!   condition's end).
//! * `indent(node)` = the character column of the node's start (the
//!   `begin` keyword).
//!
//! The correction is a corrector (it inserts): `replace(begin, 'loop do')`,
//! `remove(end.end..node.end)`, then `replace(space_before_end, break)` for
//! a single-line body or `insert_before(end, break)` otherwise.
//! `configured_indentation_width` (only read for a single-line body) is the
//! cop's `IndentationWidth`, else `Layout/IndentationWidth: Width`, else 2;
//! a value other than a non-negative integer goes to the bridge.

use super::nodes::Kind;
use super::util::{column, line0, offense};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, UntilNode, WhileNode};

pub const COP_NAME: &str = "Lint/Loop";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Loop),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), \
            `IndentationWidth`/`Layout/IndentationWidth: Width` variants; \
            difftest -a/-A (repos) and -A (specs). A non-integer or negative \
            width goes to the bridge.",
};

const MSG: &str = "Use `Kernel#loop` with `break` rather than `begin/end/until`(or `while`).";

pub struct Loop;

struct Cfg {
    width: usize,
}

/// A non-negative integer setting; `None` for unset/`nil`/`false` (Ruby's
/// `||` falls through).
fn width_param(v: Option<&Value>) -> Result<Option<usize>, String> {
    match v {
        None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
        Some(Value::Int(i)) if *i >= 0 => Ok(Some(*i as usize)),
        Some(other) => Err(format!("unsupported IndentationWidth {}", other.to_s())),
    }
}

impl super::NativeCop for Loop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let width = match width_param(cop_config.get("IndentationWidth"))? {
            Some(w) => w,
            None => {
                let iw = config.for_cop("Layout/IndentationWidth");
                width_param(iw.and_then(|c| c.get("Width")))?.unwrap_or(2)
            }
        };
        Ok(Box::new(Cfg { width }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            width: self.width,
            out: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::WhileNode, Kind::UntilNode]) {
            let n = nodes.node(id);
            if let Some(n) = n.as_while_node() {
                w.check_while(&n);
            } else if let Some(n) = n.as_until_node() {
                w.check_until(&n);
            }
        }
        w.out
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    width: usize,
    out: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

impl Walker<'_, '_> {
    fn register_offense(
        &mut self,
        is_while: bool,
        node_loc: Location<'_>,
        keyword: Location<'_>,
        predicate: Node<'_>,
        statements: Option<ruby_prism::StatementsNode<'_>>,
    ) {
        let Some(body) = statements
            .and_then(|s| s.body().iter().next())
            .and_then(|n| n.as_begin_node())
        else {
            return;
        };
        let (Some(begin_kw), Some(end_kw)) = (body.begin_keyword_loc(), body.end_keyword_loc())
        else {
            return;
        };
        let src = self.file.source;
        let raw = &src.raw;
        let (kb, ke) = range(&keyword);
        if self.out.iter().any(|o| o.begin == kb && o.end == ke) {
            return;
        }
        let (bb, be) = range(&begin_kw);
        let (eb, ee) = range(&end_kw);
        let node_start = node_loc.start() as usize;
        let node_end = node_loc.end() as usize;
        let body_loc = body.location();
        let single_line =
            line0(src, body_loc.start() as usize) == line0(src, body_loc.end() as usize);

        // build_break_line
        let keyword_text = if is_while { "unless" } else { "if" };
        let (pb, pe) = range(&predicate.location());
        let indent = " ".repeat(column(src, node_start));
        let mut break_line = format!("break {keyword_text} {}\n{indent}", src.text(pb, pe));
        if single_line {
            break_line = format!(
                "\n{}{break_line}",
                " ".repeat(column(src, node_start) + self.width)
            );
        }

        let mut c = Corrector::new(raw.len());
        let ok = (|| {
            c.replace(bb, be, "loop do")?;
            c.remove(ee, node_end)?;
            if single_line {
                // space_before_end: the spaces and tabs left of `end`.
                let mut start = eb;
                while start > 0 && matches!(raw[start - 1], b' ' | b'\t') {
                    start -= 1;
                }
                c.replace(start, eb, break_line.into_bytes())
            } else {
                c.insert_before(eb, ee, break_line.into_bytes())
            }
        })()
        .is_ok();
        let mut o = offense(COP_NAME, Severity::Warning, MSG.to_string(), kb, ke, None);
        if ok {
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.out.push(o);
    }
}

impl Walker<'_, '_> {
    fn check_while(&mut self, node: &WhileNode<'_>) {
        if node.is_begin_modifier() {
            self.register_offense(
                true,
                node.location(),
                node.while_keyword_loc(),
                node.predicate(),
                node.statements(),
            );
        }
    }

    fn check_until(&mut self, node: &UntilNode<'_>) {
        if node.is_begin_modifier() {
            self.register_offense(
                false,
                node.location(),
                node.until_keyword_loc(),
                node.predicate(),
                node.statements(),
            );
        }
    }
}
