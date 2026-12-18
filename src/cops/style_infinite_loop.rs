//! `Style/InfiniteLoop`, matched directly on Prism's AST, joined with the
//! shared `VariableForce` port (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) flags `while`/`while_post` loops whose
//! condition is a `truthy_literal?` and `until`/`until_post` loops whose
//! condition is a `falsey_literal?`, at the loop keyword, unless some
//! local variable of the file is assigned inside the loop, not assigned
//! before it and referenced after it. The variables are every
//! `VariableForce` scope's table as it is left (`after_leaving_scope`,
//! `scope.variables.values`, so an argument redeclared in the same scope
//! only counts once, as its last declaration); the force runs before the
//! cop's walk. Those checks are positional only: an assignment's node is
//! its `lvasgn` (the whole `a = 1`; only the name of `a += 1`, of a
//! multiple-assignment, `for` or `rescue => a` target) or the whole
//! `match_with_lvasgn`, and a reference's node is an `lvar`, a whole
//! operator assignment, a `binding` send or a `zsuper`. All of that, and
//! which scope each name resolves in, is the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST (see `mixins/variable_force.rs`);
//! this file only reads `tree.range` of those nodes.
//!
//! The loops themselves are found on Prism's AST: `WhileNode`/`UntilNode`
//! (`begin_modifier` = `while_post`/`until_post`, no `end` keyword =
//! modifier form). Prism, like Parser, turns a range or regexp condition
//! into a flip-flop or `match_current_line`, so those are not literals;
//! `__FILE__` is a `str` and `__LINE__` an `int` in Parser, `__ENCODING__`
//! a `const`. A spaced sign before a numeric literal (`while - 1`) is one
//! `int`/`float`/`rational`/`complex` under parser_whitequark
//! (`util::parser_eq::signed_numeric`) but a `send` under parser_prism.
//!
//! The correction makes upstream's `replace`/`remove` calls: `begin` becomes
//! `loop do` and the condition after `end` goes for a post-condition loop; a
//! modifier loop becomes `loop { body }` on one line or a `loop do` block
//! indented with `Alignment#indentation` otherwise (`IndentationWidth` of
//! the cop, else `Layout/IndentationWidth`'s `Width`, else 2); otherwise the
//! keyword through `do` or the condition becomes `loop do`.
//!
//! Upstream's joined cops share one VariableForce, so
//! `Lint/UselessAssignment`'s hook error (`for (a, b), c in x`) stops it
//! for this cop too (`VariableForce::run_joined`): the variables are those
//! of the scopes left before it, and when none was, `@variables` is nil and
//! every loop `while_or_until` runs for raises `NoMethodError`, reproduced
//! as a cop error at the loop.

use super::mixins::variable_force::{Hooks, ScopeId, Tree, VarId, VariableForce};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, StatementsNode};

pub const COP_NAME: &str = "Style/InfiniteLoop";

const MSG: &str = "Use `Kernel#loop` for infinite loops.";

pub const COP: super::Cop = super::Cop {
    native: Some(&InfiniteLoop),
    status: super::Status::Verified,
    notes: "Joins the shared VariableForce (after_leaving_scope), stopping with it on Lint/UselessAssignment's HookError (and raising upstream's NoMethodError when no scope was left). 0 diffs: spec corpus, real-world corpus (src + default, and with the cop's IndentationWidth), 66 gem/stdlib files with infinite loops at Ruby 2.7 and 3.4, adversarial files (scopes, branches, nested loops/blocks/defs, binding, zsuper, op-assign, masgn, rescue, for, named captures, pattern matching, numbered/it blocks, spaced signed numerics, CRLF, Shift_JIS) at 2.7 and 3.4; -a/-A difftests, -A with Layout/IndentationWidth 4 and IndentationWidth 3, -a with SafeAutoCorrect. Modifier correction in `# encoding: binary` files copies the body with buffer_bytes (raw bytes kept, as upstream); upstream's JSON formatter crashes on such non-UTF-8 replacements (#181 area)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct InfiniteLoop;

struct Configured {
    /// `Alignment#configured_indentation_width`.
    width: usize,
    /// `safe_autocorrect?` (`Offense#correction_safe`).
    safe: bool,
}

impl super::NativeCop for InfiniteLoop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            width: configured_indentation_width(cop_config, config)?,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
/// Anything but a non-negative integer (which upstream's `' ' * width`
/// would truncate or raise on) goes to the bridge.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<usize, String> {
    use crate::config::Value;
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
            Value::Int(i) if *i >= 0 => return Ok(*i as usize),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let fold = file.config.parser_engine() != "parser_prism";
        let mut offenses = check(
            file.source,
            file.nodes(),
            || Tree::for_file(file),
            self,
            fold,
            Some(file),
        );
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Finds the loops, then (only if there are any) runs the force over
/// `tree` and drops the loops a variable keeps.
fn check<'pr>(
    source: &SourceFile,
    nodes: &super::nodes::NodeIndex<'pr>,
    tree: impl FnOnce() -> Tree<'pr>,
    cfg: &Configured,
    fold_signed_numeric: bool,
    file: Option<&super::FileContext<'_>>,
) -> Vec<Offense> {
    let mut finder = LoopFinder {
        source,
        cfg,
        fold_signed_numeric,
        loops: Vec::new(),
    };
    for id in nodes.ids_of_any(&[super::nodes::Kind::WhileNode, super::nodes::Kind::UntilNode]) {
        finder.on_node(nodes.node(id));
    }
    if finder.loops.is_empty() {
        return Vec::new();
    }
    let tree = tree();
    let mut collector = Collector {
        variables: Vec::new(),
        leaves: 0,
    };
    let vf = match file {
        Some(file) => VariableForce::run_joined(&tree, &mut collector, COP_NAME, file),
        None => VariableForce::run(&tree, &mut collector),
    };
    if collector.leaves == 0
        && let Some(file) = file
    {
        // The shared force stopped (`Lint/UselessAssignment`'s HookError)
        // before this cop left any scope: `@variables` is still nil, and
        // `while_or_until` raises at every loop it is called for.
        for lp in finder.loops {
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(super::util::line0(source, lp.begin) as u64 + 1),
                column: Some(super::util::column(source, lp.begin) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `any?' for nil".into(),
            });
        }
        return Vec::new();
    }
    let asgn = |a: &usize| tree.range(vf.assignments[*a].node);
    finder
        .loops
        .into_iter()
        .filter(|lp| {
            // `assigned_inside_loop? && !assigned_before_loop? &&
            // referenced_after_loop?`
            !collector.variables.iter().any(|&v| {
                let var = &vf.variables[v];
                var.assignments
                    .iter()
                    .map(asgn)
                    .any(|(b, e)| b >= lp.begin && e <= lp.end)
                    && !var.assignments.iter().map(asgn).any(|(_, e)| e < lp.begin)
                    && var.references.iter().any(|r| tree.range(r.node).0 > lp.end)
            })
        })
        .map(|lp| Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: lp.kw.0,
            end: lp.kw.1,
            correctable: true,
            edits: lp.edits,
            ..Default::default()
        })
        .collect()
}

/// A loop upstream reports unless a variable keeps it.
struct Loop {
    begin: usize,
    end: usize,
    kw: (usize, usize),
    edits: Vec<Edit>,
}

/// The parts of a `WhileNode`/`UntilNode` the cop looks at.
struct LoopParts<'pr> {
    node: (usize, usize),
    kw: (usize, usize),
    do_kw: Option<(usize, usize)>,
    end_kw: Option<(usize, usize)>,
    predicate: Node<'pr>,
    statements: Option<StatementsNode<'pr>>,
    post: bool,
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// `truthy_literal?`: `str dstr xstr int float sym dsym array hash regexp
/// true irange erange complex rational regopt`.
fn truthy_literal(node: &Node<'_>, fold_signed_numeric: bool) -> bool {
    if fold_signed_numeric
        && let Some(call) = node.as_call_node()
        && super::util::signed_numeric(&call).is_some()
    {
        return true;
    }
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::SourceFileNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::SourceLineNode { .. }
            | Node::FloatNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::RangeNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::RationalNode { .. }
    )
}

/// `falsey_literal?`: `false nil`.
fn falsey_literal(node: &Node<'_>) -> bool {
    matches!(node, Node::FalseNode { .. } | Node::NilNode { .. })
}

struct LoopFinder<'a> {
    source: &'a SourceFile,
    cfg: &'a Configured,
    /// parser_whitequark: `- 1` is a numeric literal.
    fold_signed_numeric: bool,
    loops: Vec<Loop>,
}

impl LoopFinder<'_> {
    fn found(&mut self, lp: LoopParts<'_>) {
        let edits = self.autocorrect(&lp);
        self.loops.push(Loop {
            begin: lp.node.0,
            end: lp.node.1,
            kw: lp.kw,
            edits,
        });
    }

    fn autocorrect(&self, lp: &LoopParts<'_>) -> Vec<Edit> {
        let edit = |begin: usize, end: usize, text: Vec<u8>| Edit {
            begin,
            end,
            replacement: text,
            replacement_json: None,
        };
        let body = lp.statements.as_ref().and_then(|s| s.body().iter().next());
        if lp.post {
            // `replace_begin_end_with_modifier`.
            let Some(Node::BeginNode { .. }) = body else {
                return Vec::new();
            };
            let begin = body.unwrap();
            let begin = begin.as_begin_node().unwrap();
            let (Some(b), Some(e)) = (begin.begin_keyword_loc(), begin.end_keyword_loc()) else {
                return Vec::new();
            };
            let b = range(&b);
            let e = range(&e);
            vec![
                edit(b.0, b.1, b"loop do".to_vec()),
                edit(e.1, lp.node.1, Vec::new()),
            ]
        } else if lp.end_kw.is_none() {
            // Modifier form: `modifier_replacement`.
            let Some(body) = body else {
                return Vec::new();
            };
            let src = self.source;
            let (bb, be) = range(&body.location());
            // `body.source` as the buffer holds it: UTF-8 (transcoded from
            // the magic comment's encoding), raw bytes for a binary source,
            // CRLF as LF.
            let mut body_src = Vec::new();
            src.buffer_bytes(bb, be, &mut body_src);
            let idx = src.line_index();
            let text = if idx.line_of(lp.node.0) == idx.line_of(lp.node.1) {
                [b"loop { ".as_slice(), &body_src, b" }"].concat()
            } else {
                let line = src.line_text(idx.line_of(bb));
                let leading: String = line
                    .chars()
                    .take_while(|&c| c.is_ascii() && super::util::is_space(c as u8))
                    .collect();
                let indent = " ".repeat(super::util::column(src, lp.node.0) + self.cfg.width);
                // `body.source.gsub(/^/, indent)`: before every line but an
                // empty one after a final newline.
                let mut indented = Vec::with_capacity(body_src.len() + indent.len());
                let mut at_line_start = true;
                for &c in &body_src {
                    if at_line_start {
                        indented.extend_from_slice(indent.as_bytes());
                    }
                    indented.push(c);
                    at_line_start = c == b'\n';
                }
                if body_src.is_empty() {
                    indented.extend_from_slice(indent.as_bytes());
                }
                let sep = format!("\n{leading}");
                [b"loop do".as_slice(), &indented, b"end"].join(sep.as_bytes())
            };
            vec![edit(lp.node.0, lp.node.1, text)]
        } else {
            // `non_modifier_range`.
            let end = match lp.do_kw {
                Some((_, e)) => e,
                None => lp.predicate.location().end() as usize,
            };
            vec![edit(lp.kw.0, end, "loop do".into())]
        }
    }
}

impl LoopFinder<'_> {
    fn on_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_while_node() {
            let node = &node;
            if truthy_literal(&node.predicate(), self.fold_signed_numeric) {
                self.found(LoopParts {
                    node: range(&node.location()),
                    kw: range(&node.while_keyword_loc()),
                    do_kw: node.do_keyword_loc().map(|l| range(&l)),
                    end_kw: node.end_keyword_loc().map(|l| range(&l)),
                    predicate: node.predicate(),
                    statements: node.statements(),
                    post: node.is_begin_modifier(),
                });
            }
        } else if let Some(node) = node.as_until_node() {
            let node = &node;
            if falsey_literal(&node.predicate()) {
                self.found(LoopParts {
                    node: range(&node.location()),
                    kw: range(&node.until_keyword_loc()),
                    do_kw: node.do_keyword_loc().map(|l| range(&l)),
                    end_kw: node.end_keyword_loc().map(|l| range(&l)),
                    predicate: node.predicate(),
                    statements: node.statements(),
                    post: node.is_begin_modifier(),
                });
            }
        }
    }
}

/// `after_leaving_scope`: `@variables.concat(scope.variables.values)`.
struct Collector {
    variables: Vec<VarId>,
    /// `after_leaving_scope` calls (none: `@variables` is nil).
    leaves: usize,
}

impl<'pr> Hooks<'pr> for Collector {
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        self.leaves += 1;
        self.variables
            .extend(vf.scopes[scope].variables.iter().copied());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<Offense> {
        run_with(src, true)
    }

    fn run_with(src: &str, fold_signed_numeric: bool) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let cfg = Configured {
            width: 2,
            safe: false,
        };
        let mut offs = check(
            &file,
            &super::super::nodes::NodeIndex::build(&result.node()),
            || Tree::new(&result, src.as_bytes(), false),
            &cfg,
            fold_signed_numeric,
            None,
        );
        crate::offense::sort(&mut offs);
        offs
    }

    fn corrected(src: &str) -> String {
        let mut out = src.as_bytes().to_vec();
        let mut edits: Vec<Edit> = run(src).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.splice(e.begin..e.end, e.replacement);
        }
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn literals() {
        assert_eq!(run("while true; x; end\n").len(), 1);
        assert_eq!(run("while 1; x; end\n").len(), 1);
        assert_eq!(run("while __FILE__; x; end\n").len(), 1);
        assert_eq!(run("until nil; x; end\n").len(), 1);
        assert_eq!(run("while (true); x; end\n").len(), 0);
        assert_eq!(run("while 1..2; x; end\n").len(), 0);
        assert_eq!(run("while /a/; x; end\n").len(), 0);
        assert_eq!(run("until true; x; end\n").len(), 0);
        assert_eq!(run("while - 1; x; end\n").len(), 1);
        assert_eq!(run_with("while - 1; x; end\n", false).len(), 0);
        assert_eq!(run_with("while -1; x; end\n", false).len(), 1);
    }

    #[test]
    fn spaced_signed_literals_under_whitequark() {
        assert_eq!(run("while + 1.5; x; end\n").len(), 1);
        assert_eq!(run("while - -1; x; end\n").len(), 0);
        assert_eq!(run("while - 1.abs; x; end\n").len(), 0);
    }

    #[test]
    fn variables() {
        assert_eq!(run("while true\n  a = 1\nend\np a\n").len(), 0);
        assert_eq!(run("a = 0\nwhile true\n  a = 1\nend\np a\n").len(), 1);
        assert_eq!(run("while true\n  a = 1\nend\n").len(), 1);
        assert_eq!(
            run("[1].each do\n  while true\n    a = 1\n  end\nend\na = 2\np a\n").len(),
            1
        );
        assert_eq!(
            run("def m(a)\n  while true\n    a = 1\n  end\n  super\nend\n").len(),
            0
        );
        assert_eq!(run("while true\n  a = 1\nend\nbinding\n").len(), 0);
        assert_eq!(run("while true\n  a = 1\nend\nbinding(1)\n").len(), 1);
    }

    #[test]
    fn corrections() {
        assert_eq!(
            corrected("while true do\n  x\nend\n"),
            "loop do\n  x\nend\n"
        );
        assert_eq!(corrected("x while true\n"), "loop { x }\n");
        assert_eq!(
            corrected("begin\n  x\nend until false\n"),
            "loop do\n  x\nend\n"
        );
        assert_eq!(
            corrected("  foo(\n    1\n  ) while true\n"),
            "  loop do\n      foo(\n        1\n      )\n  end\n"
        );
    }
}
