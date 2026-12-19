//! `Style/Semicolon`: a port of upstream's cop (rubocop 1.92.3), which works
//! on the token stream (`on_new_investigation`) and on Parser `begin` nodes
//! (`on_begin`), quirks included:
//!
//! * `on_new_investigation` groups `processed_source.tokens` by line (stream
//!   order) and looks at fixed positions in each line's list only: a line
//!   ending in `;`, starting with `;`, `; }` at the end, `{ ;`/`#{ ;` at
//!   positions 1-2, `-> {;` at positions 2-3, `;}` before an interpolation's
//!   end. Its correction removes the `;`; after a `..`/`...` it also wraps the
//!   first range node (preorder) overlapping that token in parentheses, and
//!   after a label it parenthesizes the arguments of the call holding the
//!   first pair whose source ends in `:` (`value_omission?`) overlapping it.
//!   For `return x, a:;` (`break`, `next`) that raises `NoMethodError`
//!   (`Map::Keyword#selector`); `Commissioner` reports it without a
//!   location and the rest of the investigation is skipped.
//! * `on_begin` (unless `AllowAsExpressionSeparator`): every Parser `begin`
//!   with two or more children whose source holds a `;`. In Prism terms a
//!   `StatementsNode` of two or more statements, except the body of a
//!   `begin ... end` without `rescue`/`else`/`ensure` (Parser's `kwbegin`
//!   takes the statements as its own children); its source is the
//!   parentheses or `#{ }` around it, or its first to last statement. Each
//!   line holding the last line of two of its children reports every `;`
//!   token on that line, anywhere in the file, corrected to a line break
//!   unless a heredoc opens on that line before the `;` (then the offense is
//!   uncorrectable).
//! * An offense at a location already reported is dropped
//!   (`current_offense_locations`), so the investigation's correction wins.

use super::nodes::{Id, Kind as NodeKind, NodeIndex};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::tokens::{Kind, Token, Tokens};
use ruby_prism::Node;
use std::collections::{HashMap, HashSet};

pub const COP: super::Cop = super::Cop {
    native: Some(&Semicolon),
    status: super::Status::Verified,
    notes: "0 diffs on main 2026-12-05: spec corpus, default/src repos, full spec suite (445), -a/-A on repos and mini corpus, AllowAsExpressionSeparator both ways, Ruby 2.7/3.1/3.4, parser_prism, CRLF/Shift_JIS/binary/heredoc/`&.`/numbered-/it-block edge files; reproduces the `return x, a:;` NoMethodError.",
};

pub const COP_NAME: &str = "Style/Semicolon";
const MSG: &str = "Do not use semicolons to terminate expressions.";

pub struct Semicolon;

struct Configured {
    allow_as_expression_separator: bool,
}

impl super::NativeCop for Semicolon {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            allow_as_expression_separator: cop_config
                .get("AllowAsExpressionSeparator")
                .is_some_and(|v| v.truthy()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        if !raw.contains(&b';') {
            return vec![];
        }
        let root = file.parse.node();
        let ast = Ast::build(file.nodes());
        let tokens = file.tokens();
        let mut cx = Cx {
            file,
            tokens,
            ast: &ast,
            seen: HashSet::new(),
            offenses: vec![],
        };
        // `processed_source.blank?`: no AST (nothing but comments).
        let blank = root
            .as_program_node()
            .is_some_and(|p| p.statements().body().iter().next().is_none());
        if !blank {
            cx.check_for_line_terminator_or_opener();
        }
        if !self.allow_as_expression_separator {
            cx.on_begins();
        }
        cx.offenses
    }
}

/// What the cop reads off the AST.
#[derive(Default)]
struct Ast {
    /// Parser `begin` nodes with two or more children: the node's source
    /// range and each child's end.
    begins: Vec<((usize, usize), Vec<usize>)>,
    /// Range nodes (`irange`/`erange`), preorder.
    ranges: Vec<(usize, usize)>,
    /// `pair` nodes whose source ends in `:`, preorder, with what their
    /// hash's parent gives `parenthesize_arguments`.
    pairs: Vec<(usize, usize, HashParent)>,
    /// Heredoc openers (`any_str` with a heredoc map): their range.
    heredocs: Vec<(usize, usize)>,
}

/// The parent of a pair's hash, as `parenthesize_arguments` uses it.
#[derive(Clone, Copy)]
enum HashParent {
    /// A `send`/`csend`/`super`/`yield`: the end of its selector (keyword),
    /// or `None` when a `send` has none, and its first and last arguments.
    Call {
        selector_end: Option<usize>,
        first_begin: usize,
        last: (usize, usize),
    },
    /// `return`/`break`/`next`: `loc.selector` raises.
    Keyword,
    /// Anything else (not reachable from a label before `;`).
    Other,
}

impl Ast {
    /// Reads the AST off the file's index. The old walk kept a stack of the
    /// nodes `visit_branch_node_enter` pushed (those ruby-prism's visitor
    /// reaches through `visit`, not through a typed field): `entered`
    /// ancestors here.
    fn build(nodes: &NodeIndex<'_>) -> Ast {
        let mut ast = Ast::default();
        let stack = |id: Id| nodes.ancestors(id).filter(|&a| nodes.entered(a));
        for id in nodes.ids_of_any(&[
            NodeKind::StatementsNode,
            NodeKind::RangeNode,
            NodeKind::AssocNode,
            NodeKind::StringNode,
            NodeKind::InterpolatedStringNode,
            NodeKind::XStringNode,
            NodeKind::InterpolatedXStringNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                NodeKind::StatementsNode => {
                    // Reached directly (without `visit_branch_node_enter`)
                    // where the field is typed `StatementsNode`, and after
                    // it where the field is any node (the stack's top is
                    // then the node itself).
                    let mut st = nodes.entered(id).then_some(id).into_iter().chain(stack(id));
                    let parent = match st.next() {
                        Some(p) if nodes.kind(p) == NodeKind::StatementsNode => st.next(),
                        other => other,
                    };
                    ast.statements(
                        node.as_statements_node().unwrap(),
                        parent.map(|p| nodes.node(p)),
                    );
                }
                _ if !nodes.entered(id) => {}
                NodeKind::RangeNode => ast.ranges.push(loc(node)),
                NodeKind::AssocNode => {
                    let mut st = stack(id);
                    let (hash, gp, ggp) = (st.next(), st.next(), st.next());
                    let implicit = node
                        .as_assoc_node()
                        .unwrap()
                        .value()
                        .as_implicit_node()
                        .is_some();
                    ast.assoc(
                        node,
                        implicit,
                        hash.map(|h| nodes.node(h)),
                        gp.map(|h| nodes.node(h)),
                        ggp.map(|h| nodes.node(h)),
                    );
                }
                _ => ast.heredoc(node),
            }
        }
        ast
    }

    fn statements(&mut self, st: ruby_prism::StatementsNode<'_>, parent: Option<&Node<'_>>) {
        let children: Vec<Node<'_>> = st.body().iter().collect();
        if children.len() >= 2 {
            // A parent seen here is the nearest one `visit_branch_node_enter`
            // pushed; the nodes it skips (`RescueNode`, `ElseNode`, ...) are
            // never a `kwbegin`, parentheses or interpolation.
            let kwbegin = parent.and_then(|p| p.as_begin_node()).is_some_and(|b| {
                b.rescue_clause().is_none()
                    && b.else_clause().is_none()
                    && b.ensure_clause().is_none()
            });
            if !kwbegin {
                let wrapper = parent.and_then(|p| {
                    (p.as_parentheses_node().is_some() || p.as_embedded_statements_node().is_some())
                        .then(|| loc(p))
                });
                let src = wrapper.unwrap_or_else(|| {
                    (
                        loc(&children[0]).0,
                        loc(children.last().expect("two children")).1,
                    )
                });
                let ends = children.iter().map(|c| loc(c).1).collect();
                self.begins.push((src, ends));
            }
        }
    }

    fn heredoc(&mut self, node: &Node<'_>) {
        let opening = if let Some(s) = node.as_string_node() {
            s.opening_loc()
        } else if let Some(s) = node.as_interpolated_string_node() {
            s.opening_loc()
        } else if let Some(s) = node.as_x_string_node() {
            Some(s.opening_loc())
        } else {
            node.as_interpolated_x_string_node()
                .map(|s| s.opening_loc())
        };
        if opening.is_some_and(|o| o.as_slice().starts_with(b"<<")) {
            self.heredocs.push(loc(node));
        }
    }

    /// An `AssocNode` (`hash` is its parent on the old stack, `gp` and `ggp`
    /// the next two): a Parser `pair` unless it is a hash pattern's `key:`
    /// (`match_var`).
    fn assoc(
        &mut self,
        node: &Node<'_>,
        implicit_value: bool,
        hash: Option<&Node<'_>>,
        gp: Option<&Node<'_>>,
        ggp: Option<&Node<'_>>,
    ) {
        let Some(hash) = hash else {
            return;
        };
        let in_pattern = hash.as_hash_pattern_node().is_some();
        if in_pattern && implicit_value {
            return;
        }
        let (b, e) = loc(node);
        if !node.location().as_slice().ends_with(b":") {
            return;
        }
        let parent = if in_pattern {
            HashParent::Other
        } else {
            // Parser has no `ArgumentsNode`: the hash's parent is the call.
            let gp = match gp {
                Some(p) if p.as_arguments_node().is_some() => ggp,
                other => other,
            };
            gp.map_or(HashParent::Other, hash_parent)
        };
        self.pairs.push((b, e, parent));
    }
}

fn hash_parent(node: &Node<'_>) -> HashParent {
    let args = |a: Option<ruby_prism::ArgumentsNode<'_>>, block: Option<Node<'_>>| {
        let mut all: Vec<(usize, usize)> = a
            .map(|a| a.arguments().iter().map(|x| loc(&x)).collect())
            .unwrap_or_default();
        if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
            all.push(loc(&b));
        }
        all
    };
    let call =
        |selector_end: Option<usize>, all: Vec<(usize, usize)>| match (all.first(), all.last()) {
            (Some(f), Some(l)) => HashParent::Call {
                selector_end,
                first_begin: f.0,
                last: *l,
            },
            _ => HashParent::Other,
        };
    if let Some(c) = node.as_call_node() {
        call(
            c.message_loc().map(|m| m.end() as usize),
            args(c.arguments(), c.block()),
        )
    } else if let Some(s) = node.as_super_node() {
        call(
            Some(s.keyword_loc().end() as usize),
            args(s.arguments(), s.block()),
        )
    } else if let Some(y) = node.as_yield_node() {
        call(
            Some(y.keyword_loc().end() as usize),
            args(y.arguments(), None),
        )
    } else if node.as_return_node().is_some()
        || node.as_break_node().is_some()
        || node.as_next_node().is_some()
    {
        HashParent::Keyword
    } else {
        HashParent::Other
    }
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `Range#overlaps?` of two non-empty ranges.
fn overlaps(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 < b.1 && b.0 < a.1
}

struct Cx<'a, 'f> {
    file: &'a super::FileContext<'f>,
    tokens: &'a Tokens<'f>,
    ast: &'a Ast,
    /// `current_offense_locations` (semicolon offsets).
    seen: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Cx<'_, '_> {
    /// `check_for_line_terminator_or_opener` (`each_semicolon`).
    fn check_for_line_terminator_or_opener(&mut self) {
        let toks = self.tokens.as_slice();
        // `tokens.group_by(&:line)`: lines in order of first appearance.
        let mut index: HashMap<usize, usize> = HashMap::new();
        let mut groups: Vec<Vec<&Token>> = vec![];
        for t in toks {
            let line = self.tokens.line(t);
            let g = *index.entry(line).or_insert_with(|| {
                groups.push(vec![]);
                groups.len() - 1
            });
            groups[g].push(t);
        }
        for g in groups {
            let at = |i: isize| -> Option<&Token> {
                let n = g.len() as isize;
                let j = if i < 0 { n + i } else { i };
                (0..n).contains(&j).then(|| g[j as usize])
            };
            let Some(pos) = semicolon_position(&at) else {
                continue;
            };
            let after_expr_pos = if pos == -1 { -2 } else { pos };
            let semi = at(pos).expect("semicolon token");
            let before = at(after_expr_pos);
            if !self.register_terminator(semi, before) {
                return; // upstream raised: the investigation stops
            }
        }
    }

    /// `register_semicolon(line, column, false, token_before_semicolon)`.
    /// `false` when the corrector block raises.
    fn register_terminator(&mut self, semi: &Token, before: Option<&Token>) -> bool {
        let (b, e) = (semi.begin, semi.end);
        if !self.seen.insert(b) {
            return true;
        }
        let len = self.file.source.raw.len();
        let mut c = Corrector::new(len);
        if let Some(t) = before {
            if t.regexp_dots() {
                let range = self
                    .ast
                    .ranges
                    .iter()
                    .find(|r| overlaps(**r, (t.begin, t.end)));
                if let Some(&(rb, re)) = range {
                    let _ = c.wrap(rb, re, "(", ")");
                }
            } else if t.kind == Kind::tLABEL {
                let pair = self
                    .ast
                    .pairs
                    .iter()
                    .find(|p| overlaps((p.0, p.1), (t.begin, t.end)));
                if let Some(&(_, _, parent)) = pair
                    && !self.parenthesize_arguments(&mut c, parent, b, e)
                {
                    return false;
                }
            }
        }
        let _ = c.remove(b, e);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: b,
            end: e,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
        true
    }

    /// `parenthesize_arguments`; `false` (with the error recorded) where
    /// upstream raises, unless a directive disables the offense (the
    /// corrector block does not run then).
    fn parenthesize_arguments(
        &self,
        c: &mut Corrector,
        parent: HashParent,
        b: usize,
        e: usize,
    ) -> bool {
        let error = |message: &str| {
            if !self.file.enabled_lines(COP_NAME, b, e) {
                return true;
            }
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: None,
                column: None,
                class: "NoMethodError".into(),
                message: message.into(),
            });
            false
        };
        match parent {
            HashParent::Call {
                selector_end: Some(sel),
                first_begin,
                last,
            } => {
                let _ = c.replace(sel, first_begin, "(");
                let _ = c.insert_after(last.0, last.1, ")");
                true
            }
            HashParent::Call {
                selector_end: None, ..
            } => error("undefined method `end' for nil"),
            HashParent::Keyword => {
                error("undefined method `selector' for an instance of Parser::Source::Map::Keyword")
            }
            HashParent::Other => true,
        }
    }

    /// `on_begin` for every Parser `begin` node.
    fn on_begins(&mut self) {
        let raw = &self.file.source.raw;
        let idx = self.file.source.line_index();
        let mut semis: HashMap<usize, Vec<&Token>> = HashMap::new();
        for t in self.tokens.as_slice().iter().filter(|t| t.semicolon()) {
            semis.entry(self.tokens.line(t)).or_default().push(t);
        }
        for ((sb, se), ends) in &self.ast.begins {
            if !raw[*sb..*se].contains(&b';') {
                continue;
            }
            let mut per_line: HashMap<usize, usize> = HashMap::new();
            let mut lines = vec![];
            for &end in ends {
                let line = idx.line_of(end) + 1;
                let n = per_line.entry(line).or_insert(0);
                *n += 1;
                if *n == 2 {
                    lines.push(line);
                }
            }
            for line in lines {
                for t in semis.get(&line).into_iter().flatten() {
                    self.register_separator(t, line);
                }
            }
        }
    }

    /// `register_semicolon(line, column, true)`.
    fn register_separator(&mut self, semi: &Token, line: usize) {
        let (b, e) = (semi.begin, semi.end);
        if !self.seen.insert(b) {
            return;
        }
        let idx = self.file.source.line_index();
        // `heredoc_opened_before_semicolon?`
        let heredoc = self
            .ast
            .heredocs
            .iter()
            .any(|&(hb, he)| idx.line_of(hb) + 1 == line && he <= b);
        let edits = (!heredoc).then(|| {
            vec![Edit {
                begin: b,
                end: e,
                replacement: b"\n".to_vec(),
                replacement_json: None,
            }]
        });
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            b,
            e,
            edits,
        ));
    }
}

/// `semicolon_position(tokens)`, with Ruby's negative indexing.
fn semicolon_position<'t>(at: &impl Fn(isize) -> Option<&'t Token>) -> Option<isize> {
    let is = |i: isize, f: &dyn Fn(&Token) -> bool| at(i).is_some_and(f);
    let semi = |t: &Token| t.semicolon();
    let kind = |k: Kind| move |t: &Token| t.kind == k;
    if is(-1, &semi) {
        Some(-1)
    } else if is(0, &semi) {
        Some(0)
    } else if is(-2, &|t| t.right_curly_brace()) && is(-3, &semi) {
        Some(-3)
    } else if (is(1, &|t| t.left_curly_brace()) && is(2, &semi))
        || (is(1, &kind(Kind::tSTRING_DBEG)) && is(2, &semi))
    {
        Some(2)
    } else if is(2, &kind(Kind::tLAMBEG)) && is(3, &semi) {
        Some(3)
    } else if is(-3, &kind(Kind::tSTRING_DEND)) && is(-4, &semi) {
        Some(-4)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    fn run(src: &str, allow: bool) -> Vec<(usize, Vec<(usize, usize, String)>)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-semicolon-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let path = dir.join("t.rb");
        let file = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        let ctx = super::super::FileContext::new(&path, &file, &parse, &config);
        let cop = Configured {
            allow_as_expression_separator: allow,
        };
        let mut out: Vec<_> = super::super::ConfiguredCop::investigate(&cop, &ctx)
            .into_iter()
            .map(|o| {
                let edits = match &o.corrector {
                    Some(c) => c
                        .as_replacements()
                        .into_iter()
                        .map(|(b, e, r)| (b, e, String::from_utf8(r).unwrap()))
                        .collect(),
                    None => o
                        .edits
                        .iter()
                        .map(|e| (e.begin, e.end, e.replacement_str().into_owned()))
                        .collect(),
                };
                (o.begin, edits)
            })
            .collect();
        out.sort();
        out
    }

    #[test]
    fn separators_and_terminators() {
        assert_eq!(
            run("a; b;\n", false),
            vec![
                (1, vec![(1, 2, "\n".into())]),
                (4, vec![(4, 5, String::new())]),
            ]
        );
        assert_eq!(run("a; b\n", true), vec![]);
        assert_eq!(run("begin; a; b; end\n", false), vec![]);
    }

    #[test]
    fn heredoc_before_separator() {
        assert_eq!(run("x = <<~T; y = 2\n  t\nT\n", false), vec![(8, vec![])]);
    }

    #[test]
    fn endless_range_and_value_omission() {
        assert_eq!(
            run("x = 1..;\n", false),
            vec![(
                7,
                vec![
                    (4, 4, "(".into()),
                    (7, 7, ")".into()),
                    (7, 8, String::new())
                ]
            )]
        );
        assert_eq!(
            run("m 1, k:;\nk\n", false),
            vec![(
                7,
                vec![
                    (1, 2, "(".into()),
                    (7, 7, ")".into()),
                    (7, 8, String::new())
                ]
            )]
        );
    }
}
