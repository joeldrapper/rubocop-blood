//! `Layout/MultilineBlockLayout`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every multiline Parser `block`,
//! `numblock` and `itblock`: block arguments must end on the line of the
//! block's `do`/`{` unless joining them would exceed `Layout/LineLength`'s
//! `Max`, and the body must not start on that line.
//!
//! In Prism the Parser blocks are a `CallNode`, `SuperNode` or
//! `ForwardingSuperNode` with a literal `BlockNode` (the block's range is the
//! owner's, which covers the block), and a `LambdaNode` (`->(x) do ... end`,
//! a `block` around a `lambda` send). A numbered or `it` block has no Parser
//! arguments. Parser's `args` children come from `BlockParametersNode`
//! (a destructuring parameter is an `mlhs`, rebuilt, even alone;
//! a trailing comma's `ImplicitRestNode` is no node). A body with `rescue` or
//! `ensure` is a Prism `BeginNode` whose range is not Parser's: the
//! `rescue`/`ensure` node's range is rebuilt as Parser's `eh_keyword_map`
//! builds it.
//!
//! No tokens: the cop only uses node locations and the source.

use super::nodes::Kind;
use super::util::{column, line_end_of, line0};
use crate::config::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockParametersNode, Location, MultiTargetNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/MultilineBlockLayout";

const MSG: &str = "Block body expression is on the same line as the block start.";
const ARG_MSG: &str = "Block argument expression is not on the same line as the block start.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MultilineBlockLayout),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g04, 24 offenses), all 5 default repos (6), LineLength disabled / Max 40 / Max nil variants, edge cases (CRLF+BOM, multibyte, tabs, heredocs, numbered/it blocks, lambdas, rescue/ensure bodies, comments after |args|)",
};

pub struct MultilineBlockLayout;

struct Settings {
    /// `AutocorrectLogic#max_line_length`: `Layout/LineLength`'s `Max`
    /// (`|| 120`) when that cop is enabled.
    max_line_length: Option<i64>,
}

impl super::NativeCop for MultilineBlockLayout {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let max_line_length = if config.cop_enabled_in_config("Layout/LineLength") {
            match config.for_cop_owned("Layout/LineLength").get("Max") {
                None | Some(Value::Nil | Value::Bool(false)) => Some(120),
                Some(Value::Int(m)) => Some(*m),
                Some(other) => {
                    return Err(format!(
                        "unsupported Layout/LineLength Max {}",
                        other.to_s()
                    ));
                }
            }
        } else {
            None
        };
        Ok(Box::new(Settings { max_line_length }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::SuperNode,
            Kind::ForwardingSuperNode,
            Kind::LambdaNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                v.on_call(&n);
            } else if let Some(n) = node.as_super_node() {
                v.on_super(&n);
            } else if let Some(n) = node.as_forwarding_super_node() {
                v.on_forwarding_super(&n);
            } else if let Some(n) = node.as_lambda_node() {
                v.on_lambda(&n);
            }
        }
        v.offenses
    }
}

/// A Parser block as the cop sees it.
struct Block<'pr> {
    /// `node.source_range.begin_pos`.
    begin: usize,
    /// `node.loc.begin`: `do` or `{`.
    opening: Location<'pr>,
    /// `node.arguments` when `node.arguments?` (never for a numbered or `it`
    /// block, whose Parser arguments are empty).
    args: Option<BlockParametersNode<'pr>>,
    /// `node.loc.end`: `end` or `}`.
    closing: Location<'pr>,
    /// `node.body`.
    body: Option<Node<'pr>>,
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Settings,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_, '_> {
    fn src(&self) -> &crate::source::SourceFile {
        self.file.source
    }

    fn line(&self, byte: usize) -> usize {
        line0(self.src(), byte)
    }

    /// `on_block` (also `on_numblock`, `on_itblock`).
    fn on_block(&mut self, b: &Block<'_>) {
        // node.single_line?: `loc.begin.same_line?(loc.end)` (BlockNode's).
        if self.line(b.opening.start() as usize) == self.line(b.closing.start() as usize) {
            return;
        }
        if let Some(args) = &b.args
            && !self.args_on_beginning_line(b)
            && !self.line_break_necessary_in_args(b, args)
        {
            let l = args.location();
            self.add_offense_for_expression(b, l.start() as usize, l.end() as usize, ARG_MSG);
        }
        let Some(body) = &b.body else { return };
        let (body_begin, body_end) = body_range(body);
        if self.line(b.opening.start() as usize) == self.line(body_begin) {
            self.add_offense_for_expression(b, body_begin, body_end, MSG);
        }
    }

    /// `args_on_beginning_line?`.
    fn args_on_beginning_line(&self, b: &Block<'_>) -> bool {
        b.args.as_ref().is_none_or(|a| {
            self.line(b.opening.start() as usize) == self.line(a.location().end() as usize)
        })
    }

    /// `line_break_necessary_in_args?`.
    fn line_break_necessary_in_args(&self, b: &Block<'_>, args: &BlockParametersNode<'_>) -> bool {
        let Some(max) = self.cfg.max_line_length else {
            return false;
        };
        self.needed_length_for_args(b, args) as i64 > max
    }

    /// `needed_length_for_args`: the block's column, the pipes and space,
    /// the first line of the block's source and the joined arguments.
    fn needed_length_for_args(&self, b: &Block<'_>, args: &BlockParametersNode<'_>) -> usize {
        let src = self.src();
        let first_line_end = line_end_of(&src.raw, b.begin);
        column(src, b.begin)
            + self.characters_needed_for_space_and_pipes(b.begin, first_line_end)
            + src.line_index().char_len(b.begin, first_line_end)
            + self.block_arg_string(args).chars().count()
    }

    /// `characters_needed_for_space_and_pipes`: whether the block's first
    /// line ends with `|` (`end_with?("|\n")`; the block is multiline).
    fn characters_needed_for_space_and_pipes(&self, begin: usize, line_end: usize) -> usize {
        if line_end > begin && self.src().raw[line_end - 1] == b'|' {
            1
        } else {
            3
        }
    }

    /// `add_offense_for_expression`: the offense, with `autocorrect` as its
    /// correction.
    fn add_offense_for_expression(&mut self, b: &Block<'_>, begin: usize, end: usize, msg: &str) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        let corrector = self.autocorrect(b);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.to_string(),
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Offense::default()
        });
    }

    /// `autocorrect`. `None` for an empty corrector (upstream's `correct`
    /// drops it).
    fn autocorrect(&self, b: &Block<'_>) -> Option<Corrector> {
        let src = self.src();
        let mut c = Corrector::new(src.raw.len());
        let mut expr_before_body = b.opening.start() as usize;
        if let Some(args) = &b.args
            && !self.args_on_beginning_line(b)
        {
            self.autocorrect_arguments(&mut c, b, args);
            expr_before_body = args.location().end() as usize;
        }
        if let Some(body) = &b.body
            && self.line(expr_before_body) == self.line(body_range(body).0)
        {
            self.autocorrect_body(&mut c, b, body);
        }
        (!c.is_empty()).then_some(c)
    }

    /// `autocorrect_arguments`: from the end of `do`/`{` through the
    /// arguments and the spaces and tabs after them
    /// (`range_with_surrounding_space(side: :right, newlines: false)`)
    /// becomes ` |args|`.
    fn autocorrect_arguments(
        &self,
        c: &mut Corrector,
        b: &Block<'_>,
        args: &BlockParametersNode<'_>,
    ) {
        let raw = &self.src().raw;
        let mut end_pos = args.location().end() as usize;
        while end_pos < raw.len() && matches!(raw[end_pos], b' ' | b'\t') {
            end_pos += 1;
        }
        let text = format!(" |{}|", self.block_arg_string(args));
        // A lambda's arguments end on the `do`/`{` line, so the range never
        // runs backwards here.
        let _ = c.replace(b.opening.end() as usize, end_pos, text);
    }

    /// `autocorrect_body`: a newline and the block's column plus two
    /// before the body, or before its first statement when it is an
    /// implicit `begin` (several statements).
    fn autocorrect_body(&self, c: &mut Corrector, b: &Block<'_>, body: &Node<'_>) {
        let (begin, end) = match body.as_statements_node() {
            Some(s) if s.body().iter().count() > 1 => {
                let first = s.body().iter().next().expect("non-empty");
                let l = first.location();
                (l.start() as usize, l.end() as usize)
            }
            _ => body_range(body),
        };
        let col = column(self.src(), b.begin);
        let _ = c.insert_before(begin, end, format!("\n  {}", " ".repeat(col)));
    }

    /// `block_arg_string(node, node.arguments)`: the arguments' sources
    /// joined with `, `, destructuring (`mlhs`) rebuilt in parentheses, and
    /// a `,` when `include_trailing_comma?`.
    fn block_arg_string(&self, args: &BlockParametersNode<'_>) -> String {
        let trailing = self.include_trailing_comma(args);
        let mut parts: Vec<String> = vec![];
        if let Some(p) = args.parameters() {
            let mut nodes: Vec<Node<'_>> = p.requireds().iter().collect();
            nodes.extend(p.optionals().iter());
            nodes.extend(p.rest().filter(|r| r.as_implicit_rest_node().is_none()));
            nodes.extend(p.posts().iter());
            nodes.extend(p.keywords().iter());
            nodes.extend(p.keyword_rest());
            nodes.extend(p.block());
            for n in &nodes {
                match n.as_multi_target_node() {
                    Some(m) => parts.push(self.mlhs_string(&m, trailing)),
                    _ => parts.push(self.node_source(n)),
                }
            }
        }
        // shadowargs
        for l in args.locals().iter() {
            parts.push(self.node_source(&l));
        }
        let mut s = parts.join(", ");
        if trailing {
            s.push(',');
        }
        s
    }

    /// `"(#{block_arg_string(node, arg)})"` for an `mlhs` argument.
    fn mlhs_string(&self, m: &MultiTargetNode<'_>, trailing: bool) -> String {
        let mut nodes: Vec<Node<'_>> = m.lefts().iter().collect();
        nodes.extend(m.rest().filter(|r| r.as_implicit_rest_node().is_none()));
        nodes.extend(m.rights().iter());
        let parts: Vec<String> = nodes
            .iter()
            .map(|n| match n.as_multi_target_node() {
                Some(inner) => self.mlhs_string(&inner, trailing),
                None => self.node_source(n),
            })
            .collect();
        let mut s = parts.join(", ");
        if trailing {
            s.push(',');
        }
        format!("({s})")
    }

    /// `include_trailing_comma?`: one Parser argument node among the
    /// arguments' descendants and a `,` in their source.
    fn include_trailing_comma(&self, args: &BlockParametersNode<'_>) -> bool {
        let mut counter = ArgCounter(0);
        counter.visit_block_parameters_node(args);
        let l = args.location();
        counter.0 == 1 && self.src().raw[l.start() as usize..l.end() as usize].contains(&b',')
    }

    /// `Node#source`.
    fn node_source(&self, n: &Node<'_>) -> String {
        let l = n.location();
        self.src()
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
    }
}

/// Parser's range of a block body: the statement, the implicit `begin` of
/// several, or the `rescue`/`ensure` node (`Builder#eh_keyword_map`).
fn body_range(body: &Node<'_>) -> (usize, usize) {
    if let Some(s) = body.as_statements_node() {
        return statements_range(&s).unwrap_or_else(|| loc_range(&body.location()));
    }
    let Some(b) = body.as_begin_node() else {
        return loc_range(&body.location());
    };
    let stmts = b.statements().and_then(|s| statements_range(&s));
    // The `rescue` node: from the body (or the first `rescue`) to the
    // `else` body (or keyword), or the last `rescue` clause.
    let rescue = b.rescue_clause().map(|first| {
        let begin = stmts.map_or(first.keyword_loc().start() as usize, |r| r.0);
        let end = match b.else_clause() {
            Some(e) => e
                .statements()
                .and_then(|s| statements_range(&s))
                .map_or(e.else_keyword_loc().end() as usize, |r| r.1),
            None => {
                let mut last = first;
                while let Some(next) = last.subsequent() {
                    last = next;
                }
                resbody_end(&last)
            }
        };
        (begin, end)
    });
    let compound = rescue.or(stmts);
    match b.ensure_clause() {
        // The `ensure` node: from the compound statement (or `ensure`) to
        // the ensure body (or `ensure`).
        Some(e) => {
            let kw = loc_range(&e.ensure_keyword_loc());
            let end = e
                .statements()
                .and_then(|s| statements_range(&s))
                .map_or(kw.1, |r| r.1);
            (compound.map_or(kw.0, |r| r.0), end)
        }
        None => compound.unwrap_or_else(|| loc_range(&body.location())),
    }
}

/// `Builder#rescue_body_map`'s end: the body, `then`, the variable, the
/// exception list or the `rescue` keyword.
fn resbody_end(r: &ruby_prism::RescueNode<'_>) -> usize {
    if let Some(s) = r.statements().and_then(|s| statements_range(&s)) {
        return s.1;
    }
    if let Some(t) = r.then_keyword_loc() {
        return t.end() as usize;
    }
    if let Some(v) = r.reference() {
        return v.location().end() as usize;
    }
    if let Some(e) = r.exceptions().iter().last() {
        return e.location().end() as usize;
    }
    r.keyword_loc().end() as usize
}

/// From the first statement's start to the last one's end.
fn statements_range(s: &ruby_prism::StatementsNode<'_>) -> Option<(usize, usize)> {
    let first = s.body().iter().next()?;
    let last = s.body().iter().last()?;
    Some((
        first.location().start() as usize,
        last.location().end() as usize,
    ))
}

fn loc_range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// Counts the Parser nodes of `ARGUMENT_TYPES` (`arg`, `optarg`,
/// `restarg`, `kwarg`, `kwoptarg`, `kwrestarg`, `blockarg`, `forward_arg`,
/// `shadowarg`) under a parameter list, default values included
/// (`each_descendant.count(&:argument_type?)`).
struct ArgCounter(usize);

impl ArgCounter {
    /// A destructuring parameter (`mlhs`): its `arg`s and `restarg` (named
    /// or not).
    fn mlhs(&mut self, m: &MultiTargetNode<'_>) {
        for n in m.lefts().iter().chain(m.rights().iter()) {
            match n.as_multi_target_node() {
                Some(inner) => self.mlhs(&inner),
                None => self.0 += 1,
            }
        }
        if let Some(r) = m.rest()
            && r.as_splat_node().is_some()
        {
            self.0 += 1;
        }
    }
}

impl<'pr> Visit<'pr> for ArgCounter {
    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        for n in node.requireds().iter().chain(node.posts().iter()) {
            match n.as_multi_target_node() {
                Some(m) => self.mlhs(&m),
                None => self.visit(&n),
            }
        }
        for n in node.optionals().iter().chain(node.keywords().iter()) {
            self.visit(&n);
        }
        for n in [node.rest(), node.keyword_rest()].into_iter().flatten() {
            self.visit(&n);
        }
        if let Some(b) = node.block() {
            self.visit(&b);
        }
    }

    fn visit_required_parameter_node(&mut self, _: &ruby_prism::RequiredParameterNode<'pr>) {
        self.0 += 1;
    }

    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.0 += 1;
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_rest_parameter_node(&mut self, _: &ruby_prism::RestParameterNode<'pr>) {
        self.0 += 1;
    }

    fn visit_required_keyword_parameter_node(
        &mut self,
        _: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.0 += 1;
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.0 += 1;
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }

    fn visit_keyword_rest_parameter_node(&mut self, _: &ruby_prism::KeywordRestParameterNode<'pr>) {
        self.0 += 1;
    }

    fn visit_block_parameter_node(&mut self, _: &ruby_prism::BlockParameterNode<'pr>) {
        self.0 += 1;
    }

    fn visit_forwarding_parameter_node(&mut self, _: &ruby_prism::ForwardingParameterNode<'pr>) {
        self.0 += 1;
    }

    fn visit_block_local_variable_node(&mut self, _: &ruby_prism::BlockLocalVariableNode<'pr>) {
        self.0 += 1;
    }
}

/// The Parser arguments of a block: `None` unless `node.arguments?`.
fn parser_args<'pr>(params: Option<Node<'pr>>) -> Option<BlockParametersNode<'pr>> {
    let p = params?.as_block_parameters_node()?;
    (p.parameters().is_some() || p.locals().iter().next().is_some()).then_some(p)
}

impl Checker<'_, '_> {
    fn on_call<'pr>(&mut self, node: &ruby_prism::CallNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            let l = node.location();
            self.on_block(&Block {
                begin: l.start() as usize,
                opening: b.opening_loc(),
                args: parser_args(b.parameters()),
                closing: b.closing_loc(),
                body: b.body(),
            });
        }
    }

    fn on_super<'pr>(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node()) {
            let l = node.location();
            self.on_block(&Block {
                begin: l.start() as usize,
                opening: b.opening_loc(),
                args: parser_args(b.parameters()),
                closing: b.closing_loc(),
                body: b.body(),
            });
        }
    }

    fn on_forwarding_super<'pr>(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            let l = node.location();
            self.on_block(&Block {
                begin: l.start() as usize,
                opening: b.opening_loc(),
                args: parser_args(b.parameters()),
                closing: b.closing_loc(),
                body: b.body(),
            });
        }
    }

    fn on_lambda<'pr>(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let l = node.location();
        self.on_block(&Block {
            begin: l.start() as usize,
            opening: node.opening_loc(),
            args: parser_args(node.parameters()),
            closing: node.closing_loc(),
            body: node.body(),
        });
    }
}
