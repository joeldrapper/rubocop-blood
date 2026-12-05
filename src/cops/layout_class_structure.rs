//! `Layout/ClassStructure`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_class`/`on_sclass` classifies each element
//! of the class body against `ExpectedOrder` (macros through `Categories`,
//! with their visibility), reports every element whose category is expected
//! before the highest one seen so far (once per run of one category), and
//! corrects by moving the element, with the same-category elements after
//! it and the comments above them, before its insertion anchor.
//!
//! * Elements: the children of the body's Parser `begin` (two or more
//!   statements, or a lone parenthesized statement) or of a lone
//!   `begin ... end` (`kwbegin`), with nested `kwbegin`s flattened. Each
//!   element's Parser siblings are the children of its own `begin`/
//!   `kwbegin`. A `kwbegin` with `rescue`/`ensure` has a sole `rescue`/
//!   `ensure` child, never classified, so it contributes nothing; a body
//!   that is a single statement (or a `rescue`) has at most one element and
//!   no offense.
//! * `classify`: a call with a literal block classifies its send; a send is
//!   classified by name (`find_send_node_category`), a `def`/`defs`/`casgn`/
//!   `sclass` by `humanize_node`, anything else by its Parser type. Only the
//!   types `csend`, `numblock`, `itblock`, `lambda`, `class`, `module` and
//!   `alias` are reproduced; a configuration naming another Parser type in
//!   `ExpectedOrder` or `Categories` goes to the bridge, and any other node is
//!   ignored as upstream ignores a type it does not list.
//! * Positions are upstream's line arithmetic (`CommentsHelp` as the cop
//!   overrides it): a range with its comments starts on the line break
//!   before its first line (before the CR of a CRLF), at -1 on line 1, which
//!   makes upstream's corrector raise `IndexError`, reproduced as a cop
//!   error. Inserted text is the range's buffer text (CRLF as LF).

use super::util::{
    BlockKind, block_kind, column, line_end_of, literal_block, parser_args, parser_begin_children,
    signed_numeric,
};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{BeginNode, CallNode, Location, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ClassStructure";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassStructure),
    notes: "0 diffs: spec corpus (61), 5 default repos x {default, ExpectedOrder, Categories} (1,125/1,196/1,773) + node-type config (1,785), edge cases; -a/-A 0 diffs (spec, rails, mastodon, sinatra, edge x 5 configs) incl. upstream IndexError/ClobberingError cop errors; configs naming other Parser node types go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ClassStructure;

/// Parser node types a configuration may name and the port classifies as
/// upstream does: the ones `classify` replaces (`casgn`, `def`, `defs`,
/// `sclass`, `send`, `block` never are a classification) and the types it
/// reproduces.
const HANDLED_TYPES: &[&str] = &[
    "casgn", "def", "defs", "sclass", "send", "block", "csend", "numblock", "itblock", "lambda",
    "class", "module", "alias",
];

/// `Parser::Meta::NODE_TYPES` (parser 3.3.14.0).
#[rustfmt::skip]
const PARSER_TYPES: &[&str] = &[
    "__ENCODING__", "__FILE__", "__LINE__", "alias", "and", "and_asgn", "arg", "arg_expr", "args",
    "array", "array_pattern", "array_pattern_with_tail", "back_ref", "begin", "block",
    "block_pass", "blockarg", "blockarg_expr", "blocknilarg", "break", "case", "case_match",
    "casgn", "cbase", "class", "complex", "const", "const_pattern", "csend", "cvar", "cvasgn",
    "def", "defined?", "defs", "dstr", "dsym", "eflipflop", "empty_else", "ensure", "erange",
    "false", "find_pattern", "float", "for", "forward_arg", "forward_args", "forwarded_args",
    "forwarded_kwrestarg", "forwarded_restarg", "gvar", "gvasgn", "hash", "hash_pattern", "ident",
    "if", "if_guard", "iflipflop", "in_match", "in_pattern", "index", "indexasgn", "int", "irange",
    "itarg", "itblock", "ivar", "ivasgn", "kwarg", "kwargs", "kwbegin", "kwnilarg", "kwoptarg",
    "kwrestarg", "kwsplat", "lambda", "lvar", "lvasgn", "masgn", "match_alt", "match_as",
    "match_current_line", "match_nil_pattern", "match_pattern", "match_pattern_p", "match_rest",
    "match_var", "match_with_lvasgn", "match_with_trailing_comma", "mlhs", "module", "next", "nil",
    "not", "nth_ref", "numargs", "numblock", "objc_kwarg", "objc_restarg", "objc_varargs",
    "op_asgn", "optarg", "or", "or_asgn", "pair", "pin", "postexe", "preexe", "procarg0",
    "rational", "redo", "regexp", "regopt", "resbody", "rescue", "restarg", "restarg_expr",
    "retry", "return", "sclass", "self", "send", "shadowarg", "splat", "str", "super", "sym",
    "true", "undef", "unless_guard", "until", "until_post", "when", "while", "while_post", "xstr",
    "yield", "zsuper",
];

/// `VisibilityHelp::VISIBILITY_SCOPES`.
const VISIBILITY_SCOPES: &[&str] = &["private", "protected", "public"];

/// The configuration: `ExpectedOrder` and `Categories`.
struct Settings {
    expected_order: Vec<String>,
    /// `Categories`, in the hash's order (`categories.find`).
    categories: Vec<(String, Vec<String>)>,
    /// Parser emits `numblock` from target Ruby 2.7 and `itblock` from 3.4
    /// (before that, `_1` and `it` blocks are plain `block`s).
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for ClassStructure {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let strings = |v: &Value, what: &str| -> Result<Vec<String>, String> {
            let a = v
                .as_array()
                .ok_or_else(|| format!("{what} is not an array"))?;
            a.iter()
                .map(|e| {
                    e.as_str()
                        .map(str::to_string)
                        .ok_or_else(|| format!("{what} holds a non-string"))
                })
                .collect()
        };
        let expected_order = strings(
            cop_config.get("ExpectedOrder").unwrap_or(&Value::Nil),
            "ExpectedOrder",
        )?;
        let cats = cop_config
            .get("Categories")
            .and_then(Value::as_hash)
            .ok_or("Categories is not a hash")?;
        let mut categories = vec![];
        for (k, v) in cats.iter() {
            let key = k.as_str().ok_or("Categories has a non-string key")?;
            categories.push((key.to_string(), strings(v, "a category")?));
        }
        // A Parser node type the port does not classify must not matter.
        for s in expected_order
            .iter()
            .chain(categories.iter().flat_map(|(_, names)| names))
        {
            if PARSER_TYPES.contains(&s.as_str()) && !HANDLED_TYPES.contains(&s.as_str()) {
                return Err(format!("node type {s:?} in the configuration"));
            }
        }
        Ok(Box::new(Settings {
            expected_order,
            categories,
            numblock: config.target_ruby_version() >= 2.7,
            itblock: config.target_ruby_version() >= 3.4,
        }))
    }

    /// `-a`/`-A` acdiff: 0 diffs on the spec corpus, sinatra and edge cases.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comment_lines = file
            .parse
            .comments()
            .map(|c| {
                file.source
                    .line_index()
                    .line_of(c.location().start() as usize)
                    + 1
            })
            .collect();
        let mut v = Visitor {
            cfg: self,
            file,
            fold: file.config.parser_engine() == "parser_whitequark",
            comment_lines,
            seen: HashSet::new(),
            cop_corrector: Corrector::new(file.source.raw.len()),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    /// parser_whitequark folds `- 1` into a numeric literal.
    fold: bool,
    /// 1-based lines a comment starts on (`processed_source.comment_at_line`).
    comment_lines: HashSet<usize>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    /// `current_corrector` when autocorrecting: `Base#apply_correction`
    /// merges each correction into it inside `add_offense`, so a clobbering
    /// one raises out of `on_class` (the runner merges the same corrections
    /// in the same order afterwards).
    cop_corrector: Corrector,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Visitor<'_, '_> {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.on_class(&node.location(), node.body());
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.on_class(&node.location(), node.body());
        ruby_prism::visit_singleton_class_node(self, node);
    }
}

/// An element or sibling: (sibling group, index in it).
type Ref = (usize, usize);

/// The children of a `kwbegin`, or `None` when its sole child is a
/// `rescue`/`ensure` (never classified, and without siblings).
fn kwbegin_children<'pr>(b: &BeginNode<'pr>) -> Option<Vec<Node<'pr>>> {
    if b.rescue_clause().is_some() || b.else_clause().is_some() || b.ensure_clause().is_some() {
        return None;
    }
    Some(
        b.statements()
            .map(|s| s.body().iter().collect())
            .unwrap_or_default(),
    )
}

/// A `begin ... end` (Parser `kwbegin`).
fn as_kwbegin<'pr>(node: &Node<'pr>) -> Option<BeginNode<'pr>> {
    node.as_begin_node()
        .filter(|b| b.begin_keyword_loc().is_some())
}

/// One class body.
struct Body<'pr> {
    /// Sibling groups: the children of each Parser `begin`/`kwbegin`.
    groups: Vec<Vec<Node<'pr>>>,
    /// The elements in `class_elements` order.
    elements: Vec<Ref>,
    /// `classify` of every sibling (`None`: a type nothing lists).
    class: Vec<Vec<Option<String>>>,
}

impl<'pr> Body<'pr> {
    /// `flatten_class_elements`
    fn flatten(&mut self, children: Vec<Node<'pr>>) {
        let g = self.groups.len();
        self.groups.push(children);
        for i in 0..self.groups[g].len() {
            match as_kwbegin(&self.groups[g][i]) {
                Some(b) => {
                    if let Some(c) = kwbegin_children(&b) {
                        self.flatten(c);
                    }
                }
                None => self.elements.push((g, i)),
            }
        }
    }

    fn node(&self, r: Ref) -> &Node<'pr> {
        &self.groups[r.0][r.1]
    }
}

/// An exception upstream's callback raises: its class and message.
struct Raise(&'static str, String);

impl Raise {
    fn index_error(message: String) -> Raise {
        Raise("IndexError", message)
    }
}

/// The exception a failed corrector call raises.
fn corrector_raise(
    e: CorrectorError,
    begin: usize,
    end: usize,
    src: &crate::source::SourceFile,
) -> Raise {
    match e {
        CorrectorError::Clobbering => Raise(
            "Parser::ClobberingError",
            "Parser::Source::TreeRewriter detected clobbering".into(),
        ),
        CorrectorError::OutOfBounds => Raise::index_error(format!(
            "The range {}...{} is outside the bounds of the source",
            src.line_index().char_offset(begin),
            src.line_index().char_offset(end)
        )),
    }
}

impl Visitor<'_, '_> {
    /// `on_class` / `on_sclass`.
    fn on_class<'pr>(&mut self, class_loc: &Location<'pr>, body: Option<Node<'pr>>) {
        let Some(body) = body else { return };
        // `class_elements`
        let top = if let Some(children) = parser_begin_children(&body) {
            children
        } else {
            let lone = body
                .as_statements_node()
                .filter(|s| s.body().len() == 1)
                .and_then(|s| s.body().iter().next());
            match lone.as_ref().and_then(as_kwbegin) {
                Some(b) => match kwbegin_children(&b) {
                    Some(c) => c,
                    None => return,
                },
                None => return,
            }
        };
        let mut b = Body {
            groups: vec![],
            elements: vec![],
            class: vec![],
        };
        // A lone `kwbegin` body is flattened as the body itself.
        b.flatten(top);
        b.class = (0..b.groups.len())
            .map(|g| {
                (0..b.groups[g].len())
                    .map(|i| self.classify(&b, (g, i)))
                    .collect()
            })
            .collect();
        if let Err(Raise(class, message)) = self.check(&b) {
            let begin = class_loc.start() as usize;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(self.line(begin) as u64),
                column: Some(column(self.file.source, begin) as u64),
                class: class.into(),
                message,
            });
        }
    }

    /// The body of `on_class` after `class_elements`.
    fn check(&mut self, b: &Body<'_>) -> Result<(), Raise> {
        let out_of_order = self.out_of_order_elements(b);
        let nodes: Vec<Ref> = out_of_order.iter().map(|(r, _, _)| *r).collect();
        let collapsing = self.collapsing_nodes(b, &nodes)?;
        for (r, category, previous) in out_of_order.iter().rev() {
            let (begin, end) = self.range(b.node(*r));
            if !self.seen.insert((begin, end)) {
                continue;
            }
            let mut corrector = None;
            if self.file.enabled_lines(COP_NAME, begin, end) {
                let c = self.autocorrect(b, *r, &collapsing)?;
                corrector = (!c.is_empty()).then_some(c);
            }
            if self.file.autocorrect
                && let Some(c) = &corrector
                && self.cop_corrector.merge(c).is_err()
            {
                return Err(corrector_raise(
                    CorrectorError::Clobbering,
                    0,
                    0,
                    self.file.source,
                ));
            }
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: format!("`{category}` is supposed to appear before `{previous}`."),
                begin,
                end,
                correctable: corrector.is_some(),
                corrector,
                ..Default::default()
            });
        }
        Ok(())
    }

    /// `out_of_order_elements` (with `walk_over_nested_class_definition`).
    fn out_of_order_elements(&self, b: &Body<'_>) -> Vec<(Ref, String, String)> {
        let mut out = vec![];
        let mut max_index: i64 = -1;
        let mut previous: Option<&str> = None;
        for &r in &b.elements {
            if self.ignore(b, r, b.class[r.0][r.1].as_deref()) {
                continue;
            }
            let category = b.class[r.0][r.1].as_deref().unwrap_or_default();
            let index = self.index(category).unwrap_or_default() as i64;
            if index < max_index && Some(category) != previous {
                out.push((
                    r,
                    category.to_string(),
                    self.cfg.expected_order[max_index as usize].clone(),
                ));
            }
            max_index = max_index.max(index);
            previous = Some(category);
        }
        out
    }

    /// `collapsing_nodes`
    fn collapsing_nodes(&self, b: &Body<'_>, nodes: &[Ref]) -> Result<HashSet<Ref>, Raise> {
        let moving: Vec<Ref> = nodes
            .iter()
            .copied()
            .filter(|&r| {
                let (begin, end) = self.range(b.node(r));
                self.file.enabled_lines(COP_NAME, begin, end) && !self.moved_group(b, r).is_empty()
            })
            .collect();
        let mut moved: Vec<Ref> = vec![];
        for &r in &moving {
            for g in self.moved_group(b, r) {
                if !moved.contains(&g) {
                    moved.push(g);
                }
            }
        }
        let anchors: HashSet<Ref> = moving
            .iter()
            .filter_map(|&r| self.insertion_anchor(b, r))
            .collect();
        let separators = self.separators(b, &moved)?;
        Ok(moved
            .into_iter()
            .filter(|r| !anchors.contains(r) && !separators.contains(r))
            .collect())
    }

    /// `autocorrect`: the offense's corrector block.
    fn autocorrect(
        &self,
        b: &Body<'_>,
        r: Ref,
        collapsing: &HashSet<Ref>,
    ) -> Result<Corrector, Raise> {
        let src = self.file.source;
        let mut corrector = Corrector::new(src.raw.len());
        let group = self.moved_group(b, r);
        if group.is_empty() {
            return Ok(corrector);
        }
        let Some(anchor) = self.insertion_anchor(b, r) else {
            return Ok(corrector);
        };
        let (anchor_begin, anchor_end) = self.range_with_comment(b.node(anchor));
        for &g in group.iter().rev() {
            let current = self.range_with_comment(b.node(g));
            // `Corrector#check_range_validity`
            if anchor_begin < 0 {
                return Err(Raise::index_error(format!(
                    "The range {anchor_begin}...{} is outside the bounds of the source",
                    src.line_index().char_offset(anchor_end)
                )));
            }
            let mut text = vec![];
            src.buffer_bytes(current.0 as usize, current.1, &mut text);
            let anchor_begin = anchor_begin as usize;
            corrector
                .insert_before(anchor_begin, anchor_end, text)
                .map_err(|e| corrector_raise(e, anchor_begin, anchor_end, src))?;
            let (vb, ve) = self.vacated_range(g, current, collapsing)?;
            corrector
                .remove(vb, ve)
                .map_err(|e| corrector_raise(e, vb, ve, src))?;
        }
        Ok(corrector)
    }

    /// `moved_group`
    fn moved_group(&self, b: &Body<'_>, r: Ref) -> Vec<Ref> {
        if self.dynamic_constant(b.node(r)) || self.insertion_anchor(b, r).is_none() {
            return vec![];
        }
        self.movable_group(b, r)
    }

    /// `vacated_range`
    fn vacated_range(
        &self,
        r: Ref,
        range: (i64, usize),
        collapsing: &HashSet<Ref>,
    ) -> Result<(usize, usize), Raise> {
        if !collapsing.contains(&r) {
            return Ok((range.0.max(0) as usize, range.1));
        }
        // `range.first_line`: the line the range's line break ends.
        let mut line = self.line_for_position(range.0);
        while self.source_line_blank(line)? {
            line -= 1;
        }
        Ok((self.line_end(line.max(1) as usize), range.1))
    }

    /// `separators`
    fn separators(&self, b: &Body<'_>, moved: &[Ref]) -> Result<HashSet<Ref>, Raise> {
        let mut out = HashSet::new();
        for run in self.moved_runs(b, moved) {
            if self.directly_followed(b, *run.last().unwrap())? {
                for &r in &run {
                    if self.blank_line_above(b, r)? {
                        out.insert(r);
                        break;
                    }
                }
            }
        }
        Ok(out)
    }

    /// `moved_runs`
    fn moved_runs(&self, b: &Body<'_>, moved: &[Ref]) -> Vec<Vec<Ref>> {
        let mut sorted = moved.to_vec();
        sorted.sort_by_key(|&r| b.node(r).location().start());
        let mut runs: Vec<Vec<Ref>> = vec![];
        for r in sorted {
            if let Some(run) = runs.last_mut() {
                let first = *run.last().unwrap();
                if first.0 == r.0 && first.1 + 1 == r.1 && self.blank_between(b, first, r) {
                    run.push(r);
                    continue;
                }
            }
            runs.push(vec![r]);
        }
        runs
    }

    /// `blank_between?`
    fn blank_between(&self, b: &Body<'_>, first: Ref, second: Ref) -> bool {
        let from = self.end_line(b.node(first)) + 1;
        let to = self.begin_line_with_comment(b.node(second)) as i64 - 1;
        (from as i64..=to).all(|line| self.source_line_blank(line).unwrap_or(false))
    }

    /// `directly_followed?`
    fn directly_followed(&self, b: &Body<'_>, r: Ref) -> Result<bool, Raise> {
        let line = self.end_line(b.node(r)) + 1;
        if self.source_line_blank(line as i64)? {
            return Ok(false);
        }
        Ok(r.1 + 1 < b.groups[r.0].len() || self.whole_line_comment_at_line(line))
    }

    /// `blank_line_above?`
    fn blank_line_above(&self, b: &Body<'_>, r: Ref) -> Result<bool, Raise> {
        let (begin, _) = self.range_with_comment(b.node(r));
        self.source_line_blank(self.line_for_position(begin))
    }

    /// `find_category`
    fn find_category(&self, name: &str) -> Option<&str> {
        self.cfg
            .categories
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .map(|(k, _)| k.as_str())
    }

    /// `find_category(name) || name`
    fn categorized(&self, name: &str) -> String {
        self.find_category(name).unwrap_or(name).to_string()
    }

    /// `expected_order.index`
    fn index(&self, classification: &str) -> Option<usize> {
        self.cfg
            .expected_order
            .iter()
            .position(|s| s == classification)
    }

    /// `classify` (`None` for a Parser type the configuration cannot name).
    fn classify(&self, b: &Body<'_>, r: Ref) -> Option<String> {
        let node = b.node(r);
        if let Some(call) = node.as_call_node() {
            if self.fold && signed_numeric(&call).is_some() {
                return None;
            }
            return match literal_block(&call).map(|blk| self.kind(&blk)) {
                Some(BlockKind::Numblock) => Some(self.categorized("numblock")),
                Some(BlockKind::Itblock) => Some(self.categorized("itblock")),
                _ if call.is_safe_navigation() => Some(self.categorized("csend")),
                // `classify(node.send_node)`: the send's own siblings are
                // none (it is the block's first child).
                Some(BlockKind::Block) => Some(self.send_category(b, &call, None)),
                None => Some(self.send_category(b, &call, Some(r))),
            };
        }
        let block_of =
            |blk: Option<Node<'_>>| blk.and_then(|n| n.as_block_node()).map(|n| self.kind(&n));
        let super_block = node.as_super_node().map(|s| s.block()).or_else(|| {
            node.as_forwarding_super_node()
                .map(|s| s.block().map(|b| b.as_node()))
        });
        if let Some(blk) = super_block {
            return match block_of(blk) {
                Some(BlockKind::Numblock) => Some(self.categorized("numblock")),
                Some(BlockKind::Itblock) => Some(self.categorized("itblock")),
                _ => None,
            };
        }
        if let Some(l) = node.as_lambda_node() {
            let p = l.parameters();
            let kind = if p
                .as_ref()
                .is_some_and(|p| p.as_numbered_parameters_node().is_some())
            {
                BlockKind::Numblock
            } else if p
                .as_ref()
                .is_some_and(|p| p.as_it_parameters_node().is_some())
            {
                BlockKind::Itblock
            } else {
                BlockKind::Block
            };
            return Some(self.categorized(match self.parser_kind(kind) {
                BlockKind::Numblock => "numblock",
                BlockKind::Itblock => "itblock",
                BlockKind::Block => "lambda",
            }));
        }
        // `humanize_node`
        if let Some(d) = node.as_def_node() {
            let name = String::from_utf8_lossy(d.name().as_slice()).into_owned();
            if d.receiver().is_some() {
                return Some(self.categorized(&self.class_method_category(b, r, &name)));
            }
            if name == "initialize" {
                return Some(self.categorized("initializer"));
            }
            let visibility = self.def_visibility(b, r, &name);
            return Some(self.categorized(&format!("{visibility}_methods")));
        }
        let humanized = if node.as_constant_write_node().is_some()
            || node.as_constant_path_write_node().is_some()
        {
            "constants"
        } else if node.as_singleton_class_node().is_some() {
            "class_singleton"
        } else if node.as_class_node().is_some() {
            "class"
        } else if node.as_module_node().is_some() {
            "module"
        } else if node.as_alias_method_node().is_some()
            || node.as_alias_global_variable_node().is_some()
        {
            "alias"
        } else {
            return None;
        };
        Some(self.categorized(humanized))
    }

    /// The Parser type of a block: `block`, `numblock` or `itblock`.
    fn kind(&self, block: &ruby_prism::BlockNode<'_>) -> BlockKind {
        self.parser_kind(block_kind(block))
    }

    /// A Prism block kind as Parser has it for the target Ruby.
    fn parser_kind(&self, kind: BlockKind) -> BlockKind {
        match kind {
            BlockKind::Numblock if !self.cfg.numblock => BlockKind::Block,
            BlockKind::Itblock if !self.cfg.itblock => BlockKind::Block,
            k => k,
        }
    }

    /// `find_send_node_category`; `at` is the send as a sibling (`None` for
    /// the send of a block, which has no left siblings).
    fn send_category(&self, b: &Body<'_>, call: &CallNode<'_>, at: Option<Ref>) -> String {
        let name = String::from_utf8_lossy(call.name().as_slice()).into_owned();
        let key = self.categorized(&name);
        let visibility_key = if self.def_modifier(call) {
            if name.ends_with("_class_method") {
                format!("{name}s")
            } else {
                format!("{name}_methods")
            }
        } else {
            let visibility = at.map_or("public", |r| self.block_visibility(b, r));
            format!("{visibility}_{key}")
        };
        if self.index(&visibility_key).is_some() {
            visibility_key
        } else {
            key
        }
    }

    /// A Parser `send`: a call without a literal block or `&.` (and not a
    /// signed numeric literal under parser_whitequark).
    fn parser_send<'pr>(&self, node: &Node<'pr>) -> Option<CallNode<'pr>> {
        let call = node.as_call_node()?;
        (literal_block(&call).is_none()
            && !call.is_safe_navigation()
            && !(self.fold && signed_numeric(&call).is_some()))
        .then_some(call)
    }

    /// `def_modifier?` on a send (possibly a block's); a nested modifier must
    /// be a Parser `send`.
    fn def_modifier(&self, call: &CallNode<'_>) -> bool {
        if call.is_safe_navigation() || call.receiver().is_some() {
            return false;
        }
        let Some(arg) = parser_args(call.arguments(), call.block())
            .into_iter()
            .next()
        else {
            return false;
        };
        if arg.as_def_node().is_some() {
            return true;
        }
        self.parser_send(&arg)
            .is_some_and(|c| self.def_modifier(&c))
    }

    /// `node_visibility_from_visibility_block`: the last bare visibility
    /// modifier among the left siblings, or `public`.
    fn block_visibility(&self, b: &Body<'_>, r: Ref) -> &'static str {
        b.groups[r.0][..r.1]
            .iter()
            .rev()
            .find_map(|s| self.visibility_block(s))
            .unwrap_or("public")
    }

    /// `node_visibility` of a `def` sibling: an inline modifier naming it
    /// among the right siblings, else the visibility block.
    fn def_visibility(&self, b: &Body<'_>, r: Ref, name: &str) -> &'static str {
        b.groups[r.0][r.1 + 1..]
            .iter()
            .rev()
            .find_map(|s| self.modifier_naming(s, VISIBILITY_SCOPES, name))
            .unwrap_or_else(|| self.block_visibility(b, r))
    }

    /// `class_method_category`
    fn class_method_category(&self, b: &Body<'_>, r: Ref, name: &str) -> String {
        b.groups[r.0][r.1 + 1..]
            .iter()
            .rev()
            .find_map(|s| {
                self.modifier_naming(s, &["private_class_method", "public_class_method"], name)
            })
            .map_or("public_class_methods".to_string(), |m| format!("{m}s"))
    }

    /// `visibility_block?`: `(send nil? VISIBILITY_SCOPES)`.
    fn visibility_block(&self, node: &Node<'_>) -> Option<&'static str> {
        let call = self.parser_send(node)?;
        if call.receiver().is_some() || !parser_args(call.arguments(), call.block()).is_empty() {
            return None;
        }
        let name = call.name().as_slice();
        VISIBILITY_SCOPES
            .iter()
            .copied()
            .find(|s| s.as_bytes() == name)
    }

    /// `(send nil? NAMES <(sym %method_name) ...>)`: the modifier's name.
    fn modifier_naming(
        &self,
        node: &Node<'_>,
        names: &[&'static str],
        method_name: &str,
    ) -> Option<&'static str> {
        let call = self.parser_send(node)?;
        if call.receiver().is_some() {
            return None;
        }
        let name = names
            .iter()
            .copied()
            .find(|s| s.as_bytes() == call.name().as_slice())?;
        parser_args(call.arguments(), call.block())
            .iter()
            .any(|a| {
                a.as_symbol_node()
                    .is_some_and(|s| s.unescaped() == method_name.as_bytes())
            })
            .then_some(name)
    }

    /// `ignore?`
    fn ignore(&self, b: &Body<'_>, r: Ref, classification: Option<&str>) -> bool {
        match classification {
            None => true,
            Some(c) => c.ends_with('=') || self.index(c).is_none() || self.private_constant(b, r),
        }
    }

    /// `dynamic_constant?`
    fn dynamic_constant(&self, node: &Node<'_>) -> bool {
        let Some(w) = node.as_constant_write_node() else {
            return false;
        };
        let Some(call) = self.parser_send(&w.value()) else {
            return false;
        };
        !(call.name().as_slice() == b"freeze"
            && call
                .receiver()
                .is_some_and(|r| recursive_basic_literal(&r, self.fold)))
    }

    /// `insertion_anchor`
    fn insertion_anchor(&self, b: &Body<'_>, r: Ref) -> Option<Ref> {
        let index = self.index(b.class[r.0][r.1].as_deref()?)?;
        self.movable_span(b, r).find(|&s| {
            let c = b.class[s.0][s.1].as_deref();
            !self.ignore(b, s, c) && c.and_then(|c| self.index(c)).is_some_and(|i| i > index)
        })
    }

    /// `movable_group`
    fn movable_group(&self, b: &Body<'_>, r: Ref) -> Vec<Ref> {
        let classification = b.class[r.0][r.1].as_deref();
        let mut group = vec![r];
        for i in r.1 + 1..b.groups[r.0].len() {
            let s = (r.0, i);
            if b.class[s.0][s.1].as_deref() != classification {
                break;
            }
            if self.ignore(b, s, classification) || self.dynamic_constant(b.node(s)) {
                break;
            }
            group.push(s);
        }
        group
    }

    /// `movable_span`: the left siblings after the last barrier.
    fn movable_span(&self, b: &Body<'_>, r: Ref) -> impl Iterator<Item = Ref> {
        let left = &b.groups[r.0][..r.1];
        let start = left
            .iter()
            .rposition(|s| self.barrier(b, r, s))
            .map_or(0, |i| i + 1);
        (start..r.1).map(move |i| (r.0, i))
    }

    /// `barrier?`
    fn barrier(&self, b: &Body<'_>, r: Ref, sibling: &Node<'_>) -> bool {
        self.dynamic_constant(sibling)
            || (self.visibility_dependent(b, r) && self.visibility_block(sibling).is_some())
    }

    /// `visibility_dependent?`
    fn visibility_dependent(&self, b: &Body<'_>, r: Ref) -> bool {
        let node = b.node(r);
        if node.as_def_node().is_some_and(|d| d.receiver().is_none()) {
            return true;
        }
        let Some(call) = self.parser_send(node) else {
            return false;
        };
        if self.def_modifier(&call) {
            return false;
        }
        let name = String::from_utf8_lossy(call.name().as_slice()).into_owned();
        let key = self.categorized(&name);
        VISIBILITY_SCOPES
            .iter()
            .any(|v| self.index(&format!("{v}_{key}")).is_some())
    }

    /// `private_constant?`
    fn private_constant(&self, b: &Body<'_>, r: Ref) -> bool {
        let Some(w) = b.node(r).as_constant_write_node() else {
            return false;
        };
        let name = w.name().as_slice();
        b.groups[r.0].iter().any(|s| {
            self.parser_send(s).is_some_and(|c| {
                c.name().as_slice() == b"private_constant"
                    && parser_args(c.arguments(), c.block())
                        .iter()
                        .any(|a| a.as_symbol_node().is_some_and(|s| s.unescaped() == name))
            })
        })
    }

    // Positions, as upstream's line arithmetic.

    /// 1-based line of a byte.
    fn line(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte) + 1
    }

    /// The node's Parser range (its Prism location).
    fn range(&self, node: &Node<'_>) -> (usize, usize) {
        let l = node.location();
        (l.start() as usize, l.end() as usize)
    }

    /// `end_position_for`'s line: the node's last line or its last heredoc's
    /// terminator line.
    fn end_line(&self, node: &Node<'_>) -> usize {
        let mut h = HeredocEnds { ends: vec![] };
        h.visit(node);
        let last = self.line(node.location().end() as usize);
        h.ends
            .into_iter()
            .map(|e| self.line(e))
            .fold(last, usize::max)
    }

    /// `begin_pos_with_comment`'s line: the first whole-line comment of the
    /// comment lines directly above the node, or the node's first line.
    fn begin_line_with_comment(&self, node: &Node<'_>) -> usize {
        let first = self.line(node.location().start() as usize);
        let mut first_comment = None;
        for line in (1..first).rev() {
            if !self.comment_lines.contains(&line) {
                break;
            }
            if self.whole_line_comment_at_line(line) {
                first_comment = Some(line);
            }
        }
        first_comment.unwrap_or(first)
    }

    /// `source_range_with_comment`: from the line break before the first
    /// line (-1 on line 1) to the end of the last line.
    fn range_with_comment(&self, node: &Node<'_>) -> (i64, usize) {
        let begin = self.line_break_before(self.begin_line_with_comment(node));
        (begin, self.line_end(self.end_line(node)))
    }

    /// `buffer.line_range(line).begin_pos - 1`, at the CR of a CRLF.
    fn line_break_before(&self, line: usize) -> i64 {
        if line <= 1 {
            return -1;
        }
        let raw = &self.file.source.raw;
        let start = self.file.source.line_index().line_start(line - 1);
        if start >= 2 && raw[start - 2] == b'\r' {
            (start - 2) as i64
        } else {
            (start - 1) as i64
        }
    }

    /// `buffer.line_range(line).end_pos`
    fn line_end(&self, line: usize) -> usize {
        let start = self.file.source.line_index().line_start(line - 1);
        line_end_of(&self.file.source.raw, start)
    }

    /// `buffer.line_for_position` of a range begin from
    /// [`Self::line_break_before`] (0 for -1).
    fn line_for_position(&self, pos: i64) -> i64 {
        if pos < 0 {
            return 0;
        }
        self.line(pos as usize) as i64
    }

    /// `buffer.source_line(line).blank?`: `source_lines.fetch(line - 1)`,
    /// which counts a negative index from the end and raises past it.
    fn source_line_blank(&self, line: i64) -> Result<bool, Raise> {
        let src = self.file.source;
        let n = src.line_count() as i64;
        let idx = line - 1;
        if idx < -n || idx >= n {
            return Err(Raise::index_error(format!(
                "index {idx} outside of array bounds: {}...{n}",
                -n
            )));
        }
        let line0 = if idx < 0 { n + idx } else { idx } as usize;
        let start = src.line_index().line_start(line0);
        let end = line_end_of(&src.raw, start);
        // `String#blank?`: `lstrip` removes NUL and ASCII whitespace.
        Ok(src.raw[start..end]
            .iter()
            .all(|&c| matches!(c, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')))
    }

    /// `whole_line_comment_at_line?`: `/\A\s*#/` on the line.
    fn whole_line_comment_at_line(&self, line: usize) -> bool {
        let src = self.file.source;
        if line == 0 || line > src.line_count() {
            return false;
        }
        let start = src.line_index().line_start(line - 1);
        let end = line_end_of(&src.raw, start);
        src.raw[start..end]
            .iter()
            .find(|&&c| !matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'))
            == Some(&b'#')
    }
}

/// `heredocs(node)`: the terminator positions of the heredocs in a node.
struct HeredocEnds {
    ends: Vec<usize>,
}

impl HeredocEnds {
    fn check(&mut self, opening: Option<Location<'_>>, closing: Option<Location<'_>>) {
        if let (Some(o), Some(c)) = (opening, closing)
            && o.as_slice().starts_with(b"<<")
        {
            self.ends.push(c.start() as usize);
        }
    }
}

impl<'pr> Visit<'pr> for HeredocEnds {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.check(node.opening_loc(), node.closing_loc());
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.check(Some(node.opening_loc()), Some(node.closing_loc()));
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.check(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.check(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

/// rubocop-ast's `recursive_basic_literal?` on the Parser node for `node`
/// (as `Lint/DuplicateHashKey` replays it).
fn recursive_basic_literal(node: &Node<'_>, fold: bool) -> bool {
    const METHODS: &[&[u8]] = &[
        b"==", b"===", b"!=", b"<=", b">=", b">", b"<", b"*", b"!", b"<=>",
    ];
    let all =
        |list: ruby_prism::NodeList<'_>| list.iter().all(|n| recursive_basic_literal(&n, fold));
    let parts = |list: ruby_prism::NodeList<'_>| {
        list.iter().all(|p| {
            if p.as_string_node().is_some() {
                true
            } else if let Some(e) = p.as_embedded_statements_node() {
                e.statements().is_none_or(|s| all(s.body()))
            } else {
                // `#@a` is the variable itself.
                p.as_embedded_variable_node().is_none() && recursive_basic_literal(&p, fold)
            }
        })
    };
    if let Some(c) = node.as_call_node() {
        if fold && signed_numeric(&c).is_some() {
            return true;
        }
        literal_block(&c).is_none()
            && !c.is_safe_navigation()
            && METHODS.contains(&c.name().as_slice())
            && c.receiver()
                .is_some_and(|r| recursive_basic_literal(&r, fold))
            && parser_args(c.arguments(), c.block())
                .iter()
                .all(|a| recursive_basic_literal(a, fold))
    } else if let Some(n) = node.as_and_node() {
        recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
    } else if let Some(n) = node.as_or_node() {
        recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
    } else if let Some(n) = node.as_interpolated_string_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_symbol_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_x_string_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_regular_expression_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_array_node() {
        all(n.elements())
    } else if let Some(n) = node.as_hash_node() {
        all(n.elements())
    } else if let Some(n) = node.as_keyword_hash_node() {
        all(n.elements())
    } else if let Some(n) = node.as_assoc_node() {
        recursive_basic_literal(&n.key(), fold) && recursive_basic_literal(&n.value(), fold)
    } else if let Some(n) = node.as_range_node() {
        n.left().is_none_or(|l| recursive_basic_literal(&l, fold))
            && n.right().is_none_or(|r| recursive_basic_literal(&r, fold))
    } else if let Some(n) = node.as_parentheses_node() {
        n.body().is_none_or(|b| match b.as_statements_node() {
            Some(s) => all(s.body()),
            None => recursive_basic_literal(&b, fold),
        })
    } else {
        node.as_string_node().is_some()
            || node.as_x_string_node().is_some()
            || node.as_regular_expression_node().is_some()
            || node.as_symbol_node().is_some()
            || node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_nil_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
    }
}
