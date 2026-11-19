//! `Style/BlockDelimiters`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works on the Parser gem's AST, so most of this
//! file reconstructs Parser's view of a Prism node:
//!
//! * A Parser `block`/`numblock`/`itblock` is a Prism `CallNode` whose
//!   `block` is a `BlockNode`, a `LambdaNode` (`(send nil :lambda)`), or a
//!   `SuperNode`/`ForwardingSuperNode` with a `BlockNode`. Its range is the
//!   Prism node's; the offense is at the opening `{`/`do`. `multiline?` is
//!   whether the opening and the closing are on different lines.
//! * Parser visits a block before its send, pre-order, and `ignore_node` /
//!   `part_of_ignored_node?` are position-based, so the walk is pre-order
//!   too: `on_block` then `on_send` for the same Prism call.
//! * Parents (`return_value_used?`, `return_value_of_scope?`, `chained?`,
//!   `collection_of_for_loop?`, `loop_condition?`) are found on a stack of
//!   Prism ancestors: `StatementsNode`, `ArgumentsNode`, `ElseNode` and the
//!   like are not Parser nodes, a multi-statement body is a Parser `begin`
//!   (except directly in a `kwbegin`), parentheses and `#{}` are `begin`s.
//!   `parent.children.last == node` is structural in Parser; it is
//!   approximated by identity or equal source text.
//! * `ignore_node(node)` after an offense runs inside the corrector block,
//!   which upstream only yields when the offense's lines are not disabled by
//!   a directive; hence `FileContext::comment_config`.
//! * Corrections are built with a port of Parser's `TreeRewriter` action
//!   tree, so the edit list is `as_replacements` exactly.

use crate::directives::{Comment, CommentConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::LineIndex;
use ruby_prism::{
    ArgumentsNode, BlockArgumentNode, BlockNode, CallNode, ConstantPathNode, ElseNode, EnsureNode,
    LocalVariableTargetNode, Node, ParametersNode, RescueNode, SplatNode, StatementsNode, Visit,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/BlockDelimiters";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&BlockDelimiters),
    notes: "all four styles native; `parent.children.last == node` (semantic) approximated by identity or equal source",
};

const ALWAYS_BRACES_MESSAGE: &str = "Prefer `{...}` over `do...end` for blocks.";

static DIRECTIVE: crate::config::regex::Lazy = crate::config::regex::Lazy::new(
    r"#\s*rubocop\s*:\s*((?:disable-next|enable-next|todo-next|disable|enable|todo|push|next|pop))\b",
);

/// `OPERATOR_METHODS` of rubocop-ast.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    LineCountBased,
    Semantic,
    BracesForChaining,
    AlwaysBraces,
}

pub struct BlockDelimiters;

pub struct Configured {
    pub style: Style,
    pub allowed_methods: Vec<String>,
    pub allowed_patterns: Vec<onig::Regex>,
    pub braces_required: Vec<String>,
    pub procedural: Vec<String>,
    pub functional: Vec<String>,
    pub braces_on_procedural_one_liners: bool,
}

impl super::NativeCop for BlockDelimiters {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        let style = match cop_config.get("EnforcedStyle").and_then(Value::as_str) {
            Some("line_count_based") => Style::LineCountBased,
            Some("semantic") => Style::Semantic,
            Some("braces_for_chaining") => Style::BracesForChaining,
            Some("always_braces") => Style::AlwaysBraces,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        // `Array(cop_config.fetch(key, []))`.
        let list = |key: &str| -> Vec<Value> {
            cop_config.get(key).map(Value::to_array).unwrap_or_default()
        };
        let strings = |vals: &[Value]| -> Vec<String> {
            // `include?(name.to_s)`: only strings can match.
            vals.iter()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect()
        };
        let allowed = list("AllowedMethods");
        let deprecated: Vec<Value> = list("IgnoredMethods")
            .into_iter()
            .chain(list("ExcludedMethods"))
            .collect();
        let deprecated_regexp = deprecated.iter().any(|v| matches!(v, Value::Regexp(_)));
        let mut allowed_methods = strings(&allowed);
        let mut pattern_values: Vec<Value> = list("AllowedPatterns")
            .into_iter()
            .chain(list("IgnoredPatterns"))
            .collect();
        if deprecated_regexp {
            pattern_values.extend(deprecated);
        } else {
            allowed_methods.extend(strings(&deprecated));
        }
        let mut allowed_patterns = vec![];
        for v in &pattern_values {
            let re = match v {
                Value::Str(s) => crate::config::regex::compile(s, 0),
                Value::Regexp(r) => crate::config::regex::compile(&r.source, r.options),
                _ => return Err("unsupported AllowedPatterns entry".into()),
            };
            allowed_patterns.push(re.map_err(|e| format!("AllowedPatterns: {e}"))?);
        }
        let braces_required = match cop_config.get("BracesRequiredMethods") {
            None => vec![],
            Some(Value::Array(a)) => strings(a),
            Some(_) => return Err("unsupported BracesRequiredMethods".into()),
        };
        // `cop_config[key].to_set(&:to_sym)`, only read by `semantic`.
        let symbols = |key: &str| -> Result<Vec<String>, String> {
            match cop_config.get(key) {
                Some(Value::Array(a)) => a
                    .iter()
                    .map(|v| match v {
                        Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
                        _ => Err(format!("unsupported {key} entry")),
                    })
                    .collect(),
                _ if style != Style::Semantic => Ok(vec![]),
                _ => Err(format!("unsupported {key}")),
            }
        };
        Ok(Box::new(Configured {
            style,
            allowed_methods,
            allowed_patterns,
            braces_required,
            procedural: symbols("ProceduralMethods")?,
            functional: symbols("FunctionalMethods")?,
            braces_on_procedural_one_liners: cop_config
                .get("AllowBracesOnProceduralOneLiners")
                .is_some_and(Value::truthy),
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments = crate::directives::comments(file.parse);
        check(
            &file.source.raw,
            file.source.line_index(),
            &file.parse.node(),
            &comments,
            self,
            file.comment_config,
            file.config.target_ruby_version() >= 3.4,
        )
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    src: &[u8],
    lines: &LineIndex,
    root: &Node<'_>,
    comments: &[Comment],
    cfg: &Configured,
    cc: Option<&CommentConfig>,
    itblocks: bool,
) -> Vec<Offense> {
    let mut by_line = HashMap::new();
    for c in comments {
        by_line.insert(lines.line_of(c.begin), *c);
    }
    let mut w = Walker {
        cfg,
        src,
        lines,
        cc,
        comments: by_line,
        itblocks,
        stack: vec![],
        ignored: vec![],
        offenses: vec![],
    };
    w.visit(root);
    w.offenses
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc_range(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// The same Prism node (same type, same range).
fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && range(a) == range(b)
}

fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}

/// A Parser block, as the cop needs it.
struct Blk<'pr> {
    start: usize,
    end: usize,
    open: (usize, usize),
    close: (usize, usize),
    braces: bool,
    multiline: bool,
    body: Option<Node<'pr>>,
    name: &'pr [u8],
    /// `send_node.arguments?`
    args: bool,
    /// `send_node.parenthesized?`
    parenthesized: bool,
}

/// What a Parser parent is, as far as the cop cares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Nil,
    /// `begin` (parentheses, `#{}`, a multi-statement body).
    Begin,
    Assign,
    /// `send`/`csend`.
    Call,
    Cond,
    OpKeyword,
    Array,
    Range,
    For,
    Other,
}

#[derive(Clone, Copy, Debug)]
enum Up {
    None,
    /// The `begin` is the Prism node at this stack index.
    Node(usize),
    /// The `begin` is the `StatementsNode` at this index.
    Slot(usize),
}

#[derive(Clone, Copy, Debug)]
struct PInfo {
    kind: Kind,
    /// `parent.children.last == node`
    last: bool,
    /// The node is the parent's receiver (`Call`) or collection (`For`).
    receiver: bool,
    up: Up,
}

impl PInfo {
    fn new(kind: Kind) -> PInfo {
        PInfo {
            kind,
            last: false,
            receiver: false,
            up: Up::None,
        }
    }
    fn last(kind: Kind, last: bool) -> PInfo {
        PInfo {
            last,
            ..PInfo::new(kind)
        }
    }
}

struct Walker<'a, 'pr> {
    cfg: &'a Configured,
    src: &'a [u8],
    lines: &'a LineIndex,
    cc: Option<&'a CommentConfig>,
    comments: HashMap<usize, Comment>,
    itblocks: bool,
    stack: Vec<Node<'pr>>,
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

macro_rules! typed_visit {
    ($name:ident, $default:ident, $ty:ident) => {
        fn $name(&mut self, node: &$ty<'pr>) {
            let pushed = self.push_if_new(node.as_node());
            ruby_prism::$default(self, node);
            if pushed {
                self.stack.pop();
            }
        }
    };
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
        self.process(self.stack.len() - 1);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    // Typed children are visited without the enter/leave hooks; keep them
    // on the stack anyway. (`MatchWriteNode#call` lands here without being
    // processed, which is right: Parser's `match_with_lvasgn` is no send.)
    typed_visit!(visit_statements_node, visit_statements_node, StatementsNode);
    typed_visit!(visit_arguments_node, visit_arguments_node, ArgumentsNode);
    typed_visit!(visit_block_node, visit_block_node, BlockNode);
    typed_visit!(visit_else_node, visit_else_node, ElseNode);
    typed_visit!(visit_ensure_node, visit_ensure_node, EnsureNode);
    typed_visit!(visit_rescue_node, visit_rescue_node, RescueNode);
    typed_visit!(visit_parameters_node, visit_parameters_node, ParametersNode);
    typed_visit!(
        visit_block_argument_node,
        visit_block_argument_node,
        BlockArgumentNode
    );
    typed_visit!(visit_call_node, visit_call_node, CallNode);
    typed_visit!(
        visit_constant_path_node,
        visit_constant_path_node,
        ConstantPathNode
    );
    typed_visit!(
        visit_local_variable_target_node,
        visit_local_variable_target_node,
        LocalVariableTargetNode
    );
    typed_visit!(visit_splat_node, visit_splat_node, SplatNode);
}

/// The block-like Prism node's `BlockNode` parameters, if it is a Parser
/// block: `Some(params)`.
fn block_params<'pr>(n: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    if let Some(c) = n.as_call_node() {
        return c.block()?.as_block_node().map(|b| b.parameters());
    }
    if let Some(l) = n.as_lambda_node() {
        return Some(l.parameters());
    }
    if let Some(s) = n.as_super_node() {
        return s.block()?.as_block_node().map(|b| b.parameters());
    }
    if let Some(s) = n.as_forwarding_super_node() {
        return s.block().map(|b| b.parameters());
    }
    None
}

impl<'a, 'pr> Walker<'a, 'pr> {
    fn push_if_new(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|top| same(top, &node)) {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn line(&self, pos: usize) -> usize {
        self.lines.line_of(pos)
    }

    fn process(&mut self, i: usize) {
        if let Some(blk) = self.block_info(&self.stack[i]) {
            self.on_block(i, &blk);
        }
        self.on_send(i);
    }

    fn block_info(&self, n: &Node<'pr>) -> Option<Blk<'pr>> {
        let (start, end) = range(n);
        let (open, close, body, name, args, parenthesized) = if let Some(c) = n.as_call_node() {
            let b = c.block()?.as_block_node()?;
            (
                b.opening_loc(),
                b.closing_loc(),
                b.body(),
                c.name().as_slice(),
                c.arguments().is_some(),
                c.closing_loc().is_some_and(|l| l.as_slice() == b")"),
            )
        } else if let Some(l) = n.as_lambda_node() {
            (
                l.opening_loc(),
                l.closing_loc(),
                l.body(),
                &b"lambda"[..],
                false,
                false,
            )
        } else if let Some(s) = n.as_super_node() {
            let b = s.block()?.as_block_node()?;
            (
                b.opening_loc(),
                b.closing_loc(),
                b.body(),
                &b"super"[..],
                s.arguments().is_some(),
                s.rparen_loc().is_some(),
            )
        } else {
            let b = n.as_forwarding_super_node()?.block()?;
            (
                b.opening_loc(),
                b.closing_loc(),
                b.body(),
                &b"super"[..],
                false,
                false,
            )
        };
        let open = loc_range(&open);
        let close = loc_range(&close);
        Some(Blk {
            start,
            end,
            open,
            close,
            braces: &self.src[close.0..close.1] == b"}",
            multiline: self.line(open.0) != self.line(close.0),
            body,
            name,
            args,
            parenthesized,
        })
    }

    /// Parser `block_type?` (not `numblock`/`itblock`).
    fn plain_block(&self, n: &Node<'pr>) -> bool {
        match block_params(n) {
            None => false,
            Some(None) => true,
            Some(Some(p)) => {
                p.as_numbered_parameters_node().is_none()
                    && !(self.itblocks && p.as_it_parameters_node().is_some())
            }
        }
    }

    // ---- on_send ----------------------------------------------------------

    fn on_send(&mut self, i: usize) {
        let n = &self.stack[i];
        let (args, block_pass, parenthesized, name): (Vec<Node<'pr>>, bool, bool, &[u8]) =
            if let Some(c) = n.as_call_node() {
                (
                    c.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    c.block()
                        .is_some_and(|b| b.as_block_argument_node().is_some()),
                    c.closing_loc().is_some_and(|l| l.as_slice() == b")"),
                    c.name().as_slice(),
                )
            } else if let Some(s) = n.as_super_node() {
                (
                    s.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    s.block()
                        .is_some_and(|b| b.as_block_argument_node().is_some()),
                    s.rparen_loc().is_some(),
                    b"super",
                )
            } else if let Some(y) = n.as_yield_node() {
                (
                    y.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    false,
                    y.rparen_loc().is_some(),
                    b"yield",
                )
            } else if let Some(w) = n.as_index_operator_write_node() {
                (
                    w.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    w.block().is_some(),
                    false,
                    b"[]",
                )
            } else if let Some(w) = n.as_index_or_write_node() {
                (
                    w.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    w.block().is_some(),
                    false,
                    b"[]",
                )
            } else if let Some(w) = n.as_index_and_write_node() {
                (
                    w.arguments()
                        .map(|a| a.arguments().iter().collect())
                        .unwrap_or_default(),
                    w.block().is_some(),
                    false,
                    b"[]",
                )
            } else {
                return;
            };
        if args.is_empty() && !block_pass {
            return;
        }
        if parenthesized {
            return;
        }
        // assignment_method?
        if name.ends_with(b"=") && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=") {
            return;
        }
        // single_argument_operator_method?
        if OPERATOR_METHODS.contains(&name)
            && args.len() + usize::from(block_pass) == 1
            && args.first().is_some_and(|a| self.plain_block(a))
        {
            return;
        }
        let mut found = vec![];
        for a in &args {
            get_blocks(a, &mut found);
        }
        self.ignored.extend(found);
    }

    // ---- on_block ---------------------------------------------------------

    fn on_block(&mut self, i: usize, blk: &Blk<'pr>) {
        if self
            .ignored
            .iter()
            .any(|&(b, e)| b <= blk.start && e >= blk.end)
        {
            return;
        }
        if self.proper_block_style(i, blk) {
            return;
        }
        let message = self.message(i, blk);
        let disabled = self
            .cc
            .is_some_and(|c| c.offense_disabled(COP_NAME, blk.open.0, blk.open.1));
        let edits = self.autocorrect(i, blk);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: blk.open.0,
            end: blk.open.1,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
        if !disabled {
            self.ignored.push((blk.start, blk.end));
        }
    }

    fn braces_required_method(&self, name: &str) -> bool {
        self.cfg.braces_required.iter().any(|m| m == name)
    }

    fn message(&self, i: usize, blk: &Blk<'pr>) -> String {
        let name = String::from_utf8_lossy(blk.name);
        if self.braces_required_method(&name) {
            return format!("Brace delimiters `{{...}}` required for '{name}' method.");
        }
        match self.cfg.style {
            Style::LineCountBased => {
                if blk.multiline {
                    "Avoid using `{...}` for multi-line blocks."
                } else {
                    "Prefer `{...}` over `do...end` for single-line blocks."
                }
            }
            Style::Semantic => {
                if blk.braces {
                    "Prefer `do...end` over `{...}` for procedural blocks."
                } else {
                    "Prefer `{...}` over `do...end` for functional blocks."
                }
            }
            Style::BracesForChaining => {
                if blk.multiline {
                    if self.chained(i) {
                        "Prefer `{...}` over `do...end` for multi-line chained blocks."
                    } else {
                        "Prefer `do...end` for multi-line blocks without chaining."
                    }
                } else {
                    "Prefer `{...}` over `do...end` for single-line blocks."
                }
            }
            Style::AlwaysBraces => ALWAYS_BRACES_MESSAGE,
        }
        .to_string()
    }

    fn proper_block_style(&self, i: usize, blk: &Blk<'pr>) -> bool {
        if self.require_do_end(blk) {
            return true;
        }
        if self.collection_of_for_loop(i) {
            return true;
        }
        let name = String::from_utf8_lossy(blk.name);
        if self.cfg.allowed_methods.iter().any(|m| *m == name) {
            return true;
        }
        if self
            .cfg
            .allowed_patterns
            .iter()
            .any(|re| re.find(&name).is_some())
        {
            return true;
        }
        if self.braces_required_method(&name) {
            return blk.braces;
        }
        match self.cfg.style {
            Style::LineCountBased => blk.multiline ^ blk.braces,
            Style::Semantic => {
                if blk.braces {
                    self.cfg.functional.iter().any(|m| *m == name)
                        || self.return_value_used(i)
                        || self.return_value_of_scope(i)
                        || (self.cfg.braces_on_procedural_one_liners && !blk.multiline)
                } else {
                    self.cfg.procedural.iter().any(|m| *m == name) || !self.return_value_used(i)
                }
            }
            Style::BracesForChaining => {
                if blk.multiline {
                    if self.chained(i) {
                        blk.braces
                    } else {
                        !blk.braces
                    }
                } else {
                    blk.braces
                }
            }
            Style::AlwaysBraces => blk.braces,
        }
    }

    fn require_do_end(&self, blk: &Blk<'pr>) -> bool {
        if blk.braces || blk.multiline {
            return false;
        }
        let Some(body) = &blk.body else {
            return false;
        };
        let Some(b) = body.as_begin_node() else {
            // A lone modifier rescue is a Parser `rescue`, but a modifier one.
            return false;
        };
        if b.begin_keyword_loc().is_some() {
            return false;
        }
        if b.ensure_clause().is_some() {
            return true;
        }
        let Some(rescue) = b.rescue_clause() else {
            return false;
        };
        // !modifier_rescue?
        let modifier = b.statements().is_some()
            && b.else_clause().and_then(|e| e.statements()).is_none()
            && rescue.subsequent().is_none()
            && rescue.exceptions().iter().next().is_none()
            && rescue.reference().is_none();
        !modifier
    }

    fn collection_of_for_loop(&self, i: usize) -> bool {
        i > 0
            && self.stack[i - 1]
                .as_for_node()
                .is_some_and(|f| same(&f.collection(), &self.stack[i]))
    }

    // ---- Parser parents ---------------------------------------------------

    /// The Parser parent of the Parser node that `stack[i]` is.
    fn parser_parent(&self, i: usize) -> PInfo {
        if i == 0 {
            return PInfo::new(Kind::Nil);
        }
        if let Some(s) = self.stack[i - 1].as_statements_node() {
            let body: Vec<Node> = s.body().iter().collect();
            if body.len() > 1 {
                let last = body
                    .last()
                    .is_some_and(|l| self.same_or_equal(l, &self.stack[i]));
                let owner = i.checked_sub(2).map(|k| &self.stack[k]);
                return match owner {
                    Some(o)
                        if o.as_parentheses_node().is_some()
                            || o.as_embedded_statements_node().is_some() =>
                    {
                        PInfo {
                            up: Up::Node(i - 2),
                            ..PInfo::last(Kind::Begin, last)
                        }
                    }
                    Some(o)
                        if o.as_begin_node().is_some_and(|b| {
                            b.begin_keyword_loc().is_some()
                                && b.rescue_clause().is_none()
                                && b.ensure_clause().is_none()
                        }) =>
                    {
                        PInfo::last(Kind::Other, last)
                    }
                    _ => PInfo {
                        up: Up::Slot(i - 1),
                        ..PInfo::last(Kind::Begin, last)
                    },
                };
            }
            return self.slot_parent(i - 1);
        }
        self.slot_parent(i)
    }

    fn same_or_equal(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        if same(a, b) {
            return true;
        }
        let (ab, ae) = range(a);
        let (bb, be) = range(b);
        std::mem::discriminant(a) == std::mem::discriminant(b)
            && self.src[ab..ae] == self.src[bb..be]
    }

    /// The Parser parent of the value in the slot `stack[k]` of `stack[k-1]`.
    fn slot_parent(&self, k: usize) -> PInfo {
        if k == 0 {
            return PInfo::new(Kind::Nil);
        }
        let c = &self.stack[k];
        let p = &self.stack[k - 1];
        let is = |n: Option<Node<'_>>| n.is_some_and(|n| same(&n, c));
        let is_stmts = |s: Option<StatementsNode<'_>>| s.is_some_and(|s| same(&s.as_node(), c));
        match p {
            Node::ProgramNode { .. } => PInfo::new(Kind::Nil),
            Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. } => PInfo {
                up: Up::Node(k - 1),
                ..PInfo::last(Kind::Begin, true)
            },
            Node::ArgumentsNode { .. } => {
                let a = p.as_arguments_node().unwrap();
                let args: Vec<Node> = a.arguments().iter().collect();
                let owner = k.checked_sub(2).map(|j| &self.stack[j]);
                let block_pass = owner.is_some_and(|o| {
                    o.as_call_node().is_some_and(|c| {
                        c.block()
                            .is_some_and(|b| b.as_block_argument_node().is_some())
                    }) || o.as_super_node().is_some_and(|c| {
                        c.block()
                            .is_some_and(|b| b.as_block_argument_node().is_some())
                    })
                });
                let last = !block_pass && args.last().is_some_and(|l| self.same_or_equal(l, c));
                match owner {
                    Some(o) if o.as_call_node().is_some() => {
                        let in_match_write = k >= 3
                            && self.stack[k - 3]
                                .as_match_write_node()
                                .is_some_and(|m| same(&m.call().as_node(), o));
                        if in_match_write {
                            PInfo::last(Kind::Other, last)
                        } else {
                            PInfo::new(Kind::Call)
                        }
                    }
                    Some(
                        Node::IndexOperatorWriteNode { .. }
                        | Node::IndexOrWriteNode { .. }
                        | Node::IndexAndWriteNode { .. }
                        | Node::IndexTargetNode { .. },
                    ) => PInfo::new(Kind::Call),
                    _ => PInfo::last(Kind::Other, last),
                }
            }
            Node::CallNode { .. } => {
                let call = p.as_call_node().unwrap();
                if is(call.receiver()) {
                    PInfo {
                        receiver: true,
                        ..PInfo::new(Kind::Call)
                    }
                } else {
                    PInfo::new(Kind::Other)
                }
            }
            Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::CallTargetNode { .. }
            | Node::IndexTargetNode { .. } => {
                if is(op_write_receiver(p)) {
                    PInfo {
                        receiver: true,
                        ..PInfo::new(Kind::Call)
                    }
                } else {
                    PInfo::new(Kind::Assign)
                }
            }
            Node::BlockNode { .. } => {
                let b = p.as_block_node().unwrap();
                PInfo::last(Kind::Other, is(b.body()))
            }
            Node::LambdaNode { .. } => {
                let b = p.as_lambda_node().unwrap();
                PInfo::last(Kind::Other, is(b.body()))
            }
            Node::AssocNode { .. } => {
                let a = p.as_assoc_node().unwrap();
                PInfo::last(Kind::Other, same(&a.value(), c))
            }
            Node::AssocSplatNode { .. }
            | Node::SplatNode { .. }
            | Node::BlockArgumentNode { .. }
            | Node::DefinedNode { .. }
            | Node::PostExecutionNode { .. }
            | Node::PreExecutionNode { .. }
            | Node::EnsureNode { .. }
            | Node::OptionalParameterNode { .. }
            | Node::OptionalKeywordParameterNode { .. } => PInfo::last(Kind::Other, true),
            Node::ArrayNode { .. } => PInfo::new(Kind::Array),
            Node::RangeNode { .. } => PInfo::new(Kind::Range),
            Node::AndNode { .. } | Node::OrNode { .. } => PInfo::new(Kind::OpKeyword),
            Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CaseNode { .. }
            | Node::CaseMatchNode { .. } => PInfo::new(Kind::Cond),
            Node::WhileNode { .. } | Node::UntilNode { .. } => {
                let post = p.as_while_node().is_some_and(|w| w.is_begin_modifier())
                    || p.as_until_node().is_some_and(|w| w.is_begin_modifier());
                if post {
                    PInfo::new(Kind::Other)
                } else {
                    PInfo::new(Kind::Cond)
                }
            }
            Node::ElseNode { .. } => match k.checked_sub(2).map(|j| &self.stack[j]) {
                Some(Node::BeginNode { .. }) => PInfo::last(Kind::Other, true),
                Some(
                    Node::IfNode { .. }
                    | Node::UnlessNode { .. }
                    | Node::CaseNode { .. }
                    | Node::CaseMatchNode { .. },
                ) => PInfo::new(Kind::Cond),
                _ => PInfo::new(Kind::Other),
            },
            Node::WhenNode { .. } => PInfo::last(
                Kind::Other,
                is_stmts(p.as_when_node().unwrap().statements()),
            ),
            Node::InNode { .. } => {
                PInfo::last(Kind::Other, is_stmts(p.as_in_node().unwrap().statements()))
            }
            Node::ForNode { .. } => {
                let f = p.as_for_node().unwrap();
                PInfo {
                    kind: Kind::For,
                    last: is_stmts(f.statements()),
                    receiver: same(&f.collection(), c),
                    up: Up::None,
                }
            }
            Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. } => PInfo::new(Kind::Assign),
            Node::DefNode { .. } => PInfo::last(Kind::Other, is(p.as_def_node().unwrap().body())),
            Node::ClassNode { .. } => {
                PInfo::last(Kind::Other, is(p.as_class_node().unwrap().body()))
            }
            Node::ModuleNode { .. } => {
                PInfo::last(Kind::Other, is(p.as_module_node().unwrap().body()))
            }
            Node::SingletonClassNode { .. } => {
                PInfo::last(Kind::Other, is(p.as_singleton_class_node().unwrap().body()))
            }
            Node::BeginNode { .. } => {
                let b = p.as_begin_node().unwrap();
                let plain = b.rescue_clause().is_none() && b.ensure_clause().is_none();
                PInfo::last(Kind::Other, plain && is_stmts(b.statements()))
            }
            Node::RescueNode { .. } => {
                let r = p.as_rescue_node().unwrap();
                if r.exceptions().iter().any(|e| same(&e, c)) {
                    PInfo::new(Kind::Array)
                } else {
                    PInfo::last(Kind::Other, is_stmts(r.statements()))
                }
            }
            Node::RescueModifierNode { .. } => PInfo::last(
                Kind::Other,
                same(&p.as_rescue_modifier_node().unwrap().rescue_expression(), c),
            ),
            _ => PInfo::new(Kind::Other),
        }
    }

    fn up(&self, up: Up) -> PInfo {
        match up {
            Up::None => PInfo::new(Kind::Nil),
            Up::Node(k) => self.parser_parent(k),
            Up::Slot(k) => self.slot_parent(k),
        }
    }

    fn return_value_used(&self, i: usize) -> bool {
        let mut p = self.parser_parent(i);
        loop {
            match p.kind {
                Kind::Begin => p = self.up(p.up),
                Kind::Assign | Kind::Call => return true,
                _ => return false,
            }
        }
    }

    fn return_value_of_scope(&self, i: usize) -> bool {
        let p = self.parser_parent(i);
        match p.kind {
            Kind::Nil => false,
            Kind::Cond | Kind::OpKeyword | Kind::Array | Kind::Range => true,
            _ => p.last,
        }
    }

    fn chained(&self, i: usize) -> bool {
        let p = self.parser_parent(i);
        p.kind == Kind::Call && p.receiver
    }

    /// `loop_condition?`: in the condition of a `while`/`until`, below no
    /// block.
    fn loop_condition(&self, i: usize) -> bool {
        for j in (0..i).rev() {
            let p = &self.stack[j];
            let c = &self.stack[j + 1];
            if p.as_block_node().is_some() || p.as_lambda_node().is_some() {
                return false;
            }
            if block_params(p).is_some() {
                // Coming up from the send's receiver or arguments: the
                // Parser send is an ancestor, then its block.
                return false;
            }
            if let Some(w) = p.as_while_node()
                && !w.is_begin_modifier()
                && same(&w.predicate(), c)
            {
                return true;
            }
            if let Some(w) = p.as_until_node()
                && !w.is_begin_modifier()
                && same(&w.predicate(), c)
            {
                return true;
            }
        }
        false
    }

    /// The end of `end_of_chain(block.parent)` for a chained block at `i`.
    fn chain_end(&self, i: usize) -> usize {
        let mut j = i - 1;
        loop {
            let p = &self.stack[j];
            if let Some(call) = p.as_call_node() {
                let pi = self.parser_parent(j);
                if pi.kind == Kind::Call && pi.receiver && j > 0 {
                    j -= 1;
                    continue;
                }
                return call.location().end() as usize;
            }
            return virtual_send_end(p).unwrap_or_else(|| range(p).1);
        }
    }

    // ---- autocorrect ------------------------------------------------------

    fn autocorrect(&self, i: usize, blk: &Blk<'pr>) -> Vec<Edit> {
        if blk.braces {
            if self.loop_condition(i) {
                return vec![];
            }
        } else if blk.args && !blk.parenthesized {
            return vec![];
        }
        let mut rw = Rewriter::new(self.src.len());
        if blk.braces {
            self.replace_braces_with_do_end(i, blk, &mut rw);
        } else {
            self.replace_do_end_with_braces(blk, &mut rw);
        }
        rw.edits()
    }

    fn ws_before(&self, pos: usize) -> bool {
        let at = if pos == 0 {
            self.src.len().checked_sub(1)
        } else {
            Some(pos - 1)
        };
        at.and_then(|p| self.src.get(p)).is_some_and(|&b| is_ws(b))
    }

    fn ws_after(&self, pos: usize, len: usize) -> bool {
        self.src.get(pos + len).is_some_and(|&b| is_ws(b))
    }

    fn replace_braces_with_do_end(&self, i: usize, blk: &Blk<'pr>, rw: &mut Rewriter) {
        let (b, e) = (blk.open, blk.close);
        if !self.ws_before(b.0) {
            rw.insert_before(b, b" ");
        }
        if !self.ws_before(e.0) {
            rw.insert_before(e, b" ");
        }
        if !self.ws_after(b.0, 1) {
            rw.insert_after(b, b" ");
        }
        rw.replace(b, b"do");
        if let Some(comment) = self.comments.get(&self.line(e.0)) {
            self.move_comment_before_block(i, blk, comment, rw);
        }
        rw.replace(e, b"end");
    }

    fn move_comment_before_block(
        &self,
        i: usize,
        blk: &Blk<'pr>,
        comment: &Comment,
        rw: &mut Rewriter,
    ) {
        let text = comment.text(self.src);
        if DIRECTIVE.is_match(&String::from_utf8_lossy(text)) {
            return;
        }
        let r = if self.chained(i) {
            self.chain_end(i)
        } else {
            blk.close.1
        };
        let c = comment.begin;
        // source_range_before_comment
        let (pb, mut pe) = (r.min(c), r.max(c));
        while pe > pb && is_ws(self.src[pe - 1]) {
            pe -= 1;
        }
        // range_with_surrounding_space(comment, side: :right)
        let mut end = comment.end;
        while end < self.src.len() && matches!(self.src[end], b' ' | b'\t') {
            end += 1;
        }
        loop {
            if self.src.get(end) == Some(&b'\n') {
                end += 1;
            } else if self.src.get(end) == Some(&b'\r') && self.src.get(end + 1) == Some(&b'\n') {
                end += 2;
            } else {
                break;
            }
        }
        rw.replace((c, end), b"");
        // remove_trailing_whitespace
        let (tb, te) = (pe.min(c), pe.max(c));
        if te > tb && self.src[tb..te].iter().all(|&b| is_ws(b)) {
            rw.replace((tb, te), b"");
        }
        rw.insert_after((pb, pe), b"\n");
        let mut ins = text.to_vec();
        ins.push(b'\n');
        rw.insert_before((blk.start, blk.end), &ins);
    }

    fn replace_do_end_with_braces(&self, blk: &Blk<'pr>, rw: &mut Rewriter) {
        let (b, e) = (blk.open, blk.close);
        if !self.ws_after(b.0, 2) {
            rw.insert_after(b, b" ");
        }
        rw.replace(b, b"{");
        rw.replace(e, b"}");
        if !blk.multiline {
            return;
        }
        let Some(body) = &blk.body else {
            return;
        };
        let Some(body_range) = self.rescue_body_range(body) else {
            return;
        };
        // wrap_body_with_begin
        let mut ends = HeredocEnds {
            src: self.src,
            ends: vec![],
        };
        ends.visit(body);
        let mut body_end = body_range;
        for h in ends.ends {
            if h.1 > body_end.1 {
                body_end = h;
            }
        }
        rw.insert_before(body_range, b"begin\n");
        rw.insert_after(body_end, b"\nend");
    }

    /// The range of a block body that is a Parser `rescue`/`ensure`.
    fn rescue_body_range(&self, body: &Node<'pr>) -> Option<(usize, usize)> {
        if let Some(s) = body.as_statements_node() {
            let stmts: Vec<Node> = s.body().iter().collect();
            if stmts.len() == 1 && stmts[0].as_rescue_modifier_node().is_some() {
                return Some(range(&stmts[0]));
            }
            return None;
        }
        let b = body.as_begin_node()?;
        if b.begin_keyword_loc().is_some() {
            return None;
        }
        let rescue = b.rescue_clause();
        let ensure = b.ensure_clause();
        if rescue.is_none() && ensure.is_none() {
            return None;
        }
        let start = if let Some(s) = b.statements() {
            s.location().start() as usize
        } else if let Some(r) = &rescue {
            r.keyword_loc().start() as usize
        } else {
            ensure.as_ref()?.ensure_keyword_loc().start() as usize
        };
        let end = if let Some(en) = &ensure {
            match en.statements() {
                Some(s) => s.location().end() as usize,
                None => en.ensure_keyword_loc().end() as usize,
            }
        } else if let Some(el) = b.else_clause() {
            match el.statements() {
                Some(s) => s.location().end() as usize,
                None => el.else_keyword_loc().end() as usize,
            }
        } else {
            let mut r = rescue?;
            while let Some(next) = r.subsequent() {
                r = next;
            }
            self.resbody_end(&r)
        };
        Some((start, end))
    }

    fn resbody_end(&self, r: &RescueNode<'pr>) -> usize {
        if let Some(s) = r.statements() {
            return s.location().end() as usize;
        }
        let mut end = r.keyword_loc().end() as usize;
        for e in r.exceptions().iter() {
            end = end.max(range(&e).1);
        }
        if let Some(v) = r.reference() {
            end = end.max(range(&v).1);
        }
        // A `;` as the `then` token is part of the range (`then` is not).
        let mut p = end;
        while p < self.src.len() && matches!(self.src[p], b' ' | b'\t') {
            p += 1;
        }
        if self.src.get(p) == Some(&b';') {
            end = p + 1;
        }
        end
    }
}

/// The receiver of an op-assign or target node's Parser send.
fn op_write_receiver<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    match n {
        Node::CallOperatorWriteNode { .. } => n.as_call_operator_write_node()?.receiver(),
        Node::CallOrWriteNode { .. } => n.as_call_or_write_node()?.receiver(),
        Node::CallAndWriteNode { .. } => n.as_call_and_write_node()?.receiver(),
        Node::IndexOperatorWriteNode { .. } => n.as_index_operator_write_node()?.receiver(),
        Node::IndexOrWriteNode { .. } => n.as_index_or_write_node()?.receiver(),
        Node::IndexAndWriteNode { .. } => n.as_index_and_write_node()?.receiver(),
        Node::CallTargetNode { .. } => Some(n.as_call_target_node()?.receiver()),
        Node::IndexTargetNode { .. } => Some(n.as_index_target_node()?.receiver()),
        _ => None,
    }
}

/// Where the Parser send inside an op-assign or target node ends.
fn virtual_send_end(n: &Node<'_>) -> Option<usize> {
    let end = |l: Option<ruby_prism::Location<'_>>| l.map(|l| l.end() as usize);
    match n {
        Node::CallOperatorWriteNode { .. } => end(n.as_call_operator_write_node()?.message_loc()),
        Node::CallOrWriteNode { .. } => end(n.as_call_or_write_node()?.message_loc()),
        Node::CallAndWriteNode { .. } => end(n.as_call_and_write_node()?.message_loc()),
        Node::IndexOperatorWriteNode { .. } => {
            end(Some(n.as_index_operator_write_node()?.closing_loc()))
        }
        Node::IndexOrWriteNode { .. } => end(Some(n.as_index_or_write_node()?.closing_loc())),
        Node::IndexAndWriteNode { .. } => end(Some(n.as_index_and_write_node()?.closing_loc())),
        Node::CallTargetNode { .. } => end(Some(n.as_call_target_node()?.message_loc())),
        Node::IndexTargetNode { .. } => end(Some(n.as_index_target_node()?.closing_loc())),
        _ => None,
    }
}

/// `get_blocks`: the Parser blocks in a send argument whose binding would
/// change with the other delimiters.
fn get_blocks(n: &Node<'_>, out: &mut Vec<(usize, usize)>) {
    if block_params(n).is_some() {
        out.push(range(n));
        return;
    }
    match n {
        Node::CallNode { .. } => {
            let c = n.as_call_node().unwrap();
            if let Some(r) = c.receiver() {
                get_blocks(&r, out);
            }
            if let Some(a) = c.arguments() {
                for arg in a.arguments().iter() {
                    get_blocks(&arg, out);
                }
            }
        }
        Node::KeywordHashNode { .. } => {
            for e in n.as_keyword_hash_node().unwrap().elements().iter() {
                get_blocks(&e, out);
            }
        }
        Node::AssocNode { .. } => {
            let a = n.as_assoc_node().unwrap();
            get_blocks(&a.key(), out);
            get_blocks(&a.value(), out);
        }
        _ => {}
    }
}

/// `heredoc_end`s of the heredocs in a node.
struct HeredocEnds<'a> {
    src: &'a [u8],
    ends: Vec<(usize, usize)>,
}

impl HeredocEnds<'_> {
    fn add(&mut self, open: (usize, usize), close: Option<(usize, usize)>) {
        if !self.src[open.0..open.1].starts_with(b"<<") {
            return;
        }
        let Some((b, mut e)) = close else {
            return;
        };
        if e > b && self.src[e - 1] == b'\n' {
            e -= 1;
            if e > b && self.src[e - 1] == b'\r' {
                e -= 1;
            }
        }
        self.ends.push((b, e));
    }
}

impl<'pr> Visit<'pr> for HeredocEnds<'_> {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            self.add(loc_range(&o), node.closing_loc().map(|l| loc_range(&l)));
        }
    }
    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.add(
            loc_range(&node.opening_loc()),
            Some(loc_range(&node.closing_loc())),
        );
    }
    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            self.add(loc_range(&o), node.closing_loc().map(|l| loc_range(&l)));
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }
    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.add(
            loc_range(&node.opening_loc()),
            Some(loc_range(&node.closing_loc())),
        );
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

// ---- Parser's TreeRewriter --------------------------------------------------

/// A `Parser::Source::TreeRewriter::Action`.
#[derive(Clone, Debug, Default)]
struct Action {
    b: usize,
    e: usize,
    before: Vec<u8>,
    repl: Option<Vec<u8>>,
    after: Vec<u8>,
    children: Vec<Action>,
}

/// A `ClobberingError` (RuboCop's policies raise on these).
#[derive(Debug)]
struct Clobber;

impl Action {
    fn is_empty(&self) -> bool {
        self.before.is_empty()
            && self.after.is_empty()
            && self.children.is_empty()
            && self
                .repl
                .as_ref()
                .is_none_or(|r| r.is_empty() && self.b == self.e)
    }

    fn has_insertions(&self) -> bool {
        !self.before.is_empty()
            || !self.after.is_empty()
            || self.repl.as_ref().is_some_and(|r| !r.is_empty())
            || self.children.iter().any(Action::has_insertions)
    }

    fn combine(self, a: Action) -> Result<Action, Clobber> {
        if a.is_empty() {
            return Ok(self);
        }
        self.do_combine(a)
    }

    fn do_combine(self, a: Action) -> Result<Action, Clobber> {
        if a.b == self.b && a.e == self.e {
            self.merge(a)
        } else {
            self.place_in_hierarchy(a)
        }
    }

    /// `with(children:)`: a replacement swallows its children.
    fn with_children(mut self, children: Vec<Action>) -> Result<Action, Clobber> {
        if self.repl.is_some() {
            if children.iter().any(Action::has_insertions) {
                return Err(Clobber);
            }
            self.children = vec![];
        } else {
            self.children = children;
        }
        Ok(self)
    }

    fn merge(self, a: Action) -> Result<Action, Clobber> {
        if let (Some(x), Some(y)) = (&self.repl, &a.repl)
            && x != y
        {
            return Err(Clobber);
        }
        let mut before = a.before.clone();
        before.extend_from_slice(&self.before);
        let mut after = self.after.clone();
        after.extend_from_slice(&a.after);
        let merged = Action {
            b: self.b,
            e: self.e,
            before,
            repl: a.repl.clone().or(self.repl),
            after,
            children: vec![],
        };
        merged
            .with_children(self.children)?
            .combine_children(a.children)
    }

    fn combine_children(self, kids: Vec<Action>) -> Result<Action, Clobber> {
        let mut parent = self;
        for k in kids {
            parent = parent.place_in_hierarchy(k)?;
        }
        Ok(parent)
    }

    fn place_in_hierarchy(self, a: Action) -> Result<Action, Clobber> {
        let n = self.children.len();
        let mut left = (0..n).find(|&i| self.children[i].e > a.b).unwrap_or(n);
        let start = left.saturating_sub(1);
        let mut right = (start..n).find(|&i| self.children[i].b >= a.e).unwrap_or(n);
        let center = right as isize - left as isize;
        let mut parent = None;
        let mut contained = false;
        match center {
            0 => {}
            -1 => {
                left -= 1;
                right += 1;
                parent = Some(left);
            }
            _ => {
                let overlap_left = self.children[left].b.cmp(&a.b) as i8;
                let overlap_right = self.children[right - 1].e.cmp(&a.e) as i8;
                if center == 1 && overlap_left <= 0 && overlap_right >= 0 {
                    parent = Some(left);
                } else {
                    if overlap_left < 0 || overlap_right > 0 {
                        // Crossing ranges (`fuse_deletions`); not needed here.
                        return Err(Clobber);
                    }
                    contained = true;
                }
            }
        }
        let mut children = self.children.clone();
        let tail = children.split_off(right);
        let middle = children.split_off(left);
        let extra = if let Some(_p) = parent {
            middle.into_iter().next().unwrap().do_combine(a)?
        } else if contained {
            let kids = a.children.clone();
            Action {
                children: vec![],
                ..a
            }
            .with_children(middle)?
            .combine_children(kids)?
        } else {
            a
        };
        children.push(extra);
        children.extend(tail);
        let me = Action {
            children: vec![],
            ..self
        };
        me.with_children(children)
    }

    fn ordered_replacements(&self, out: &mut Vec<Edit>) {
        let edit = |b: usize, e: usize, r: &[u8]| Edit {
            begin: b,
            end: e,
            replacement: r.to_vec(),
            replacement_json: None,
        };
        if !self.before.is_empty() {
            out.push(edit(self.b, self.b, &self.before));
        }
        if let Some(r) = &self.repl {
            out.push(edit(self.b, self.e, r));
        }
        for c in &self.children {
            c.ordered_replacements(out);
        }
        if !self.after.is_empty() {
            out.push(edit(self.e, self.e, &self.after));
        }
    }
}

/// RuboCop's `Corrector` (a `TreeRewriter` with raising policies).
struct Rewriter {
    root: Result<Action, Clobber>,
    len: usize,
}

impl Rewriter {
    fn new(len: usize) -> Rewriter {
        Rewriter {
            root: Ok(Action {
                e: len,
                ..Default::default()
            }),
            len,
        }
    }

    fn combine(&mut self, a: Action) {
        let root = std::mem::replace(&mut self.root, Err(Clobber));
        self.root = match root {
            Ok(r) if a.b <= a.e && a.e <= self.len => r.combine(a),
            _ => Err(Clobber),
        };
    }

    fn insert_before(&mut self, r: (usize, usize), s: &[u8]) {
        self.combine(Action {
            b: r.0,
            e: r.1,
            before: s.to_vec(),
            ..Default::default()
        });
    }

    fn insert_after(&mut self, r: (usize, usize), s: &[u8]) {
        self.combine(Action {
            b: r.0,
            e: r.1,
            after: s.to_vec(),
            ..Default::default()
        });
    }

    fn replace(&mut self, r: (usize, usize), s: &[u8]) {
        self.combine(Action {
            b: r.0,
            e: r.1,
            repl: Some(s.to_vec()),
            ..Default::default()
        });
    }

    fn edits(self) -> Vec<Edit> {
        let mut out = vec![];
        if let Ok(root) = self.root {
            root.ordered_replacements(&mut out);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg(style: Style) -> Configured {
        Configured {
            style,
            allowed_methods: vec!["lambda".into(), "proc".into(), "it".into()],
            allowed_patterns: vec![],
            braces_required: vec![],
            procedural: vec!["benchmark".into(), "tap".into()],
            functional: vec![
                "let".into(),
                "let!".into(),
                "subject".into(),
                "watch".into(),
            ],
            braces_on_procedural_one_liners: false,
        }
    }

    type Found = Vec<(usize, String, Vec<(usize, usize, String)>)>;

    fn run(src: &str, style: Style) -> Found {
        let parse = ruby_prism::parse(src.as_bytes());
        let lines = LineIndex::new(src.as_bytes());
        let comments = crate::directives::comments(&parse);
        let mut v: Vec<_> = check(
            src.as_bytes(),
            &lines,
            &parse.node(),
            &comments,
            &cfg(style),
            None,
            false,
        )
        .into_iter()
        .map(|o| {
            (
                o.begin,
                o.message,
                o.edits
                    .iter()
                    .map(|e| (e.begin, e.end, e.replacement_str().into_owned()))
                    .collect(),
            )
        })
        .collect();
        v.sort();
        v
    }

    #[test]
    fn line_count_based() {
        let r = run("foo.map {|x|\n  x}.join # hi\n", Style::LineCountBased);
        assert_eq!(r.len(), 1);
        assert_eq!(
            r[0].2,
            vec![
                (0, 0, "# hi\n".into()),
                (8, 9, "do".into()),
                (9, 9, " ".into()),
                (16, 16, " ".into()),
                (16, 17, "end".into()),
                (22, 22, "\n".into()),
                (22, 23, "".into()),
                (23, 28, "".into()),
            ]
        );
        let r = run("bar do |x| x end\n", Style::LineCountBased);
        assert_eq!(r[0].2, vec![(4, 6, "{".into()), (13, 16, "}".into())]);
    }

    #[test]
    fn ignores_blocks_in_unparenthesized_arguments() {
        assert!(run("foo bar {\n  x\n}\n", Style::LineCountBased).is_empty());
        assert_eq!(run("foo(bar {\n  x\n})\n", Style::LineCountBased).len(), 1);
        // Inner blocks of a reported block are not reported.
        assert_eq!(run("a {\n b do c end\n}\n", Style::LineCountBased).len(), 1);
    }

    #[test]
    fn begin_wrap_for_rescue() {
        let r = run("baz do\n  a\nrescue\n  b\nend\n", Style::AlwaysBraces);
        assert_eq!(
            r[0].2,
            vec![
                (4, 6, "{".into()),
                (9, 9, "begin\n".into()),
                (21, 21, "\nend".into()),
                (22, 25, "}".into()),
            ]
        );
    }

    #[test]
    fn semantic() {
        assert_eq!(run("x = foo do |a| a end\n", Style::Semantic).len(), 1);
        assert!(run("foo do |a| a end\n", Style::Semantic).is_empty());
        assert_eq!(run("foo { |a| a }\nbar\n", Style::Semantic).len(), 1);
        assert!(run("def x\n  foo { |a| a }\nend\n", Style::Semantic).is_empty());
    }

    #[test]
    fn braces_for_chaining() {
        assert_eq!(
            run("foo do\n  x\nend.bar\n", Style::BracesForChaining)[0].1,
            "Prefer `{...}` over `do...end` for multi-line chained blocks."
        );
        assert!(run("foo {\n  x\n}.bar\n", Style::BracesForChaining).is_empty());
    }

    #[test]
    fn loop_condition_is_not_corrected() {
        let r = run("while foo {\n  x\n}\n  y\nend\n", Style::LineCountBased);
        assert_eq!(r.len(), 1);
        assert!(r[0].2.is_empty());
    }
}
