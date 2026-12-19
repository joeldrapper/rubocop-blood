//! `Style/WhileUntilModifier`, matched on Prism's AST.
//!
//! Upstream (`WhileUntilModifier` with `StatementModifier` and
//! `LineLengthHelp`) reports the keyword of a keyword `while`/`until` whose
//! single-statement body would fit on one line as a modifier, and corrects
//! it by replacing the loop with `to_modifier_form`. The parts of
//! `StatementModifier` this cop uses live in [`statement_modifier`], so other
//! modifier cops can share them.
//!
//! Parser vs Prism:
//!
//! * Parser `while`/`until` (`on_while`/`on_until`) are Prism's
//!   `WhileNode`/`UntilNode` without the `begin_modifier` flag (those are
//!   `while_post`/`until_post`, which upstream never visits). Modifier form
//!   (`loc.end.nil?`) is a node without `end_keyword_loc`.
//! * `node.body`: the loop's `StatementsNode`; none or empty is `nil`, more
//!   than one statement is a Parser `begin`, and so is a `ParenthesesNode`.
//!   `kwbegin` is a `BeginNode` with a `begin` keyword. `conditional?` is
//!   `IfNode`/`UnlessNode` (ternaries and modifiers included), `CaseNode`,
//!   `CaseMatchNode`, and a `WhileNode`/`UntilNode` that is not a
//!   `begin ... end while` (Parser's `while_post` is not a conditional, so
//!   such a body is eligible: an upstream quirk, reproduced).
//! * `condition.each_node.any?(&:lvasgn_type?)`: the `LocalVariable*Write`
//!   nodes, and a `LocalVariableTargetNode` outside a pattern and outside a
//!   `MatchWriteNode` (`match_with_lvasgn` has no `lvasgn` children).
//! * `node.parent` (for `parenthesize?`) skips Prism's `StatementsNode` with
//!   one statement, `ArgumentsNode` and `ElseNode`; a `StatementsNode` with
//!   several statements is a `begin` (except directly in parentheses or
//!   `#{}`, which are the `begin`, and in a plain `begin ... end`); a call
//!   with a literal block is a Parser `block` around a `send`, so the loop
//!   in its arguments has the `send` as parent and the loop in its body the
//!   `block`. `index`/`indexasgn` are not emitted by RuboCop's builder, so
//!   `a[while ...]` has a `send` parent.
//! * Line lengths are in characters, leading tabs widened as
//!   `LineLengthHelp#indentation_difference` does. Only the bare maximum is
//!   compared (upstream does not apply `Layout/LineLength`'s exemptions
//!   here).
//! * Corrections are the source as Parser's buffer holds it: re-encoded to
//!   UTF-8, CRLF as LF (`SourceFile::buffer_bytes`).
//!
//! Upstream quirks reproduced: a `begin ... end while c` body is eligible
//! (not `conditional?`); `foo.call a:` style bodies with an omitted hash
//! value are rewritten with parentheses from the selector on, so an index
//! call `w[k:]` becomes `w[k:](k:)`; `value_omission?` is "the last pair's
//! source ends with `:`".

use super::nodes::Kind;
use crate::offense::{Edit, Severity};
use crate::source::SourceFile;
use ruby_prism::Node;
use statement_modifier::{Comments, Settings};

pub const COP_NAME: &str = "Style/WhileUntilModifier";

const MSG: &str = "Favor modifier `%s` usage when having a single-line body.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&WhileUntilModifier),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            Layout/LineLength Max/disabled, IndentationStyle/IndentationWidth and \
            SpaceInsideParens variants, ISO-8859-1/Shift_JIS LF/CRLF fixtures; \
            autocorrect -a/-A on rails, mastodon, discourse and the spec corpus",
};

pub struct WhileUntilModifier;

static DISABLES_COP: crate::config::regex::Lazy = crate::config::regex::Lazy::new(
    r"#\s*rubocop\s*:\s*(disable|todo)\s*([^,],)*\s*(all|Style/WhileUntilModifier)",
);

impl super::NativeCop for WhileUntilModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(statement_modifier::settings(cop_config, config)?))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<crate::offense::Offense> {
        let mut w = Walker {
            src: file.source,
            raw: &file.source.raw,
            cfg: self,
            comments: Comments::new(file.source, file.parse),
            stack: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::WhileNode, Kind::UntilNode]) {
            // The old walk ran `on_while` from `visit_branch_node_enter`.
            if !nodes.entered(id) || !plain_loop(nodes.node(id)) {
                continue;
            }
            // Its stack: the branch nodes entered generically and the
            // nodes of the kinds `typed_children_all!` pushed.
            w.stack.clear();
            w.stack.extend(
                std::iter::once(id)
                    .chain(nodes.ancestors(id))
                    .filter(|&a| nodes.entered(a) || TYPED.contains(&nodes.kind(a)))
                    .map(|a| nodes.node(a)),
            );
            w.stack.reverse();
            w.on_while();
        }
        w.offenses
    }
}

/// Prism's default visitors walk some typed children (`StatementsNode`,
/// `ArgumentsNode`, `ElseNode`, ...) without the enter/leave hooks; these
/// overrides put them on the ancestor stack too.
macro_rules! typed_children {
    ($($method:ident: $ty:ident;)*) => {
        $(
            fn $method(&mut self, node: &ruby_prism::$ty<'pr>) {
                let n = node.as_node();
                let entered = self.stack.last().is_some_and(|l| {
                    std::mem::discriminant(l) == std::mem::discriminant(&n) && range(l) == range(&n)
                });
                if !entered {
                    self.visit_branch_node_enter(n);
                }
                ruby_prism::$method(self, node);
                if !entered {
                    self.visit_branch_node_leave();
                }
            }
        )*
    };
}

macro_rules! typed_children_all {
    () => {
        typed_children! {
            visit_statements_node: StatementsNode;
            visit_arguments_node: ArgumentsNode;
            visit_else_node: ElseNode;
            visit_ensure_node: EnsureNode;
            visit_rescue_node: RescueNode;
            visit_parameters_node: ParametersNode;
            visit_block_argument_node: BlockArgumentNode;
            visit_block_node: BlockNode;
            visit_call_node: CallNode;
        }
    };
}

/// The parts of upstream's `StatementModifier` (and `LineLengthHelp`) that
/// `Style/WhileUntilModifier` needs, on Prism nodes.
pub mod statement_modifier {
    use crate::directives::Comment;
    use crate::source::SourceFile;
    use ruby_prism::{Node, Visit};

    /// The configuration `StatementModifier` reads for the modifier form's
    /// length.
    pub struct Settings {
        /// `max_line_length`: `None` when `Layout/LineLength` is disabled.
        pub max: Option<i64>,
        /// `tab_indentation_width`: `Layout/IndentationStyle`
        /// `IndentationWidth`, or `configured_indentation_width`.
        pub tab_width: i64,
        /// `space_inside_parens?`.
        pub space_inside_parens: bool,
    }

    pub fn settings(
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Settings, String> {
        use crate::config::Value;
        let ll = config.for_cop_owned("Layout/LineLength");
        // `config.cop_enabled?`: any truthy `Enabled`.
        let max = if ll.enabled().truthy() {
            Some(match ll.get("Max") {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => 120,
                Some(Value::Int(i)) => *i,
                Some(v) => return Err(format!("Layout/LineLength Max {}", v.inspect())),
            })
        } else {
            None
        };
        let int_or_next = |v: Option<&Value>| -> Result<Option<i64>, String> {
            match v {
                None | Some(Value::Nil) | Some(Value::Bool(false)) => Ok(None),
                Some(Value::Int(i)) => Ok(Some(*i)),
                Some(v) => Err(format!("indentation width {}", v.inspect())),
            }
        };
        let tab_width = match int_or_next(
            config
                .for_cop_owned("Layout/IndentationStyle")
                .get("IndentationWidth"),
        )? {
            Some(w) => w,
            None => match int_or_next(cop_config.get("IndentationWidth"))? {
                Some(w) => w,
                None => int_or_next(config.for_cop_owned("Layout/IndentationWidth").get("Width"))?
                    .unwrap_or(2),
            },
        };
        let sip = config.for_cop_owned("Layout/SpaceInsideParens");
        let space_inside_parens =
            sip.enabled().truthy() && matches!(sip.str("EnforcedStyle"), Some("space" | "compact"));
        Ok(Settings {
            max,
            tab_width,
            space_inside_parens,
        })
    }

    /// `processed_source.comment_index`: the last comment starting on each
    /// (0-based) line.
    pub struct Comments {
        by_line: Vec<(usize, Comment)>,
    }

    impl Comments {
        pub fn new(source: &SourceFile, parse: &ruby_prism::ParseResult<'_>) -> Comments {
            let comments = crate::directives::comments(parse);
            let index = source.line_index();
            let mut by_line: Vec<(usize, Comment)> = Vec::with_capacity(comments.len());
            for c in comments {
                let line = index.line_of(c.begin);
                if let Some(last) = by_line.last_mut()
                    && last.0 == line
                {
                    last.1 = c;
                    continue;
                }
                by_line.push((line, c));
            }
            Comments { by_line }
        }

        /// `comment_at_line` (and `line_with_comment?`).
        pub fn at(&self, line0: usize) -> Option<Comment> {
            self.by_line
                .binary_search_by_key(&line0, |(l, _)| *l)
                .ok()
                .map(|i| self.by_line[i].1)
        }

        /// `contains_comment?` for lines `first..=last`.
        pub fn in_lines(&self, first: usize, last: usize) -> bool {
            let i = self.by_line.partition_point(|(l, _)| *l < first);
            self.by_line.get(i).is_some_and(|(l, _)| *l <= last)
        }
    }

    /// `line_length`: characters, leading tabs widened.
    pub fn line_length(line: &str, tab_width: i64) -> i64 {
        line.chars().count() as i64 + indentation_difference(line, tab_width)
    }

    fn indentation_difference(line: &str, tab_width: i64) -> i64 {
        let Some(first) = line.chars().next() else {
            return 0;
        };
        // `line.match?(/^[^\t]/)`: some line of the text starts with
        // anything but a tab.
        if first != '\t' {
            return 0;
        }
        let bytes = line.as_bytes();
        if bytes
            .iter()
            .enumerate()
            .any(|(i, &b)| b == b'\n' && bytes.get(i + 1).is_some_and(|&c| c != b'\t'))
        {
            return 0;
        }
        let index = line.chars().position(|c| c != '\t').unwrap_or(0) as i64;
        index * (tab_width - 1)
    }

    /// `node.nonempty_line_count > 3` for the byte range `r`.
    pub fn nonempty_lines_over_3(raw: &[u8], r: (usize, usize)) -> bool {
        let mut count = 0;
        let mut nonempty = false;
        for &b in &raw[r.0..r.1] {
            if b == b'\n' {
                if nonempty {
                    count += 1;
                }
                nonempty = false;
            } else if !matches!(b, b' ' | b'\t' | 0x0b | 0x0c | b'\r') {
                nonempty = true;
            }
            if count > 3 {
                return true;
            }
        }
        count + usize::from(nonempty) > 3
    }

    fn range(n: &Node<'_>) -> (usize, usize) {
        let l = n.location();
        (l.start() as usize, l.end() as usize)
    }

    /// Visits every node below (and including) a root, with its ancestors.
    struct Each<'f, 'pr> {
        stack: Vec<Node<'pr>>,
        f: &'f mut dyn FnMut(&Node<'pr>, &[Node<'pr>]),
    }

    impl<'pr> Visit<'pr> for Each<'_, 'pr> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            (self.f)(&node, &self.stack);
            self.stack.push(node);
        }

        fn visit_branch_node_leave(&mut self) {
            self.stack.pop();
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            (self.f)(&node, &self.stack);
        }

        typed_children_all!();
    }

    /// Whether `node` (below `stack`) is part of a pattern (where Prism's
    /// local variable targets are Parser `match_var`s).
    fn in_pattern(node: &Node<'_>, stack: &[Node<'_>]) -> bool {
        for (i, a) in stack.iter().enumerate() {
            let pattern = if let Some(n) = a.as_in_node() {
                n.pattern()
            } else if let Some(n) = a.as_match_predicate_node() {
                n.pattern()
            } else if let Some(n) = a.as_match_required_node() {
                n.pattern()
            } else {
                continue;
            };
            let next = stack.get(i + 1).unwrap_or(node);
            if range(next) == range(&pattern) {
                // A pinned expression (`^(x = 1)`) is ordinary code again:
                // its targets are real `lvasgn`s, not `match_var`s.
                return !stack[i + 1..]
                    .iter()
                    .any(|a| a.as_pinned_expression_node().is_some());
            }
        }
        false
    }

    /// `lvasgn_type?` for a Prism node.
    fn is_lvasgn(node: &Node<'_>, stack: &[Node<'_>]) -> bool {
        match node {
            Node::LocalVariableWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. } => true,
            Node::LocalVariableTargetNode { .. } => {
                !matches!(stack.last(), Some(Node::MatchWriteNode { .. }))
                    && !in_pattern(node, stack)
            }
            _ => false,
        }
    }

    /// `non_eligible_condition?`: an `lvasgn` in the condition.
    pub fn non_eligible_condition(cond: &Node<'_>) -> bool {
        let mut found = false;
        let mut f = |n: &Node<'_>, stack: &[Node<'_>]| {
            found |= is_lvasgn(n, stack);
        };
        let mut e = Each {
            stack: vec![],
            f: &mut f,
        };
        e.visit(cond);
        found
    }

    /// `if_body_source(body)`, with sources taken through `get`.
    pub fn if_body_source(body: &Node<'_>, get: &dyn Fn(usize, usize) -> Vec<u8>) -> Vec<u8> {
        let br = range(body);
        if let Some(c) = body.as_call_node()
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
            && unparenthesized_call_with_omitted_value(&c)
        {
            // `method_source`: through the dot of `recv.()`, else the
            // selector.
            let end = if c.name().as_slice() == b"call" && c.message_loc().is_none() {
                c.call_operator_loc().map_or(br.1, |l| l.end() as usize)
            } else {
                c.message_loc().map_or(br.1, |l| l.end() as usize)
            };
            let mut out = get(br.0, end);
            out.push(b'(');
            let args: Vec<Vec<u8>> = c
                .arguments()
                .map(|a| {
                    a.arguments()
                        .iter()
                        .map(|x| {
                            let r = range(&x);
                            get(r.0, r.1)
                        })
                        .collect()
                })
                .unwrap_or_default();
            out.extend(args.join(&b", "[..]));
            out.push(b')');
            return out;
        }
        if let Some(v) = wrapped_value(body) {
            let vr = range(&v);
            let mut out = get(br.0, vr.0);
            out.extend(if_body_source(&v, get));
            out.extend_from_slice(&get(vr.1, br.1));
            return out;
        }
        get(br.0, br.1)
    }

    /// `unparenthesized_call_with_omitted_value?` for a `send`/`csend`.
    pub fn unparenthesized_call_with_omitted_value(c: &ruby_prism::CallNode<'_>) -> bool {
        if c.name().as_slice() == b"[]=" || c.closing_loc().is_some_and(|l| l.as_slice() == b")") {
            return false;
        }
        if c.block().is_some() {
            // A block-pass is the last argument.
            return false;
        }
        let Some(last) = c.arguments().and_then(|a| a.arguments().iter().last()) else {
            return false;
        };
        let elements = if let Some(h) = last.as_keyword_hash_node() {
            h.elements()
        } else if let Some(h) = last.as_hash_node() {
            h.elements()
        } else {
            return false;
        };
        // `pairs.last`: the last pair, skipping `**splat`s after it.
        elements
            .iter()
            .filter_map(|p| p.as_assoc_node())
            .last()
            .is_some_and(|p| p.location().as_slice().ends_with(b":"))
    }

    /// `wrapped_value`: the one argument of `return`/`next`/`break`, the
    /// value of a simple assignment.
    fn wrapped_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
        let args = if let Some(r) = n.as_return_node() {
            Some(r.arguments())
        } else if let Some(r) = n.as_next_node() {
            Some(r.arguments())
        } else {
            n.as_break_node().map(|r| r.arguments())
        };
        if let Some(args) = args {
            let args = args?;
            let mut it = args.arguments().iter();
            return match (it.next(), it.next()) {
                (Some(one), None) => Some(one),
                _ => None,
            };
        }
        if let Some(w) = n.as_local_variable_write_node() {
            Some(w.value())
        } else if let Some(w) = n.as_instance_variable_write_node() {
            Some(w.value())
        } else if let Some(w) = n.as_class_variable_write_node() {
            Some(w.value())
        } else if let Some(w) = n.as_global_variable_write_node() {
            Some(w.value())
        } else if let Some(w) = n.as_constant_write_node() {
            Some(w.value())
        } else {
            n.as_constant_path_write_node().map(|w| w.value())
        }
    }

    /// Prism assignment nodes that are Parser `assignment?` nodes.
    pub fn is_assignment(n: &Node<'_>) -> bool {
        matches!(
            n,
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
                | Node::ConstantPathAndWriteNode { .. }
                | Node::CallOperatorWriteNode { .. }
                | Node::CallOrWriteNode { .. }
                | Node::CallAndWriteNode { .. }
                | Node::IndexOperatorWriteNode { .. }
                | Node::IndexOrWriteNode { .. }
                | Node::IndexAndWriteNode { .. }
        )
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// A call or `super` with a literal block: Parser's `block` around it.
fn has_literal_block(n: &Node<'_>) -> bool {
    let block = match n {
        Node::CallNode { .. } => n.as_call_node().and_then(|c| c.block()),
        Node::SuperNode { .. } => n.as_super_node().and_then(|c| c.block()),
        Node::ForwardingSuperNode { .. } => n
            .as_forwarding_super_node()
            .and_then(|c| c.block().map(|b| b.as_node())),
        _ => None,
    };
    block.is_some_and(|b| b.as_block_node().is_some())
}

/// A `WhileNode`/`UntilNode` that is a Parser `while`/`until` (not a
/// `while_post`/`until_post`).
fn plain_loop(n: &Node<'_>) -> bool {
    if let Some(w) = n.as_while_node() {
        !w.is_begin_modifier()
    } else if let Some(w) = n.as_until_node() {
        !w.is_begin_modifier()
    } else {
        false
    }
}

/// `conditional?` for a Parser body.
fn conditional(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::IfNode { .. }
            | Node::UnlessNode { .. }
            | Node::CaseNode { .. }
            | Node::CaseMatchNode { .. }
    ) || plain_loop(n)
}

/// The kinds `typed_children_all!` pushed when a typed child visit reached
/// them.
const TYPED: [Kind; 9] = [
    Kind::StatementsNode,
    Kind::ArgumentsNode,
    Kind::ElseNode,
    Kind::EnsureNode,
    Kind::RescueNode,
    Kind::ParametersNode,
    Kind::BlockArgumentNode,
    Kind::BlockNode,
    Kind::CallNode,
];

struct Walker<'a, 'pr> {
    src: &'a SourceFile,
    raw: &'a [u8],
    cfg: &'a Settings,
    comments: Comments,
    stack: Vec<&'a Node<'pr>>,
    offenses: Vec<crate::offense::Offense>,
}

/// The parts of a `while`/`until` the cop reads.
struct Loop<'pr> {
    keyword: (usize, usize),
    /// `loc.end`, `None` for the modifier form.
    end: Option<(usize, usize)>,
    predicate: Node<'pr>,
    statements: Option<ruby_prism::StatementsNode<'pr>>,
}

impl<'pr> Walker<'_, 'pr> {
    fn line(&self, pos: usize) -> usize {
        self.src.line_index().line_of(pos)
    }

    fn col(&self, pos: usize) -> usize {
        self.src.line_index().line_col(pos).1
    }

    fn on_while(&mut self) {
        let k = self.stack.len() - 1;
        let node = &self.stack[k];
        let lp = if let Some(w) = node.as_while_node() {
            Loop {
                keyword: (
                    w.while_keyword_loc().start() as usize,
                    w.while_keyword_loc().end() as usize,
                ),
                end: w
                    .end_keyword_loc()
                    .map(|l| (l.start() as usize, l.end() as usize)),
                predicate: w.predicate(),
                statements: w.statements(),
            }
        } else if let Some(w) = node.as_until_node() {
            Loop {
                keyword: (
                    w.until_keyword_loc().start() as usize,
                    w.until_keyword_loc().end() as usize,
                ),
                end: w
                    .end_keyword_loc()
                    .map(|l| (l.start() as usize, l.end() as usize)),
                predicate: w.predicate(),
                statements: w.statements(),
            }
        } else {
            return;
        };
        let nr = range(node);
        // `non_eligible_node?`.
        let Some(end) = lp.end else {
            return;
        };
        if statement_modifier::nonempty_lines_over_3(self.raw, nr)
            || self.comments.at(self.line(nr.1)).is_some()
            || (self.first_line_comment(nr).is_some() && self.code_after(end).is_some())
        {
            return;
        }
        // `non_eligible_body?`.
        let Some(body) = self.body(&lp) else {
            return;
        };
        let br = range(&body);
        if conditional(&body)
            || body
                .as_begin_node()
                .is_some_and(|b| b.begin_keyword_loc().is_some())
            || body.as_parentheses_node().is_some()
            || br.0 == br.1
            || self.comments.in_lines(self.line(br.0), self.line(br.1))
        {
            return;
        }
        if statement_modifier::non_eligible_condition(&lp.predicate) {
            return;
        }
        let parens = self.parenthesize(k);
        if !self.modifier_fits_on_single_line(nr, &lp, &body, end, parens) {
            return;
        }
        let src = self.src;
        let get = |b: usize, e: usize| {
            let mut out = vec![];
            src.buffer_bytes(b, e, &mut out);
            out
        };
        let replacement = self.to_modifier_form(nr, &lp, &body, parens, &get);
        let keyword = String::from_utf8_lossy(&self.raw[lp.keyword.0..lp.keyword.1]);
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.replace("%s", &keyword),
            lp.keyword.0,
            lp.keyword.1,
            Some(vec![Edit {
                begin: nr.0,
                end: nr.1,
                replacement,
                replacement_json: None,
            }]),
        ));
    }

    /// `node.body` when it is one statement (`nil` and `begin` bodies are
    /// never eligible).
    fn body(&self, lp: &Loop<'pr>) -> Option<Node<'pr>> {
        let s = lp.statements.as_ref()?;
        let mut it = s.body().iter();
        match (it.next(), it.next()) {
            (Some(one), None) => Some(one),
            _ => None,
        }
    }

    /// `first_line_comment`: the comment on the node's first line unless it
    /// disables this cop.
    fn first_line_comment(&self, nr: (usize, usize)) -> Option<crate::directives::Comment> {
        let c = self.comments.at(self.line(nr.0))?;
        let text = self.src.text(c.begin, c.end);
        if DISABLES_COP.is_match(&text) {
            None
        } else {
            Some(c)
        }
    }

    /// `code_after`: the text after the `end` keyword on its line.
    fn code_after(&self, end: (usize, usize)) -> Option<String> {
        let e = end.1;
        let (line0, col) = (self.line(e), self.col(e));
        let rest: String = self.src.line_text(line0).chars().skip(col).collect();
        (!rest.is_empty()).then_some(rest)
    }

    /// Whether the `StatementsNode` at `j` is a Parser `begin`.
    fn begin_statements(&self, j: usize) -> bool {
        let Some(s) = self.stack[j].as_statements_node() else {
            return false;
        };
        if s.body().iter().nth(1).is_none() {
            return false;
        }
        match j.checked_sub(1).map(|p| &self.stack[p]) {
            Some(Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. }) => false,
            Some(p @ Node::BeginNode { .. }) => {
                let b = p.as_begin_node().expect("begin");
                !(b.begin_keyword_loc().is_some()
                    && b.rescue_clause().is_none()
                    && b.ensure_clause().is_none())
            }
            _ => true,
        }
    }

    /// `parenthesize?`: whether the Parser parent of the loop at `k` is an
    /// assignment, `and`/`or`, array, pair, `send`/`csend`, `yield`,
    /// `super`, a ternary or an endless method.
    fn parenthesize(&self, k: usize) -> bool {
        let mut j = match k.checked_sub(1) {
            Some(j) => j,
            None => return false,
        };
        loop {
            let p = &self.stack[j];
            match p {
                Node::StatementsNode { .. } => {
                    if self.begin_statements(j) {
                        return false;
                    }
                }
                Node::ArgumentsNode { .. } | Node::ElseNode { .. } | Node::ProgramNode { .. } => {}
                // The owner call (or `super`) is the Parser block.
                Node::BlockNode { .. } => return false,
                // The `send`/`super` inside the Parser block.
                _ if has_literal_block(p) => {
                    return matches!(p, Node::CallNode { .. } | Node::SuperNode { .. });
                }
                Node::IfNode { .. } => {
                    let guard = j
                        .checked_sub(1)
                        .and_then(|g| self.stack[g].as_in_node())
                        .is_some_and(|i| range(&i.pattern()) == range(p));
                    return !guard && p.as_if_node().expect("if").if_keyword_loc().is_none();
                }
                Node::DefNode { .. } => {
                    return p.as_def_node().expect("def").equal_loc().is_some();
                }
                Node::CallNode { .. }
                | Node::ArrayNode { .. }
                | Node::AssocNode { .. }
                | Node::AndNode { .. }
                | Node::OrNode { .. }
                | Node::YieldNode { .. }
                | Node::SuperNode { .. } => return true,
                _ => return statement_modifier::is_assignment(p),
            }
            j = match j.checked_sub(1) {
                Some(j) => j,
                None => return false,
            };
        }
    }

    fn modifier_fits_on_single_line(
        &self,
        nr: (usize, usize),
        lp: &Loop<'pr>,
        body: &Node<'pr>,
        end: (usize, usize),
        parens: bool,
    ) -> bool {
        let Some(max) = self.cfg.max else {
            return true;
        };
        let kb = lp.keyword.0;
        let (line0, col) = (self.line(kb), self.col(kb));
        let mut line: String = self.src.line_text(line0).chars().take(col).collect();
        let form = self.to_modifier_form(nr, lp, body, parens, &|b, e| {
            self.src.text(b, e).as_bytes().to_vec()
        });
        line.push_str(&String::from_utf8_lossy(&form));
        if let Some(after) = self.code_after(end) {
            line.push_str(&after);
        }
        let mut length = statement_modifier::line_length(&line, self.cfg.tab_width);
        if parens && self.cfg.space_inside_parens {
            length += 2;
        }
        length <= max
    }

    /// `to_modifier_form`, with sources taken through `get`.
    fn to_modifier_form(
        &self,
        nr: (usize, usize),
        lp: &Loop<'pr>,
        body: &Node<'pr>,
        parens: bool,
        get: &dyn Fn(usize, usize) -> Vec<u8>,
    ) -> Vec<u8> {
        let mut expr = statement_modifier::if_body_source(body, get);
        expr.push(b' ');
        expr.extend_from_slice(&self.raw[lp.keyword.0..lp.keyword.1]);
        expr.push(b' ');
        let c = range(&lp.predicate);
        expr.extend_from_slice(&get(c.0, c.1));
        let mut out = if parens {
            let mut p = vec![b'('];
            p.extend(expr);
            p.push(b')');
            p
        } else {
            expr
        };
        if let Some(cm) = self.first_line_comment(nr) {
            out.push(b' ');
            out.extend_from_slice(&get(cm.begin, cm.end));
        }
        out
    }
}
