//! `Style/IfUnlessModifier`, matched on Prism's AST.
//!
//! Upstream (`IfUnlessModifier` with `StatementModifier` and
//! `LineLengthHelp`) asks two questions of every keyword `if`/`unless`: would
//! it fit on one line as a modifier (offense "Favor modifier ..."), and, for
//! a modifier, does it make its line longer than `Layout/LineLength`
//! allows (offense "Modifier form ... too long")? Most of the work is
//! reconstructing the Parser parent and ancestors of the `if` from Prism:
//!
//! * Prism has nodes Parser lacks (`StatementsNode` with one statement,
//!   `ArgumentsNode`, `ElseNode`) and the other way round: a call with a
//!   literal block is a `block` wrapping a `send`, and a `StatementsNode`
//!   with several statements is a `begin`, except directly inside
//!   parentheses, `#{}` (which are the `begin` themselves) and a plain
//!   `begin ... end` (`kwbegin` holds the statements). See [`Walker::parent`].
//! * A `case`/`in` guard is an `IfNode` in Prism but an `if_guard` in Parser.
//! * Infix `=~` on a static regexp literal is a `match_with_lvasgn`, not a
//!   `send` (named captures or not; below Ruby 3.3 the Parser gem also
//!   folds `/#{"x"}/`, `/#{}/`, ...): a named capture as the condition,
//!   never a collection, nor `defined?`'s `send`.
//! * `a.b += 1`/`a[i] ||= 1` hold a Parser `send` target (`Sub::Target`),
//!   the parent of their receiver and index arguments, as `a.b, c = ...`'s
//!   `CallTargetNode`/`IndexTargetNode` are; a `rescue`'s exceptions are
//!   an `array` (`Sub::Exceptions`).
//! * Line lengths are in characters (bytes for a binary source, whose
//!   lines are byte strings), tabs widened as `LineLengthHelp` does;
//!   `Layout/LineLength`'s exemptions (directives disabling it, allowed
//!   patterns, cop directives, URIs) apply to existing modifier lines.
//!   Whether `Layout/LineLength` is disabled at a line is read from the
//!   file's `CommentConfig` directly (`processed_source.comment_config`, so
//!   directives count even under `--ignore-disable-comments`, and a cop
//!   disabled in the config, `pending` included, is disabled everywhere).
//!   Allowed patterns run natively only when plainly ASCII
//!   ([`plain_ascii_pattern`]): anything that could give the regexp a fixed
//!   or non-ASCII encoding (which changes how it matches a binary line, or
//!   makes `match?` raise) bridges.
//! * The corrector block calls `ignore_node`, and only runs when the
//!   offense's lines are not disabled for this cop (`enabled_lines?`, true
//!   everywhere under `--ignore-disable-comments`), so nested corrections
//!   depend on directives too.
//! * Replacements are the source as Parser's buffer holds it: re-encoded to
//!   UTF-8 (raw bytes for a binary source), CRLF as LF.

use crate::cops::style_while_until_modifier::statement_modifier;
use crate::directives::{Comment, CommentConfig, before_comment};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{IfNode, Location, Node, StatementsNode, UnlessNode, Visit};
use std::borrow::Cow;
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/IfUnlessModifier";
const LINE_LENGTH: &str = "Layout/LineLength";

const MSG_USE_MODIFIER: &str = "Favor modifier `%s` usage when having a single-line body. \
                                Another good alternative is the usage of control flow `&&`/`||`.";
const MSG_USE_MODIFIER_PARENS: &str = "Favor modifier `%s` usage when having a single-line \
                                       body. Wrap the expression in parentheses to keep the \
                                       current behavior, as it is part of a larger expression.";
const MSG_USE_NORMAL: &str = "Modifier form of `%s` makes the line too long.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IfUnlessModifier),
    notes: "Re-verified 2026-12-06 after fixing Parser/Prism node-type mismatches: \
            `/re/ =~ x` on a static regexp is a match_with_lvasgn (named capture as the \
            condition, not a send parent or defined? argument; legacy /#{\"x\"}/ folding \
            under parser_whitequark < 3.3), op-asgn/masgn/for/rescue call and index \
            targets are send parents, rescue exceptions an array, left_siblings for \
            defined? (x ||= / for / rescue => / case / when / ensure / return args), \
            structural `sibling != node`. 0 diffs: hand-written edge files (offenses, -a, \
            -A; default 2.7 Parser path and TargetRubyVersion 3.4 Prism path, each also \
            with Layout/LineLength Max 20), spec corpus and full corpus offenses and \
            -a/-A. Earlier verification (PR 403): CRLF, binary/Latin-1/Shift_JIS, \
            multibyte, tabs, heredocs, comments, directives, URIs, csend/numblock/\
            itblock and every Layout/LineLength option. AllowedPatterns run natively \
            only when plainly ASCII; others bridge (upstream's encoding behaviour, \
            CompatibilityError included, is not emulated).",
};

pub struct IfUnlessModifier;

/// The configuration the cop reads, mostly `Layout/LineLength`'s.
pub struct Settings {
    /// `max_line_length`: `None` when `Layout/LineLength` is disabled.
    pub max: Option<i64>,
    /// `Layout/IndentationStyle` `IndentationWidth` (or the fallbacks).
    pub tab_width: i64,
    /// Plain-ASCII patterns only ([`plain_ascii_pattern`]).
    pub allowed_patterns: Vec<onig::Regex>,
    pub allow_cop_directives: bool,
    /// The URI regexp when `AllowURI` is set.
    pub uri: Option<onig::Regex>,
    /// `space_inside_parens?`.
    pub space_inside_parens: bool,
    /// The Parser gem (`parser_whitequark`), for Parser node equality.
    pub whitequark: bool,
    /// The Parser gem below Ruby 3.3 also takes a regexp interpolating
    /// only string literals (`/#{"x"}/`) as static, so `=~` on it is a
    /// `match_with_lvasgn` ([`super::util::ParserEq::legacy_static_regexp`]).
    pub legacy_static_regexp: bool,
    /// `itblock`s and `it` as an `lvar` (`config.it_block()`).
    pub it_blocks: bool,
    /// A block reading `_1` is a `numblock` (Ruby 2.7 on).
    pub numblock: bool,
}

impl super::NativeCop for IfUnlessModifier {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let ll = config.for_cop_owned(LINE_LENGTH);
        // `config.cop_enabled?`: any truthy `Enabled`. A `pending` (or
        // `preview`) cop the registry leaves disabled still has a `Max`, but
        // the file's comment config then disables it at every line.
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
        let patterns = match ll.get("AllowedPatterns") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => ll.get("IgnoredPatterns"),
            v => v,
        };
        let mut allowed_patterns = vec![];
        match patterns {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => {}
            Some(Value::Array(items)) => {
                for item in items.iter() {
                    let re = match item {
                        Value::Str(src) => {
                            if !plain_ascii_pattern(src) {
                                return Err(format!("AllowedPatterns {src:?} not plain ASCII"));
                            }
                            crate::config::regex::compile(src, 0)
                        }
                        Value::Regexp(r) => {
                            use crate::config::value::Regexp;
                            // Only the `i`, `x` and `m` flags are modelled
                            // (plus the fixed encoding the loader derives):
                            // an `n` regexp is ASCII-8BIT and matches bytewise,
                            // so it bridges.
                            let modelled = Regexp::IGNORECASE
                                | Regexp::EXTENDED
                                | Regexp::MULTILINE
                                | Regexp::FIXEDENCODING;
                            if r.options & !modelled != 0 {
                                return Err(format!(
                                    "AllowedPatterns regexp options {} (/n) not modelled",
                                    r.options
                                ));
                            }
                            if !plain_ascii_pattern(&r.source) {
                                return Err(format!(
                                    "AllowedPatterns /{}/ not plain ASCII",
                                    r.source
                                ));
                            }
                            crate::config::regex::compile(&r.source, r.options)
                        }
                        v => return Err(format!("AllowedPatterns entry {}", v.inspect())),
                    };
                    let re = re.map_err(|e| format!("AllowedPatterns: {e}"))?;
                    allowed_patterns.push(re);
                }
            }
            Some(v) => return Err(format!("AllowedPatterns {}", v.inspect())),
        }
        let allow_cop_directives = match ll.get("IgnoreCopDirectives") {
            Some(Value::Bool(b)) => *b,
            _ => ll.get("AllowCopDirectives").is_some_and(Value::truthy),
        };
        let uri = if ll.get("AllowURI").is_some_and(Value::truthy) {
            let schemes = match ll.get("URISchemes") {
                None | Some(Value::Nil) => None,
                Some(Value::Array(items)) => Some(
                    items
                        .iter()
                        .map(|v| match v {
                            Value::Str(s) => Ok(s.clone()),
                            v => Err(format!("URISchemes entry {}", v.inspect())),
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                ),
                Some(v) => return Err(format!("URISchemes {}", v.inspect())),
            };
            Some(uri_regexp(schemes.as_deref())?)
        } else {
            None
        };
        let sip = config.for_cop_owned("Layout/SpaceInsideParens");
        let space_inside_parens =
            sip.enabled().truthy() && matches!(sip.str("EnforcedStyle"), Some("space" | "compact"));
        let whitequark = config.parser_engine() == "parser_whitequark";
        Ok(Box::new(Settings {
            max,
            tab_width,
            allowed_patterns,
            allow_cop_directives,
            uri,
            space_inside_parens,
            whitequark,
            legacy_static_regexp: whitequark && config.target_ruby_version() < 3.3,
            it_blocks: config.it_block(),
            numblock: config.target_ruby_version() >= 2.7,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(
            file.source,
            file.parse,
            self,
            file.comment_config,
            file.ignore_disable_comments,
        )
    }
}

/// Runs the cop over one parsed file. `cc` is the file's directives,
/// `ignore_disable_comments` upstream's option of that name.
pub fn check(
    source: &SourceFile,
    parse: &ruby_prism::ParseResult<'_>,
    cfg: &Settings,
    cc: Option<&CommentConfig>,
    ignore_disable_comments: bool,
) -> Vec<Offense> {
    let comments = crate::directives::comments(parse);
    let mut by_line: Vec<(usize, Comment)> = Vec::with_capacity(comments.len());
    let index = source.line_index();
    for c in &comments {
        let line = index.line_of(c.begin);
        // `comment_index`: the last comment starting on a line wins.
        if let Some(last) = by_line.last_mut()
            && last.0 == line
        {
            last.1 = *c;
            continue;
        }
        by_line.push((line, *c));
    }
    let mut w = Walker {
        src: source,
        raw: &source.raw,
        cfg,
        by_line,
        cc,
        ignore_disable_comments,
        stack: vec![],
        ignored: vec![],
        seen: HashSet::new(),
        offenses: vec![],
    };
    w.visit(&parse.node());
    w.offenses
}

// ---------------------------------------------------------------------------
// Prism helpers

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

fn loc(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

/// An `if`/`unless`/ternary/`elsif` node.
enum IfLike<'pr> {
    If(IfNode<'pr>),
    Unless(UnlessNode<'pr>),
}

impl<'pr> IfLike<'pr> {
    fn of(n: &Node<'pr>) -> Option<IfLike<'pr>> {
        if let Some(i) = n.as_if_node() {
            Some(IfLike::If(i))
        } else {
            n.as_unless_node().map(IfLike::Unless)
        }
    }

    fn range(&self) -> (usize, usize) {
        match self {
            IfLike::If(i) => loc(&i.location()),
            IfLike::Unless(u) => loc(&u.location()),
        }
    }

    fn keyword_loc(&self) -> Option<(usize, usize)> {
        match self {
            IfLike::If(i) => i.if_keyword_loc().map(|l| loc(&l)),
            IfLike::Unless(u) => Some(loc(&u.unless_keyword_loc())),
        }
    }

    /// `if?` or `unless?` (not a ternary or an `elsif`).
    fn if_or_unless(&self, src: &[u8]) -> bool {
        self.keyword_loc()
            .is_some_and(|(b, e)| matches!(&src[b..e], b"if" | b"unless"))
    }

    fn ternary(&self) -> bool {
        matches!(self, IfLike::If(i) if i.if_keyword_loc().is_none())
    }

    fn end_loc(&self) -> Option<(usize, usize)> {
        match self {
            IfLike::If(i) => i.end_keyword_loc().map(|l| loc(&l)),
            IfLike::Unless(u) => u.end_keyword_loc().map(|l| loc(&l)),
        }
    }

    /// `modifier_form?`.
    fn modifier(&self, src: &[u8]) -> bool {
        self.if_or_unless(src) && self.end_loc().is_none()
    }

    fn predicate(&self) -> Node<'pr> {
        match self {
            IfLike::If(i) => i.predicate(),
            IfLike::Unless(u) => u.predicate(),
        }
    }

    /// The statements of the `if_branch` (normalized for `unless`).
    fn statements(&self) -> Option<StatementsNode<'pr>> {
        match self {
            IfLike::If(i) => i.statements(),
            IfLike::Unless(u) => u.statements(),
        }
    }

    /// `else?` (an `elsif` counts).
    fn has_else(&self) -> bool {
        match self {
            IfLike::If(i) => i.subsequent().is_some(),
            IfLike::Unless(u) => u.else_clause().is_some(),
        }
    }
}

/// A branch's statements as one Parser node.
enum Body<'pr> {
    None,
    One(Node<'pr>),
    /// Several statements: a Parser `begin`.
    Many(StatementsNode<'pr>),
}

fn parser_body(s: Option<StatementsNode<'_>>) -> Body<'_> {
    let Some(s) = s else {
        return Body::None;
    };
    let mut it = s.body().iter();
    match (it.next(), it.next()) {
        (None, _) => Body::None,
        (Some(one), None) => Body::One(one),
        _ => Body::Many(s),
    }
}

/// The Parser node of a branch, for sibling lists.
fn branch_node(s: Option<StatementsNode<'_>>) -> Option<Node<'_>> {
    match parser_body(s) {
        Body::None => None,
        Body::One(n) => Some(n),
        Body::Many(s) => Some(s.as_node()),
    }
}

fn is_assignment(n: &Node<'_>) -> bool {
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

/// The Parser `send` target of an `op_asgn`/`or_asgn`/`and_asgn` on a
/// call or index (`a.b += 1`, `a[i] ||= 1`).
struct OpAsgnTarget<'pr> {
    receiver: Option<Node<'pr>>,
    /// Index arguments and a block argument.
    arguments: Vec<Node<'pr>>,
    /// The end of the target (`a.b`, `a[i]`).
    end: usize,
    /// The assigned value (the `op_asgn`'s own child).
    value: Node<'pr>,
}

fn op_asgn_target<'pr>(n: &Node<'pr>) -> Option<OpAsgnTarget<'pr>> {
    macro_rules! call {
        ($c:expr) => {{
            let c = $c;
            let end = c
                .message_loc()
                .or(c.call_operator_loc())
                .map_or(range(&c.receiver().unwrap_or(c.value())).1, |l| {
                    l.end() as usize
                });
            OpAsgnTarget {
                receiver: c.receiver(),
                arguments: vec![],
                end,
                value: c.value(),
            }
        }};
    }
    macro_rules! index {
        ($c:expr) => {{
            let c = $c;
            let mut arguments: Vec<Node<'pr>> = c
                .arguments()
                .map(|a| a.arguments().iter().collect())
                .unwrap_or_default();
            arguments.extend(c.block().map(|b| b.as_node()));
            OpAsgnTarget {
                receiver: c.receiver(),
                arguments,
                end: c.closing_loc().end() as usize,
                value: c.value(),
            }
        }};
    }
    Some(match n {
        Node::CallOperatorWriteNode { .. } => call!(n.as_call_operator_write_node()?),
        Node::CallOrWriteNode { .. } => call!(n.as_call_or_write_node()?),
        Node::CallAndWriteNode { .. } => call!(n.as_call_and_write_node()?),
        Node::IndexOperatorWriteNode { .. } => index!(n.as_index_operator_write_node()?),
        Node::IndexOrWriteNode { .. } => index!(n.as_index_or_write_node()?),
        Node::IndexAndWriteNode { .. } => index!(n.as_index_and_write_node()?),
        _ => return None,
    })
}

/// Parser's `static_regexp_node`: a regexp literal whose parts are all
/// `str`. Below Ruby 3.3 (`legacy`) the Parser gem also folds
/// interpolations (`begin`s, nested ones included) of nothing but `str`s
/// (`/#{"x"}/`, `/#{}/`, `/#{("x")}/`, `/#{__FILE__}/`).
fn static_regexp(n: &Node<'_>, legacy: bool, raw: &[u8]) -> bool {
    match n {
        Node::RegularExpressionNode { .. } => true,
        Node::InterpolatedRegularExpressionNode { .. } if legacy => n
            .as_interpolated_regular_expression_node()
            .expect("regexp")
            .parts()
            .iter()
            .all(|p| static_part(&p, raw)),
        _ => false,
    }
}

/// A `str`, or a `begin` (interpolation, parentheses) of `str`s only.
fn static_part(n: &Node<'_>, raw: &[u8]) -> bool {
    if let Some(s) = n.as_string_node() {
        let opening = s.opening_loc().map(|l| l.as_slice()).unwrap_or(b"");
        return parser_str(opening, loc(&s.content_loc()), raw);
    }
    // A `<<~` heredoc Prism splits at its line continuations.
    if let Some(s) = n.as_interpolated_string_node()
        && let Some(opening) = s.opening_loc()
        && opening.as_slice().starts_with(b"<<")
        && s.parts().iter().all(|p| p.as_string_node().is_some())
    {
        let parts = s.parts();
        let content = match (parts.iter().next(), parts.iter().last()) {
            (Some(f), Some(l)) => (range(&f).0, range(&l).1),
            _ => return false,
        };
        return parser_str(opening.as_slice(), content, raw);
    }
    if n.as_source_file_node().is_some() {
        return true;
    }
    let body = if let Some(e) = n.as_embedded_statements_node() {
        e.statements().map(|s| s.as_node())
    } else if let Some(p) = n.as_parentheses_node() {
        p.body()
    } else {
        return false;
    };
    match body {
        None => true,
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().all(|x| static_part(&x, raw)),
            None => static_part(&b, raw),
        },
    }
}

/// Whether a string literal (its opening and content) is a Parser `str`
/// rather than a `dstr`:
/// Parser splits a string literal at each line break in its source (but
/// a line continuation in an interpolating literal, or the last one), and
/// an empty heredoc is a `dstr` too.
fn parser_str(opening: &[u8], content: (usize, usize), raw: &[u8]) -> bool {
    let heredoc = opening.starts_with(b"<<");
    if heredoc && content.0 == content.1 {
        return false;
    }
    let interpolating = !(opening.starts_with(b"'")
        || opening.starts_with(b"%q")
        || (heredoc && opening.contains(&b'\'')));
    let bytes = &raw[content.0..content.1];
    !bytes.iter().enumerate().any(|(i, &b)| {
        if b != b'\n' || i + 1 == bytes.len() {
            return false;
        }
        let backslashes = bytes[..i].iter().rev().take_while(|&&c| c == b'\\').count();
        !(interpolating && backslashes % 2 == 1)
    })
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

fn each_node<'pr>(root: &Node<'pr>, f: &mut dyn FnMut(&Node<'pr>, &[Node<'pr>])) {
    let mut e = Each { stack: vec![], f };
    e.visit(root);
}

/// A Prism `IfNode`/`UnlessNode` that is a `case`/`in` guard (`if_guard` /
/// `unless_guard` in Parser).
fn is_guard(node: &Node<'_>, parent: Option<&Node<'_>>) -> bool {
    parent
        .and_then(|p| p.as_in_node())
        .is_some_and(|i| range(&i.pattern()) == range(node))
}

/// Parser `if` nodes: Prism's `IfNode`/`UnlessNode` but guards.
fn is_parser_if(node: &Node<'_>, stack: &[Node<'_>]) -> bool {
    matches!(node, Node::IfNode { .. } | Node::UnlessNode { .. }) && !is_guard(node, stack.last())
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
            return true;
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
        | Node::LocalVariableAndWriteNode { .. } => !in_pattern(node, stack),
        Node::LocalVariableTargetNode { .. } => {
            !matches!(stack.last(), Some(Node::MatchWriteNode { .. })) && !in_pattern(node, stack)
        }
        _ => false,
    }
}

/// Ruby's `\s`.
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r')
}

static DISABLES_COP: crate::config::regex::Lazy = crate::config::regex::Lazy::new(
    r"#\s*rubocop\s*:\s*(disable|todo)\s*([^,],)*\s*(all|Style/IfUnlessModifier)",
);

// ---------------------------------------------------------------------------
// Parser parents

/// How a Prism node on the stack stands for a Parser node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sub {
    Plain,
    /// A call/`super` with a literal block, as its `send`/`super` part.
    Send,
    /// A call/`super` with a literal block, as the Parser `block`.
    Block,
    /// `a.b += 1`, `a[i] ||= 1` (`Call`/`Index` `*WriteNode`s): the
    /// Parser `send` (`a.b`, `a[i]`) that is the `op_asgn`'s target. A
    /// receiver, index or block argument of the node is its child; the
    /// value is the `op_asgn`'s.
    Target,
    /// A `RescueNode`'s exceptions as the Parser `array` that is the
    /// `resbody`'s first child.
    Exceptions,
}

/// A Parser node: a stack index and how to read it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PRef {
    i: usize,
    sub: Sub,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Begin,
    KwBegin,
    If { ternary: bool },
    Def { endless: bool },
    Call,
    Block,
    Array,
    Pair,
    Hash,
    And,
    Or,
    Assign,
    Yield,
    Super,
    While,
    Other,
}

struct Walker<'a, 'pr> {
    src: &'a SourceFile,
    raw: &'a [u8],
    cfg: &'a Settings,
    /// (0-based line, comment): `comment_index`.
    by_line: Vec<(usize, Comment)>,
    /// `processed_source.comment_config`.
    cc: Option<&'a CommentConfig>,
    ignore_disable_comments: bool,
    stack: Vec<Node<'pr>>,
    ignored: Vec<(usize, usize)>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        let is_if = matches!(node, Node::IfNode { .. } | Node::UnlessNode { .. });
        self.stack.push(node);
        if is_if {
            self.on_if();
        }
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    typed_children_all!();
}

impl<'pr> Walker<'_, 'pr> {
    // -- source helpers ----------------------------------------------------

    fn line(&self, pos: usize) -> usize {
        self.src.line_index().line_of(pos)
    }

    fn col(&self, pos: usize) -> usize {
        self.src.line_index().line_col(pos).1
    }

    fn text(&self, r: (usize, usize)) -> Cow<'_, str> {
        self.src.text(r.0, r.1)
    }

    /// Line `line0` as upstream measures it: [`SourceFile::line_text`],
    /// except that a binary (ASCII-8BIT) source's lines are byte strings,
    /// so each non-ASCII byte is one character (`'\u{80}'`, which no ASCII
    /// pattern matches), as in `Layout/LineLength`.
    fn measured_line(&self, line0: usize) -> Cow<'_, str> {
        if self.src.encoding().is_binary() {
            Cow::Owned(bytes_as_chars(&self.src.line_bytes(line0)))
        } else {
            self.src.line_text(line0)
        }
    }

    /// [`Self::text`], measured as [`Self::measured_line`] measures.
    fn measured_text(&self, r: (usize, usize)) -> Cow<'_, str> {
        if self.src.encoding().is_binary() {
            let mut bytes = vec![];
            self.src.buffer_bytes(r.0, r.1, &mut bytes);
            Cow::Owned(bytes_as_chars(&bytes))
        } else {
            self.text(r)
        }
    }

    fn comment_at(&self, line0: usize) -> Option<Comment> {
        self.by_line
            .binary_search_by_key(&line0, |(l, _)| *l)
            .ok()
            .map(|i| self.by_line[i].1)
    }

    /// `contains_comment?` for lines `first..=last`.
    fn comment_in_lines(&self, first: usize, last: usize) -> bool {
        let i = self.by_line.partition_point(|(l, _)| *l < first);
        self.by_line.get(i).is_some_and(|(l, _)| *l <= last)
    }

    /// `line_length`: characters, leading tabs widened.
    fn line_length(&self, line: &str) -> i64 {
        line.chars().count() as i64 + self.indentation_difference(line)
    }

    fn indentation_difference(&self, line: &str) -> i64 {
        let mut chars = line.chars().peekable();
        let Some(&first) = chars.peek() else {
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
        index * (self.cfg.tab_width - 1)
    }

    // -- Parser nodes --------------------------------------------------------

    /// Whether a call is Parser's `match_with_lvasgn` rather than a `send`:
    /// infix `=~` on a static regexp literal (`match_op`), named captures
    /// or not.
    fn match_op(&self, c: &ruby_prism::CallNode<'_>) -> bool {
        c.name().as_slice() == b"=~"
            && c.call_operator_loc().is_none()
            && c.receiver()
                .is_some_and(|r| static_regexp(&r, self.cfg.legacy_static_regexp, self.raw))
    }

    /// Parser node `==` (structural).
    fn parser_equal(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        use std::os::unix::ffi::OsStrExt;
        let enc = self.src.encoding();
        super::util::ParserEq {
            src: self.raw,
            file_path: Some(self.src.path.as_os_str().as_bytes()),
            fold_signed_numeric: self.cfg.whitequark,
            legacy_static_regexp: self.cfg.legacy_static_regexp,
            it_blocks: self.cfg.it_blocks,
            stale_heredoc_hash: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: self.cfg.numblock,
        }
        .equal(a, b)
    }

    /// The receiver of a Parser `send` ([`Kind::Call`]).
    fn call_receiver(&self, r: PRef) -> Option<Node<'pr>> {
        let n = &self.stack[r.i];
        if r.sub == Sub::Target {
            return op_asgn_target(n)?.receiver;
        }
        if let Some(c) = n.as_call_node() {
            c.receiver()
        } else if let Some(c) = n.as_call_target_node() {
            Some(c.receiver())
        } else {
            n.as_index_target_node().map(|c| c.receiver())
        }
    }

    // -- Parser parents ----------------------------------------------------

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

    /// The Parser parent of `r`.
    fn parent(&self, r: PRef) -> Option<PRef> {
        match r.sub {
            Sub::Send => {
                return Some(PRef {
                    i: r.i,
                    sub: Sub::Block,
                });
            }
            Sub::Target | Sub::Exceptions => {
                return Some(PRef {
                    i: r.i,
                    sub: Sub::Plain,
                });
            }
            Sub::Plain | Sub::Block => {}
        }
        let mut j = r.i.checked_sub(1)?;
        loop {
            let p = &self.stack[j];
            // The child of `p` on the way down.
            let below = range(&self.stack[j + 1]);
            match p {
                Node::StatementsNode { .. } => {
                    if self.begin_statements(j) {
                        return Some(PRef {
                            i: j,
                            sub: Sub::Plain,
                        });
                    }
                }
                // A `MatchWriteNode`'s call is the `match_with_lvasgn`.
                Node::ArgumentsNode { .. }
                | Node::ElseNode { .. }
                | Node::ProgramNode { .. }
                | Node::MatchWriteNode { .. } => {}
                Node::BlockNode { .. } => {
                    // The owner call (or `super`) is the Parser block.
                    return j.checked_sub(1).map(|i| PRef { i, sub: Sub::Block });
                }
                _ if has_literal_block(p) => {
                    return Some(PRef {
                        i: j,
                        sub: Sub::Send,
                    });
                }
                _ if op_asgn_target(p).is_some() => {
                    let value = op_asgn_target(p).expect("target").value;
                    return Some(PRef {
                        i: j,
                        sub: if range(&value) == below {
                            Sub::Plain
                        } else {
                            Sub::Target
                        },
                    });
                }
                Node::RescueNode { .. }
                    if p.as_rescue_node()
                        .expect("rescue")
                        .exceptions()
                        .iter()
                        .any(|e| range(&e) == below) =>
                {
                    return Some(PRef {
                        i: j,
                        sub: Sub::Exceptions,
                    });
                }
                _ => {
                    return Some(PRef {
                        i: j,
                        sub: Sub::Plain,
                    });
                }
            }
            j = j.checked_sub(1)?;
        }
    }

    fn kind(&self, r: PRef) -> Kind {
        let n = &self.stack[r.i];
        match r.sub {
            Sub::Block => return Kind::Block,
            Sub::Target => return Kind::Call,
            Sub::Exceptions => return Kind::Array,
            Sub::Send => {
                return if matches!(n, Node::CallNode { .. }) {
                    Kind::Call
                } else if matches!(n, Node::SuperNode { .. }) {
                    Kind::Super
                } else {
                    Kind::Other
                };
            }
            Sub::Plain => {}
        }
        match n {
            Node::StatementsNode { .. }
            | Node::ParenthesesNode { .. }
            | Node::EmbeddedStatementsNode { .. } => Kind::Begin,
            Node::BeginNode { .. } => {
                let b = n.as_begin_node().expect("begin");
                if b.begin_keyword_loc().is_some()
                    && b.rescue_clause().is_none()
                    && b.ensure_clause().is_none()
                {
                    Kind::KwBegin
                } else {
                    Kind::Other
                }
            }
            Node::IfNode { .. } => {
                if is_guard(n, r.i.checked_sub(1).map(|p| &self.stack[p])) {
                    Kind::Other
                } else {
                    Kind::If {
                        ternary: n.as_if_node().expect("if").if_keyword_loc().is_none(),
                    }
                }
            }
            Node::UnlessNode { .. } => {
                if is_guard(n, r.i.checked_sub(1).map(|p| &self.stack[p])) {
                    Kind::Other
                } else {
                    Kind::If { ternary: false }
                }
            }
            Node::DefNode { .. } => Kind::Def {
                endless: n.as_def_node().expect("def").equal_loc().is_some(),
            },
            // `/re/ =~ x` is a `match_with_lvasgn`, not a `send`.
            Node::CallNode { .. } if self.match_op(&n.as_call_node().expect("call")) => Kind::Other,
            // `a.b, c = ...`, `rescue => a[i]`: Parser `send`s.
            Node::CallNode { .. } | Node::CallTargetNode { .. } | Node::IndexTargetNode { .. } => {
                Kind::Call
            }
            Node::LambdaNode { .. } => Kind::Block,
            Node::ArrayNode { .. } => Kind::Array,
            Node::AssocNode { .. } => Kind::Pair,
            Node::HashNode { .. } | Node::KeywordHashNode { .. } => Kind::Hash,
            Node::AndNode { .. } => Kind::And,
            Node::OrNode { .. } => Kind::Or,
            Node::YieldNode { .. } => Kind::Yield,
            Node::SuperNode { .. } => Kind::Super,
            Node::WhileNode { .. } | Node::UntilNode { .. } => Kind::While,
            _ if is_assignment(n) => Kind::Assign,
            _ => Kind::Other,
        }
    }

    /// The source range of the Parser node `r`.
    fn pref_range(&self, r: PRef) -> (usize, usize) {
        let n = &self.stack[r.i];
        match (r.sub, n.as_call_node()) {
            (Sub::Send, Some(c)) => super::util::send_range(&c),
            (Sub::Target, _) => (range(n).0, op_asgn_target(n).expect("target").end),
            (Sub::Exceptions, _) => {
                let e = n.as_rescue_node().expect("rescue").exceptions();
                match (e.iter().next(), e.iter().last()) {
                    (Some(f), Some(l)) => (range(&f).0, range(&l).1),
                    _ => range(n),
                }
            }
            _ => range(n),
        }
    }

    /// The Parser children of `r` that are nodes, for the kinds the cop
    /// looks into (empty for the others).
    fn children(&self, r: PRef) -> Vec<Node<'pr>> {
        let n = &self.stack[r.i];
        let mut out = vec![];
        match self.kind(r) {
            Kind::Begin => {
                if let Some(s) = n.as_statements_node() {
                    out.extend(s.body().iter());
                } else if let Some(p) = n.as_parentheses_node() {
                    if let Some(b) = p.body() {
                        match b.as_statements_node() {
                            Some(s) => out.extend(s.body().iter()),
                            None => out.push(b),
                        }
                    }
                } else if let Some(e) = n.as_embedded_statements_node()
                    && let Some(s) = e.statements()
                {
                    out.extend(s.body().iter());
                }
            }
            Kind::KwBegin => {
                if let Some(s) = n.as_begin_node().and_then(|b| b.statements()) {
                    out.extend(s.body().iter());
                }
            }
            Kind::If { .. } => {
                if let Some(i) = n.as_if_node() {
                    out.push(i.predicate());
                    out.extend(branch_node(i.statements()));
                    if let Some(s) = i.subsequent() {
                        match s.as_else_node() {
                            Some(e) => out.extend(branch_node(e.statements())),
                            None => out.push(s),
                        }
                    }
                } else if let Some(u) = n.as_unless_node() {
                    out.push(u.predicate());
                    out.extend(branch_node(u.else_clause().and_then(|e| e.statements())));
                    out.extend(branch_node(u.statements()));
                }
            }
            Kind::While => {
                if let Some(w) = n.as_while_node() {
                    out.push(w.predicate());
                    out.extend(branch_node(w.statements()));
                } else if let Some(w) = n.as_until_node() {
                    out.push(w.predicate());
                    out.extend(branch_node(w.statements()));
                }
            }
            Kind::And => {
                let a = n.as_and_node().expect("and");
                out.push(a.left());
                out.push(a.right());
            }
            Kind::Or => {
                let a = n.as_or_node().expect("or");
                out.push(a.left());
                out.push(a.right());
            }
            Kind::Array => match n.as_rescue_node() {
                Some(r) => out.extend(r.exceptions().iter()),
                None => out.extend(n.as_array_node().expect("array").elements().iter()),
            },
            Kind::Hash => {
                if let Some(h) = n.as_hash_node() {
                    out.extend(h.elements().iter());
                } else if let Some(h) = n.as_keyword_hash_node() {
                    out.extend(h.elements().iter());
                }
            }
            Kind::Call if r.sub == Sub::Target => {
                let t = op_asgn_target(n).expect("target");
                out.extend(t.receiver);
                out.extend(t.arguments);
            }
            Kind::Call => {
                if let Some(c) = n.as_call_target_node() {
                    out.push(c.receiver());
                } else if let Some(c) = n.as_index_target_node() {
                    out.push(c.receiver());
                    if let Some(a) = c.arguments() {
                        out.extend(a.arguments().iter());
                    }
                    out.extend(c.block().map(|b| b.as_node()));
                } else if let Some(c) = n.as_call_node() {
                    out.extend(c.receiver());
                    if let Some(a) = c.arguments() {
                        out.extend(a.arguments().iter());
                    }
                    if let Some(b) = c.block()
                        && b.as_block_argument_node().is_some()
                    {
                        out.push(b);
                    }
                }
            }
            Kind::Yield => {
                if let Some(a) = n.as_yield_node().and_then(|y| y.arguments()) {
                    out.extend(a.arguments().iter());
                }
            }
            Kind::Super => {
                if let Some(s) = n.as_super_node() {
                    if let Some(a) = s.arguments() {
                        out.extend(a.arguments().iter());
                    }
                    if let Some(b) = s.block()
                        && b.as_block_argument_node().is_some()
                    {
                        out.push(b);
                    }
                }
            }
            // The rest only matter for `left_siblings`; any child list
            // in the Parser order will do.
            Kind::Pair => {
                let p = n.as_assoc_node().expect("pair");
                out.push(p.key());
                out.push(p.value());
            }
            Kind::Other => {
                if let Some(c) = n.as_case_node() {
                    out.extend(c.predicate());
                    out.extend(c.conditions().iter());
                    out.extend(branch_node(c.else_clause().and_then(|e| e.statements())));
                } else if let Some(c) = n.as_case_match_node() {
                    out.extend(c.predicate());
                    out.extend(c.conditions().iter());
                    out.extend(branch_node(c.else_clause().and_then(|e| e.statements())));
                } else if let Some(w) = n.as_when_node() {
                    out.extend(w.conditions().iter());
                    out.extend(branch_node(w.statements()));
                } else if let Some(r) = n.as_rescue_node() {
                    // `(resbody (array ...) (lvasgn :e) body)`.
                    out.extend(r.reference());
                    out.extend(branch_node(r.statements()));
                } else if let Some(f) = n.as_for_node() {
                    out.push(f.index());
                    out.push(f.collection());
                    out.extend(branch_node(f.statements()));
                } else if let Some(b) = n.as_begin_node() {
                    // `(rescue body resbody... else)`, or `(ensure body
                    // ...)` whose ensure part is the `EnsureNode`'s.
                    out.extend(branch_node(b.statements()));
                    let mut rescue = b.rescue_clause();
                    while let Some(r) = rescue {
                        out.push(r.as_node());
                        rescue = r.subsequent();
                    }
                    out.extend(branch_node(b.else_clause().and_then(|e| e.statements())));
                } else if let Some(e) = n.as_ensure_node() {
                    // `(ensure body-or-rescue ensure_body)`.
                    let begin =
                        r.i.checked_sub(1)
                            .and_then(|p| self.stack[p].as_begin_node());
                    if let Some(b) = begin {
                        if b.rescue_clause().is_some() {
                            out.push(b.as_node());
                        } else {
                            out.extend(branch_node(b.statements()));
                        }
                    }
                    out.extend(branch_node(e.statements()));
                } else {
                    let args = if let Some(x) = n.as_return_node() {
                        x.arguments()
                    } else if let Some(x) = n.as_next_node() {
                        x.arguments()
                    } else if let Some(x) = n.as_break_node() {
                        x.arguments()
                    } else {
                        None
                    };
                    if let Some(a) = args {
                        out.extend(a.arguments().iter());
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// The index of the Parser node `child` among `parent`'s children.
    fn sibling_index(&self, parent: PRef, child: PRef) -> Option<(usize, Vec<Node<'pr>>)> {
        let target = self.pref_range(child);
        let children = self.children(parent);
        let i = children.iter().position(|c| range(c) == target)?;
        Some((i, children))
    }

    // -- the cop -----------------------------------------------------------

    fn on_if(&mut self) {
        let k = self.stack.len() - 1;
        let Some(node) = IfLike::of(&self.stack[k]) else {
            return;
        };
        // Ternaries and `elsif`s never get a message; guards aren't `if`s.
        if !node.if_or_unless(self.raw)
            || is_guard(&self.stack[k], k.checked_sub(1).map(|p| &self.stack[p]))
        {
            return;
        }
        let body = parser_body(node.statements());
        if let Body::One(b) = &body
            && b.as_def_node().is_some_and(|d| d.equal_loc().is_some())
        {
            return;
        }
        if self.stack[..k]
            .iter()
            .any(|a| matches!(a, Node::InterpolatedStringNode { .. }))
        {
            return;
        }
        let cond = node.predicate();
        if self.undefined_in_defined(k, &cond) || pattern_matching(&cond) {
            return;
        }
        let Some(msg) = self.message(k, &node, &body, &cond) else {
            return;
        };
        if self.modifier_sharing_line_in_logical_operator(k, &node) {
            return;
        }
        let Some(kw) = node.keyword_loc() else {
            return;
        };
        if !self.seen.insert(kw) {
            return;
        }
        let keyword = String::from_utf8_lossy(&self.raw[kw.0..kw.1]);
        let message = msg.replace("%s", &keyword);
        // `enabled_lines?(range)`: whether the corrector block runs.
        let disabled = !self.ignore_disable_comments
            && self
                .cc
                .is_some_and(|cc| cc.offense_disabled(COP_NAME, kw.0, kw.1));
        let nr = node.range();
        let edits = if disabled
            || self.ignored.iter().any(|&(b, e)| b <= nr.0 && nr.1 <= e)
            || self.another_modifier_if_on_same_line(k)
        {
            None
        } else {
            let edits = self.autocorrect(k, &node, &body, &cond);
            self.ignored.push(nr);
            Some(edits)
        };
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            kw.0,
            kw.1,
            edits,
        ));
    }

    /// `defined_nodes(condition).any? { defined_argument_is_undefined? }`.
    fn undefined_in_defined(&self, k: usize, cond: &Node<'pr>) -> bool {
        let mut args: Vec<Option<Vec<u8>>> = vec![];
        each_node(cond, &mut |n, _| {
            if let Some(d) = n.as_defined_node() {
                let v = d.value();
                if let Some(l) = v.as_local_variable_read_node() {
                    args.push(Some(l.name().as_slice().to_vec()));
                } else if v.as_it_local_variable_read_node().is_some() {
                    // An `lvar` in Prism's translation for 3.4 (an
                    // `itblock`'s), and a `send` (`it` called) otherwise:
                    // either way no `lvasgn` sibling can be named `it`.
                    args.push(None);
                } else if let Some(c) = v.as_call_node()
                    && !c.is_safe_navigation()
                    && !c.block().is_some_and(|b| b.as_block_node().is_some())
                    && !self.match_op(&c)
                {
                    // A `send`: `node_parts[0]` is its receiver, never a name.
                    args.push(None);
                }
            }
        });
        if args.is_empty() {
            return false;
        }
        let left = self.left_lvasgn_names(k);
        args.iter().any(|arg| match arg {
            None => true,
            Some(name) => !left.iter().any(|l| l == name),
        })
    }

    /// The names of the `lvasgn`s among `if_node.left_siblings`.
    fn left_lvasgn_names(&self, k: usize) -> Vec<Vec<u8>> {
        let me = PRef {
            i: k,
            sub: Sub::Plain,
        };
        let Some(p) = self.parent(me) else {
            return vec![];
        };
        let n = &self.stack[p.i];
        // `x += if ...`: `(op_asgn (lvasgn :x) :+ (if ...))`.
        let lvar_op_asgn = if let Some(w) = n.as_local_variable_operator_write_node() {
            Some(w.name())
        } else if let Some(w) = n.as_local_variable_or_write_node() {
            Some(w.name())
        } else {
            n.as_local_variable_and_write_node().map(|w| w.name())
        };
        if let Some(name) = lvar_op_asgn {
            return vec![name.as_slice().to_vec()];
        }
        let Some((i, children)) = self.sibling_index(p, me) else {
            return vec![];
        };
        children[..i]
            .iter()
            .filter_map(|s| {
                if let Some(w) = s.as_local_variable_write_node() {
                    Some(w.name().as_slice().to_vec())
                } else {
                    // A `for` variable or `rescue => e`.
                    s.as_local_variable_target_node()
                        .map(|t| t.name().as_slice().to_vec())
                }
            })
            .collect()
    }

    fn message(
        &self,
        k: usize,
        node: &IfLike<'pr>,
        body: &Body<'pr>,
        cond: &Node<'pr>,
    ) -> Option<&'static str> {
        // `named_capture_in_condition?`: a `match_with_lvasgn`, with named
        // captures (`MatchWriteNode`) or without (`match_op`).
        let match_with_lvasgn = cond.as_match_write_node().is_some()
            || cond.as_call_node().is_some_and(|c| self.match_op(&c));
        if self.single_line_as_modifier(k, node, body, cond) && !match_with_lvasgn {
            Some(if self.parenthesize(k) {
                MSG_USE_MODIFIER_PARENS
            } else {
                MSG_USE_MODIFIER
            })
        } else if self.too_long_due_to_modifier(k, node) {
            Some(MSG_USE_NORMAL)
        } else {
            None
        }
    }

    fn single_line_as_modifier(
        &self,
        k: usize,
        node: &IfLike<'pr>,
        body: &Body<'pr>,
        cond: &Node<'pr>,
    ) -> bool {
        let Body::One(b) = body else {
            return false;
        };
        if self.non_eligible_node(k, node)
            || b.as_parentheses_node().is_some()
            || {
                let r = range(b);
                self.comment_in_lines(self.line(r.0), self.line(r.1))
            }
            || non_eligible_condition(cond)
        {
            return false;
        }
        self.modifier_fits_on_single_line(k, node, b, cond)
    }

    fn non_eligible_node(&self, k: usize, node: &IfLike<'pr>) -> bool {
        if node.has_else() || node.modifier(self.raw) {
            return true;
        }
        let r = node.range();
        if self.nonempty_lines_over_3(r) {
            return true;
        }
        if self.comment_at(self.line(r.1)).is_some() {
            return true;
        }
        if self.first_line_comment(k).is_some() && self.code_after(node).is_some() {
            return true;
        }
        if self.chained(k) {
            return true;
        }
        if nested_conditional(node) {
            return true;
        }
        self.multiline_inside_collection(k, node)
    }

    /// `node.nonempty_line_count > 3`.
    fn nonempty_lines_over_3(&self, r: (usize, usize)) -> bool {
        let mut count = 0;
        let mut nonempty = false;
        for &b in &self.raw[r.0..r.1] {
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

    /// `first_line_comment`: the comment on the node's first line unless it
    /// disables this cop.
    fn first_line_comment(&self, k: usize) -> Option<Comment> {
        let r = range(&self.stack[k]);
        let c = self.comment_at(self.line(r.0))?;
        let text = self.text((c.begin, c.end));
        if DISABLES_COP.is_match(&text) {
            None
        } else {
            Some(c)
        }
    }

    /// `code_after`: the text after the `end` keyword on its line.
    fn code_after(&self, node: &IfLike<'pr>) -> Option<String> {
        let (_, e) = node.end_loc()?;
        let (line0, col) = (self.line(e), self.col(e));
        let rest: String = self.measured_line(line0).chars().skip(col).collect();
        (!rest.is_empty()).then_some(rest)
    }

    /// `chained?`: the receiver of a call.
    fn chained(&self, k: usize) -> bool {
        let me = PRef {
            i: k,
            sub: Sub::Plain,
        };
        let Some(p) = self.parent(me) else {
            return false;
        };
        if self.kind(p) != Kind::Call {
            return false;
        }
        // `equal?(parent.receiver)`: identity.
        self.call_receiver(p)
            .is_some_and(|r| range(&r) == range(&self.stack[k]))
    }

    /// `find_containing_collection`.
    fn containing_collection(&self, k: usize) -> Option<PRef> {
        let p = self.parent(PRef {
            i: k,
            sub: Sub::Plain,
        })?;
        let x = if self.kind(p) == Kind::Begin {
            self.parent(p)?
        } else {
            p
        };
        match self.kind(x) {
            Kind::Array | Kind::Call | Kind::And | Kind::Or => Some(x),
            Kind::Pair => self.parent(x),
            _ => None,
        }
    }

    fn multiline_inside_collection(&self, k: usize, node: &IfLike<'pr>) -> bool {
        let Some(coll) = self.containing_collection(k) else {
            return false;
        };
        let (nb, _) = node.range();
        let node_first = self.line(nb);
        let node_end = node.end_loc().map(|(b, _)| self.line(b));
        self.children(coll).iter().any(|child| {
            let Some(inner) = unwrap_begin(child) else {
                return false;
            };
            let Some(inner) = IfLike::of(&inner) else {
                return false;
            };
            if inner.ternary() {
                return false;
            }
            let inner_first = self.line(inner.range().0);
            let inner_end = inner.end_loc().map(|(b, _)| self.line(b));
            node_end == Some(inner_first) || inner_end == Some(node_first)
        })
    }

    fn modifier_sharing_line_in_logical_operator(&self, k: usize, node: &IfLike<'pr>) -> bool {
        if !node.modifier(self.raw) {
            return false;
        }
        let Some(coll) = self.containing_collection(k) else {
            return false;
        };
        if !matches!(self.kind(coll), Kind::And | Kind::Or) {
            return false;
        }
        self.another_modifier_if_on_same_line(k)
    }

    fn another_modifier_if_on_same_line(&self, k: usize) -> bool {
        let Some(coll) = self.containing_collection(k) else {
            return false;
        };
        let me_node = &self.stack[k];
        let me = range(me_node);
        let line = self.line(me.0);
        let me_src = &self.raw[me.0..me.1];
        let raw = self.raw;
        let mut found = false;
        let mut check = |n: &Node<'pr>, stack: &[Node<'pr>]| {
            if found || !is_parser_if(n, stack) {
                return;
            }
            let Some(i) = IfLike::of(n) else {
                return;
            };
            let r = i.range();
            // `sibling != node` compares structure.
            if i.modifier(raw)
                && self.line(r.0) == line
                && r != me
                && !(&raw[r.0..r.1] == me_src || self.parser_equal(n, me_node))
            {
                found = true;
            }
        };
        let n = &self.stack[coll.i];
        if coll.sub == Sub::Target {
            let t = op_asgn_target(n).expect("target");
            for c in t.receiver.iter().chain(t.arguments.iter()) {
                each_node(c, &mut check);
            }
        } else if coll.sub == Sub::Exceptions {
            for e in n.as_rescue_node().expect("rescue").exceptions().iter() {
                each_node(&e, &mut check);
            }
        } else if coll.sub == Sub::Send {
            if let Some(c) = n.as_call_node() {
                if let Some(r) = c.receiver() {
                    each_node(&r, &mut check);
                }
                if let Some(a) = c.arguments() {
                    each_node(&a.as_node(), &mut check);
                }
            } else if let Some(s) = n.as_super_node()
                && let Some(a) = s.arguments()
            {
                each_node(&a.as_node(), &mut check);
            }
        } else {
            // The collection itself is never an `if`; its own guard status
            // doesn't matter.
            each_node(n, &mut check);
        }
        found
    }

    /// `parenthesize?`.
    fn parenthesize(&self, k: usize) -> bool {
        let Some(p) = self.parent(PRef {
            i: k,
            sub: Sub::Plain,
        }) else {
            return false;
        };
        match self.kind(p) {
            Kind::Assign
            | Kind::And
            | Kind::Or
            | Kind::Array
            | Kind::Pair
            | Kind::Call
            | Kind::Yield
            | Kind::Super => true,
            Kind::If { ternary } => ternary,
            Kind::Def { endless } => endless,
            _ => false,
        }
    }

    fn modifier_fits_on_single_line(
        &self,
        k: usize,
        node: &IfLike<'pr>,
        body: &Node<'pr>,
        cond: &Node<'pr>,
    ) -> bool {
        let Some(max) = self.cfg.max else {
            return true;
        };
        let parens = self.parenthesize(k);
        let (kb, _) = node.keyword_loc().expect("keyword");
        let (line0, col) = (self.line(kb), self.col(kb));
        let mut line: String = self.measured_line(line0).chars().take(col).collect();
        let form = self.to_modifier_form(k, node, body, cond, parens, &|b, e| {
            self.measured_text((b, e)).as_bytes().to_vec()
        });
        line.push_str(&String::from_utf8_lossy(&form));
        if let Some(after) = self.code_after(node) {
            line.push_str(&after);
        }
        let mut length = self.line_length(&line);
        if parens && self.cfg.space_inside_parens {
            length += 2;
        }
        length <= max
    }

    /// `to_modifier_form`, with sources taken through `get`.
    fn to_modifier_form(
        &self,
        k: usize,
        node: &IfLike<'pr>,
        body: &Node<'pr>,
        cond: &Node<'pr>,
        parens: bool,
        get: &dyn Fn(usize, usize) -> Vec<u8>,
    ) -> Vec<u8> {
        let kw = node.keyword_loc().expect("keyword");
        let mut expr = self.if_body_source(body, get);
        expr.push(b' ');
        expr.extend_from_slice(&self.raw[kw.0..kw.1]);
        expr.push(b' ');
        let c = range(cond);
        expr.extend_from_slice(&get(c.0, c.1));
        let mut out = if parens {
            let mut p = vec![b'('];
            p.extend(expr);
            p.push(b')');
            p
        } else {
            expr
        };
        if let Some(cm) = self.first_line_comment(k) {
            out.push(b' ');
            out.extend_from_slice(&get(cm.begin, cm.end));
        }
        out
    }

    fn if_body_source(&self, body: &Node<'pr>, get: &dyn Fn(usize, usize) -> Vec<u8>) -> Vec<u8> {
        let br = range(body);
        if let Some(c) = body.as_call_node()
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
            && statement_modifier::unparenthesized_call_with_omitted_value(&c)
        {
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
            out.extend(self.if_body_source(&v, get));
            out.extend_from_slice(&get(vr.1, br.1));
            return out;
        }
        get(br.0, br.1)
    }

    fn too_long_due_to_modifier(&self, k: usize, node: &IfLike<'pr>) -> bool {
        if !node.modifier(self.raw) {
            return false;
        }
        let r = node.range();
        let line0 = self.line(r.0);
        if line0 != self.line(r.1) {
            return false;
        }
        let line = self.measured_line(line0);
        !self.acceptable_line_length(&line, line0) && !self.another_statement_on_same_line(k)
    }

    /// `acceptable_line_length?`.
    fn acceptable_line_length(&self, line: &str, line0: usize) -> bool {
        let Some(max) = self.cfg.max else {
            return true;
        };
        if self.line_length(line) <= max {
            return true;
        }
        // `processed_source.comment_config.cop_enabled_at_line?`, directives
        // honoured even under `--ignore-disable-comments`.
        if self
            .cc
            .is_some_and(|cc| !cc.cop_enabled_at_line(LINE_LENGTH, line0))
        {
            return true;
        }
        // `matches_allowed_pattern?`. The patterns are plain ASCII, so they
        // match a binary line too (its high bytes as stand-ins).
        if self
            .cfg
            .allowed_patterns
            .iter()
            .any(|re| re.find(line).is_some())
        {
            return true;
        }
        if self.cfg.allow_cop_directives && self.directive_on_line(line0) {
            let before = before_comment(line.as_bytes());
            let before = String::from_utf8_lossy(before);
            let trimmed = before.trim_end_matches(|c: char| is_space(c) || c == '\0');
            return trimmed.chars().count() as i64 <= max;
        }
        self.allowed_by_uri(line, max)
    }

    fn directive_on_line(&self, line0: usize) -> bool {
        let Some(c) = self.comment_at(line0) else {
            return false;
        };
        let text = c.text(self.raw).to_vec();
        crate::directives::DirectiveComment::new(Some(c), text, line0 as i64 + 1).is_directive()
    }

    fn allowed_by_uri(&self, line: &str, max: i64) -> bool {
        let Some(re) = &self.cfg.uri else {
            return false;
        };
        let mut last = None;
        for (b, e) in re.find_iter(line) {
            if valid_uri(&line[b..e]) {
                last = Some((b, e));
            }
        }
        let Some((b, e)) = last else {
            return false;
        };
        let chars: Vec<char> = line.chars().collect();
        let begin = line[..b].chars().count() as i64;
        let end = line[..e].chars().count() as i64;
        let Some(end) = self.extend_end_position(line, &chars, end) else {
            return false;
        };
        let diff = self.indentation_difference(line);
        let (begin, end) = (begin + diff, end + diff);
        if begin < max && end < max {
            return false;
        }
        begin < max && end == self.line_length(line)
    }

    /// `extend_end_position`; `None` where upstream raises.
    fn extend_end_position(&self, line: &str, chars: &[char], mut end: i64) -> Option<i64> {
        let len = chars.len() as i64;
        let ll = self.line_length(line);
        // `line[end..ll]`: `None` past the end.
        let slice = |from: i64| -> Option<&[char]> {
            if from > len || from < 0 {
                return None;
            }
            let to = (ll + 1).clamp(from, len);
            Some(&chars[from as usize..to as usize])
        };
        if chars.last() == Some(&'}') && chars[..chars.len() - 1].contains(&'{') {
            let rest = slice(end)?;
            let last = rest.iter().rposition(|&c| c == '}')?;
            end += last as i64 + 1;
        }
        if let Some(rest) = slice(end) {
            let run = rest.iter().take_while(|&&c| !is_space(c)).count();
            end += run as i64;
        }
        Some(end)
    }

    fn another_statement_on_same_line(&self, k: usize) -> bool {
        let last_line = self.line(range(&self.stack[k]).1);
        let mut cur = PRef {
            i: k,
            sub: Sub::Plain,
        };
        loop {
            let Some(p) = self.parent(cur) else {
                return false;
            };
            if self.kind(p) == Kind::Begin {
                let Some((i, children)) = self.sibling_index(p, cur) else {
                    return false;
                };
                return children
                    .get(i + 1)
                    .is_some_and(|s| self.line(range(s).0) == last_line);
            }
            cur = p;
        }
    }

    // -- autocorrection ----------------------------------------------------

    fn autocorrect(
        &self,
        k: usize,
        node: &IfLike<'pr>,
        body: &Body<'pr>,
        cond: &Node<'pr>,
    ) -> Vec<Edit> {
        let raw = self.raw;
        let src = self.src;
        let get = |b: usize, e: usize| {
            let mut out = vec![];
            src.buffer_bytes(b, e, &mut out);
            out
        };
        let nr = node.range();
        let Body::One(body) = body else {
            return vec![];
        };
        let kw = node.keyword_loc().expect("keyword");
        let keyword = &raw[kw.0..kw.1];
        let mut edits = vec![];
        let replacement = if node.modifier(raw) {
            let indent = " ".repeat(self.col(nr.0));
            let br = range(body);
            let cr = range(cond);
            let comment = self.comment_at(self.line(nr.0));
            let heredocs = heredoc_ranges_in(&self.stack[k], self);
            if let Some(c) = comment
                && self.too_long_due_to_comment_after_modifier(nr, c)
            {
                let mut b = c.begin;
                while b > 0 && matches!(raw[b - 1], b' ' | b'\t') {
                    b -= 1;
                }
                while b > 0 && raw[b - 1] == b'\n' {
                    b -= 1;
                }
                edits.push(edit(b, c.end, vec![]));
                let mut out = get(c.begin, c.end);
                out.push(b'\n');
                out.extend_from_slice(indent.as_bytes());
                out.extend(get(br.0, br.1));
                out.push(b' ');
                out.extend_from_slice(keyword);
                out.push(b' ');
                out.extend(get(cr.0, cr.1));
                out
            } else if !heredocs.is_empty() {
                for &(b, e) in &heredocs {
                    edits.push(super::util::whole_lines_removal(raw, b, e));
                }
                let mut parts: Vec<Vec<u8>> = vec![];
                let mut first = keyword.to_vec();
                first.push(b' ');
                first.extend(get(cr.0, cr.1));
                parts.push(first);
                for (b, e) in heredoc_ranges_in(cond, self) {
                    parts.push(get(b, e));
                }
                let mut line = indent.clone().into_bytes();
                line.extend_from_slice(b"  ");
                line.extend(get(br.0, br.1));
                parts.push(line);
                for (b, e) in heredoc_ranges_in(body, self) {
                    parts.push(get(b, e));
                }
                let mut end = indent.into_bytes();
                end.extend_from_slice(b"end");
                parts.push(end);
                parts.join(&b'\n')
            } else {
                let mut out = keyword.to_vec();
                out.push(b' ');
                out.extend(get(cr.0, cr.1));
                out.push(b'\n');
                out.extend_from_slice(indent.as_bytes());
                out.extend_from_slice(b"  ");
                out.extend(get(br.0, br.1));
                out.push(b'\n');
                out.extend_from_slice(indent.as_bytes());
                out.extend_from_slice(b"end");
                out
            }
        } else {
            let parens = self.parenthesize(k);
            self.to_modifier_form(k, node, body, cond, parens, &get)
        };
        edits.push(edit(nr.0, nr.1, replacement));
        edits.sort_by_key(|e| (e.begin, e.end));
        edits
    }

    fn too_long_due_to_comment_after_modifier(&self, nr: (usize, usize), c: Comment) -> bool {
        let Some(max) = self.cfg.max else {
            return false;
        };
        let source_length = self.measured_line(self.line(nr.0)).chars().count() as i64;
        let comment_length = self.measured_text((c.begin, c.end)).chars().count() as i64;
        source_length - comment_length <= max && max <= source_length
    }
}

/// Whether an `AllowedPatterns` source is plainly ASCII, so that Ruby
/// builds a US-ASCII regexp that matches UTF-8 and binary lines alike
/// without raising. Conservatively false for anything that could give it a
/// fixed or non-ASCII encoding, or that the matcher may treat differently:
/// a non-ASCII character, `\p`/`\P`, `\u`, `\x` of 0x80 or more, `\o{..}`,
/// an octal escape of `\200` or more, `\M-`, `\C-`, `\c` and `\N`. Escapes
/// are found even inside regexp comments (bridging is always safe).
fn plain_ascii_pattern(source: &str) -> bool {
    if !source.is_ascii() {
        return false;
    }
    let b = source.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] != b'\\' {
            i += 1;
            continue;
        }
        let Some(&c) = b.get(i + 1) else {
            break;
        };
        match c {
            b'p' | b'P' | b'u' | b'o' | b'M' | b'C' | b'c' | b'N' => return false,
            b'x' => {
                let digits = b[i + 2..]
                    .iter()
                    .take(2)
                    .take_while(|d| d.is_ascii_hexdigit())
                    .count();
                if b.get(i + 2) == Some(&b'{')
                    || (digits > 0
                        && std::str::from_utf8(&b[i + 2..i + 2 + digits])
                            .ok()
                            .and_then(|h| u32::from_str_radix(h, 16).ok())
                            .is_some_and(|v| v >= 0x80))
                {
                    return false;
                }
            }
            b'0'..=b'7' => {
                let digits = b[i + 1..]
                    .iter()
                    .take(3)
                    .take_while(|d| (b'0'..=b'7').contains(d))
                    .count();
                let v = std::str::from_utf8(&b[i + 1..i + 1 + digits])
                    .ok()
                    .and_then(|o| u32::from_str_radix(o, 8).ok())
                    .unwrap_or(0);
                if v >= 0o200 {
                    return false;
                }
            }
            _ => {}
        }
        i += 2;
    }
    true
}

/// A binary source's bytes as text to measure and match: one character
/// per byte. A non-ASCII byte `b` becomes U+40000 + `b`, an unassigned code
/// point of its own: like a high byte in Ruby's binary matching it is in no
/// character class (`[[:cntrl:]]`, `[[:print:]]`, `\w`, `\s`, `\h`, ...)
/// and has no case folding, but matches `.`, negated classes and `\W`/`\S`;
/// distinct bytes stay distinct for backreferences. (U+0080 would be a
/// control character.)
fn bytes_as_chars(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&b| {
            if b < 0x80 {
                b as char
            } else {
                char::from_u32(0x40000 + b as u32).expect("plane 4 code point")
            }
        })
        .collect()
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

/// `pattern_matching_nodes(condition).any?`.
fn pattern_matching(cond: &Node<'_>) -> bool {
    let mut found = false;
    each_node(cond, &mut |n, _| {
        found |= matches!(
            n,
            Node::MatchPredicateNode { .. } | Node::MatchRequiredNode { .. }
        );
    });
    found
}

/// `non_eligible_condition?`: an `lvasgn` in the condition.
fn non_eligible_condition(cond: &Node<'_>) -> bool {
    let mut found = false;
    each_node(cond, &mut |n, stack| {
        found |= is_lvasgn(n, stack);
    });
    found
}

/// `nested_conditional?`: an `if` (not an `elsif`) in the body.
fn nested_conditional(node: &IfLike<'_>) -> bool {
    let Some(s) = node.statements() else {
        return false;
    };
    let mut found = false;
    each_node(&s.as_node(), &mut |n, stack| {
        if found || !is_parser_if(n, stack) {
            return;
        }
        let elsif = n
            .as_if_node()
            .and_then(|i| i.if_keyword_loc())
            .is_some_and(|l| l.as_slice() == b"elsif");
        found = !elsif;
    });
    found
}

/// `unwrap_begin`: a pair's value, a `begin`'s first child.
fn unwrap_begin<'pr>(child: &Node<'pr>) -> Option<Node<'pr>> {
    let node = match child.as_assoc_node() {
        Some(p) => p.value(),
        None => {
            // Re-fetch the child as an owned handle.
            return match child.as_parentheses_node() {
                Some(p) => first_of_parens(&p),
                None => IfLike::of(child).map(|i| match i {
                    IfLike::If(n) => n.as_node(),
                    IfLike::Unless(n) => n.as_node(),
                }),
            };
        }
    };
    match node.as_parentheses_node() {
        Some(p) => first_of_parens(&p),
        None => Some(node),
    }
}

fn first_of_parens<'pr>(p: &ruby_prism::ParenthesesNode<'pr>) -> Option<Node<'pr>> {
    let b = p.body()?;
    match b.as_statements_node() {
        Some(s) => s.body().iter().next(),
        None => Some(b),
    }
}

/// `wrapped_value`.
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

/// `heredoc_ranges_in(node)`: each heredoc's body through its terminator,
/// as whole lines (no final newline), minus those inside another.
fn heredoc_ranges_in(root: &Node<'_>, w: &Walker<'_, '_>) -> Vec<(usize, usize)> {
    let raw = w.raw;
    let index = w.src.line_index();
    let mut ranges: Vec<(usize, usize)> = vec![];
    each_node(root, &mut |n, _| {
        let (opening, body_start, closing) = if let Some(s) = n.as_string_node() {
            (
                s.opening_loc(),
                Some(s.content_loc().start() as usize),
                s.closing_loc(),
            )
        } else if let Some(s) = n.as_interpolated_string_node() {
            (
                s.opening_loc(),
                s.parts().iter().next().map(|p| range(&p).0),
                s.closing_loc(),
            )
        } else if let Some(s) = n.as_x_string_node() {
            (
                Some(s.opening_loc()),
                Some(s.content_loc().start() as usize),
                Some(s.closing_loc()),
            )
        } else if let Some(s) = n.as_interpolated_x_string_node() {
            (
                Some(s.opening_loc()),
                s.parts().iter().next().map(|p| range(&p).0),
                Some(s.closing_loc()),
            )
        } else {
            return;
        };
        let (Some(opening), Some(closing)) = (opening, closing) else {
            return;
        };
        if !opening.as_slice().starts_with(b"<<") {
            return;
        }
        let close_start = closing.start() as usize;
        let start = body_start.unwrap_or(close_start).min(close_start);
        let begin = index.line_start(index.line_of(start));
        // The end of the terminator's line, before its line break.
        let mut end = raw[close_start..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(raw.len(), |i| close_start + i);
        if end > close_start && raw[end - 1] == b'\r' && end < raw.len() {
            end -= 1;
        }
        ranges.push((begin, end));
    });
    let all = ranges.clone();
    ranges.retain(|r| {
        !all.iter().any(|o| {
            let lhs = (r.0 as i64 - o.0 as i64).signum() + (o.1 as i64 - r.1 as i64).signum();
            lhs >= if r.0 == r.1 { 2 } else { 1 }
        })
    });
    ranges
}

// ---------------------------------------------------------------------------
// URIs (`LineLengthHelp#uri_regexp`, `#valid_uri?`)

/// `URI::RFC2396_PARSER.make_regexp(nil).source` (uri 0.13.1), extended.
const X_ABS_URI: &str = r##"
        ([a-zA-Z][\-+.a-zA-Z\d]*):                           (?# 1: scheme)
        (?:
           ((?:[\-_.!~*'()a-zA-Z\d;?:@&=+$,]|%[a-fA-F\d]{2})(?:[\-_.!~*'()a-zA-Z\d;/?:@&=+$,\[\]]|%[a-fA-F\d]{2})*)                    (?# 2: opaque)
        |
           (?:(?:
             //(?:
                 (?:(?:((?:[\-_.!~*'()a-zA-Z\d;:&=+$,]|%[a-fA-F\d]{2})*)@)?        (?# 3: userinfo)
                   (?:((?:(?:[a-zA-Z0-9\-.]|%\h\h)+|\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}|\[(?:(?:[a-fA-F\d]{1,4}:)*(?:[a-fA-F\d]{1,4}|\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3})|(?:(?:[a-fA-F\d]{1,4}:)*[a-fA-F\d]{1,4})?::(?:(?:[a-fA-F\d]{1,4}:)*(?:[a-fA-F\d]{1,4}|\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}))?)\]))(?::(\d*))?))? (?# 4: host, 5: port)
               |
                 ((?:[\-_.!~*'()a-zA-Z\d$,;:@&=+]|%[a-fA-F\d]{2})+)                 (?# 6: registry)
               )
             |
             (?!//))                           (?# XXX: '//' is the mark for hostport)
             (/(?:[\-_.!~*'()a-zA-Z\d:@&=+$,]|%[a-fA-F\d]{2})*(?:;(?:[\-_.!~*'()a-zA-Z\d:@&=+$,]|%[a-fA-F\d]{2})*)*(?:/(?:[\-_.!~*'()a-zA-Z\d:@&=+$,]|%[a-fA-F\d]{2})*(?:;(?:[\-_.!~*'()a-zA-Z\d:@&=+$,]|%[a-fA-F\d]{2})*)*)*)?                    (?# 7: path)
           )(?:\?((?:[\-_.!~*'()a-zA-Z\d;/?:@&=+$,\[\]]|%[a-fA-F\d]{2})*))?                 (?# 8: query)
        )
        (?:\#((?:[\-_.!~*'()a-zA-Z\d;/?:@&=+$,\[\]]|%[a-fA-F\d]{2})*))?                  (?# 9: fragment)
      "##;

/// The `uri_regexp` for `URISchemes` (`None`: any scheme).
fn uri_regexp(schemes: Option<&[String]>) -> Result<onig::Regex, String> {
    let source = match schemes {
        None => X_ABS_URI.to_string(),
        Some([]) => "(?!)".to_string(),
        Some(list) => {
            let union: Vec<String> = list.iter().map(|s| regexp_escape(s)).collect();
            format!("(?=(?:{}):){}", union.join("|"), X_ABS_URI)
        }
    };
    crate::config::regex::compile(&source, 2).map_err(|e| format!("URI regexp: {e}"))
}

/// `Regexp.escape`, for use in an extended-mode pattern.
fn regexp_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            c if c.is_ascii() && !c.is_ascii_alphanumeric() && c != '_' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out
}

static RFC3986_URI: crate::config::regex::Lazy = crate::config::regex::Lazy::new(concat!(
    r"(?x)\A
    (?<seg>(?:%\h\h|[!$&-.0-9:;=@A-Z_a-z~/])){0}
    (?<URI>
      (?<scheme>[A-Za-z][+\-.0-9A-Za-z]*+):
      (?<hierpart>//
        (?<authority>
          (?:(?<userinfo>(?:%\h\h|[!$&-.0-9:;=A-Z_a-z~])*+)@)?
          (?<host>",
    r"(?<IPliteral>\[(?:(?<IPv6address>(?:\h{1,4}:){6}(?<ls32>\h{1,4}:\h{1,4}|(?<IPv4address>(?<decoctet>[1-9]\d|1\d{2}|2[0-4]\d|25[0-5]|\d)\.\g<decoctet>\.\g<decoctet>\.\g<decoctet>))|::(?:\h{1,4}:){5}\g<ls32>|\h{1,4}?::(?:\h{1,4}:){4}\g<ls32>|(?:(?:\h{1,4}:)?\h{1,4})?::(?:\h{1,4}:){3}\g<ls32>|(?:(?:\h{1,4}:){0,2}\h{1,4})?::(?:\h{1,4}:){2}\g<ls32>|(?:(?:\h{1,4}:){0,3}\h{1,4})?::\h{1,4}:\g<ls32>|(?:(?:\h{1,4}:){0,4}\h{1,4})?::\g<ls32>|(?:(?:\h{1,4}:){0,5}\h{1,4})?::\h{1,4}|(?:(?:\h{1,4}:){0,6}\h{1,4})?::)|(?<IPvFuture>v\h++\.[!$&-.0-9:;=A-Z_a-z~]++))\])|\g<IPv4address>|(?<regname>(?:%\h\h|[!$&-.0-9;=A-Z_a-z~])*+))",
    r"
          (?::(?<port>\d*+))?
        )
        (?<pathabempty>(?:/\g<seg>*+)?)
      | (?<pathabsolute>/((?!/)\g<seg>++)?)
      | (?<pathrootless>(?!/)\g<seg>++)
      | (?<pathempty>)
      )
      (?:\?(?<query>[^\#]*+))?
      (?:\#(?<fragment>(?:%\h\h|[!$&-.0-9:;=@A-Z_a-z~/?])*+))?
    )\z"
));

static RFC3986_RELATIVE_REF: crate::config::regex::Lazy = crate::config::regex::Lazy::new(concat!(
    r"(?x)\A
    (?<seg>(?:%\h\h|[!$&-.0-9:;=@A-Z_a-z~/])){0}
    (?<relativeref>
      (?<relativepart>//
        (?<authority>
          (?:(?<userinfo>(?:%\h\h|[!$&-.0-9:;=A-Z_a-z~])*+)@)?
          (?<host>",
    r"(?<IPliteral>\[(?:(?<IPv6address>(?:\h{1,4}:){6}(?<ls32>\h{1,4}:\h{1,4}|(?<IPv4address>(?<decoctet>[1-9]\d|1\d{2}|2[0-4]\d|25[0-5]|\d)\.\g<decoctet>\.\g<decoctet>\.\g<decoctet>))|::(?:\h{1,4}:){5}\g<ls32>|\h{1,4}?::(?:\h{1,4}:){4}\g<ls32>|(?:(?:\h{1,4}:)?\h{1,4})?::(?:\h{1,4}:){3}\g<ls32>|(?:(?:\h{1,4}:){0,2}\h{1,4})?::(?:\h{1,4}:){2}\g<ls32>|(?:(?:\h{1,4}:){0,3}\h{1,4})?::\h{1,4}:\g<ls32>|(?:(?:\h{1,4}:){0,4}\h{1,4})?::\g<ls32>|(?:(?:\h{1,4}:){0,5}\h{1,4})?::\h{1,4}|(?:(?:\h{1,4}:){0,6}\h{1,4})?::)|(?<IPvFuture>v\h++\.[!$&-.0-9:;=A-Z_a-z~]++))\])|\g<IPv4address>|(?<regname>(?:%\h\h|[!$&-.0-9;=A-Z_a-z~])*+)(?<!/))?",
    r"
          (?::(?<port>\d*+))?
        )
        (?<pathabempty>(?:/\g<seg>*+)?)
      | (?<pathabsolute>/\g<seg>*+)
      | (?<pathnoscheme>(?:%\h\h|[!$&-.0-9;=@A-Z_a-z~])++(?:/\g<seg>*+)?)
      | (?<pathempty>)
      )
      (?:\?(?<query>[^#]*+))?
      (?:\#(?<fragment>(?:%\h\h|[!$&-.0-9:;=@A-Z_a-z~/?])*+))?
    )\z"
));

/// `valid_uri?`: `URI.parse` (RFC 3986) accepts it.
fn valid_uri(s: &str) -> bool {
    s.is_ascii() && (RFC3986_URI.is_match(s) || RFC3986_RELATIVE_REF.is_match(s))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn settings(max: Option<i64>) -> Settings {
        Settings {
            max,
            tab_width: 2,
            allowed_patterns: vec![],
            allow_cop_directives: true,
            uri: Some(uri_regexp(Some(&["http".into(), "https".into()])).unwrap()),
            space_inside_parens: false,
            whitequark: true,
            legacy_static_regexp: true,
            it_blocks: false,
            numblock: true,
        }
    }

    fn run(src: &str, max: Option<i64>) -> Vec<(String, String, Vec<(usize, usize, String)>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let mut offs = check(&file, &parse, &settings(max), None, false);
        offs.sort_by_key(|o| o.begin);
        offs.into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    o.edits
                        .into_iter()
                        .map(|e| (e.begin, e.end, String::from_utf8(e.replacement).unwrap()))
                        .collect(),
                )
            })
            .collect()
    }

    #[test]
    fn simple_if() {
        let o = run("if a\n  b\nend\n", Some(80));
        assert_eq!(o.len(), 1);
        assert_eq!(o[0].0, "if");
        assert!(o[0].1.starts_with("Favor modifier `if` usage"));
        assert_eq!(o[0].2, vec![(0, 12, "b if a".to_string())]);
    }

    #[test]
    fn too_long_modifier() {
        let src = "foo(aaaaaaaaaa) if bbbbbbbbbbbbbbbbb\n";
        let o = run(src, Some(20));
        assert_eq!(o.len(), 1);
        assert_eq!(o[0].1, "Modifier form of `if` makes the line too long.");
        assert_eq!(
            o[0].2,
            vec![(
                0,
                36,
                "if bbbbbbbbbbbbbbbbb\n  foo(aaaaaaaaaa)\nend".to_string()
            )]
        );
    }

    #[test]
    fn parens_in_assignment() {
        let o = run("x = if a\n  b\nend\n", Some(80));
        assert_eq!(o.len(), 1);
        assert!(o[0].1.contains("Wrap the expression"));
        assert_eq!(o[0].2[0].2, "(b if a)");
    }

    #[test]
    fn op_asgn_and_masgn_targets_are_sends() {
        for src in [
            "(if a; b end).y += 1\n",
            "(if a; b end)[0] ||= 1\n",
            "(if a; b end).y, z = 1, 2\n",
            "x[if a; b end] += 1\n",
        ] {
            assert!(run(src, Some(80)).is_empty(), "{src}");
        }
    }

    #[test]
    fn match_with_lvasgn() {
        // `=~` on a static regexp: a `match_with_lvasgn`, as the condition
        // (named capture) and as the parent (not a `send`).
        for src in [
            "if /x/ =~ a; c end\n",
            "if %r{x} =~ a; c end\n",
            "if /#{\"x\"}/ =~ a; c end\n",
        ] {
            assert!(run(src, Some(80)).is_empty(), "{src}");
        }
        assert_eq!(run("if /#{x}/ =~ a; c end\n", Some(80)).len(), 1);
        let o = run("foo(/x/ =~ if a; b end)\n", Some(80));
        assert_eq!(o.len(), 1);
        assert!(o[0].1.contains("Another good alternative"));
        assert_eq!(o[0].2[0].2, "b if a");
    }

    #[test]
    fn nested_and_else_are_skipped() {
        assert!(run("if a\n  b\nelse\n  c\nend\n", Some(80)).is_empty());
        assert!(run("if a\n  b if c\nend\n", Some(80)).is_empty());
        assert!(run("x = 1\nunless defined?(y)\n  y = 2\nend\n", Some(80)).is_empty());
        assert_eq!(
            run("x = 1\nunless defined?(x)\n  x = 2\nend\n", Some(80)).len(),
            1
        );
    }

    #[test]
    fn disabled_line_length_always_fits() {
        let src = format!("if a\n  {}\nend\n", "b".repeat(200));
        assert_eq!(run(&src, None).len(), 1);
        assert!(run(&src, Some(80)).is_empty());
    }

    #[test]
    fn uri_regexps_compile() {
        assert!(valid_uri("http://example.com/foo"));
        assert!(valid_uri("foo::Bar"));
        assert!(!valid_uri("foo:a[1]"));
        let re = uri_regexp(None).unwrap();
        assert!(re.find("see http://x.y/z").is_some());
    }

    #[test]
    fn heredoc_correction() {
        let src = "foo(<<~EOS) if bbbbbbbbbbbbbbbbbbbbbbbbbbbb\n  text\nEOS\nbar\n";
        let o = run(src, Some(30));
        assert_eq!(o.len(), 1);
        assert_eq!(
            o[0].2,
            vec![
                (
                    0,
                    43,
                    "if bbbbbbbbbbbbbbbbbbbbbbbbbbbb\n  foo(<<~EOS)\n  text\nEOS\nend".to_string()
                ),
                (44, 55, String::new()),
            ]
        );
    }

    fn edits_of(raw: &[u8]) -> Vec<(usize, usize, Vec<u8>)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), raw.to_vec());
        let parse = ruby_prism::parse(raw);
        check(&file, &parse, &settings(Some(80)), None, false)
            .into_iter()
            .flat_map(|o| o.edits)
            .map(|e| (e.begin, e.end, e.replacement))
            .collect()
    }

    #[test]
    fn replacements_are_utf8_for_transcoded_sources() {
        let raw = b"# encoding: iso-8859-1\r\nif a\r\n  puts \"caf\xe9\"\r\nend\r\n";
        assert_eq!(
            edits_of(raw),
            vec![(24, 48, "puts \"caf\u{e9}\" if a".as_bytes().to_vec())]
        );
    }

    #[test]
    fn replacements_are_raw_bytes_for_binary_sources() {
        let raw = b"# encoding: binary\nif a\n  puts \"caf\xe9\"\nend\n";
        assert_eq!(
            edits_of(raw),
            vec![(19, 41, b"puts \"caf\xe9\" if a".to_vec())]
        );
    }

    #[test]
    fn binary_lines_are_measured_in_bytes() {
        let e = "\u{e9}".repeat(38);
        // 92 bytes, 54 characters: too long only as a byte string.
        let modifier = format!("foo(\"{e}\") if cond_x\n");
        let file = |s: &str, binary: bool| {
            let mut raw = if binary {
                b"# encoding: binary\n".to_vec()
            } else {
                vec![]
            };
            raw.extend_from_slice(s.as_bytes());
            raw
        };
        let offs = |raw: Vec<u8>| {
            let f = SourceFile::from_bytes(PathBuf::from("t.rb"), raw.clone());
            check(
                &f,
                &ruby_prism::parse(&raw),
                &settings(Some(80)),
                None,
                false,
            )
            .len()
        };
        assert_eq!(offs(file(&modifier, true)), 1);
        assert_eq!(offs(file(&modifier, false)), 0);
        let normal = format!("if cond_x\n  foo(\"{}\")\nend\n", "\u{e9}".repeat(34));
        assert_eq!(offs(file(&normal, true)), 0);
        assert_eq!(offs(file(&normal, false)), 1);
    }

    #[test]
    fn plain_ascii_patterns() {
        for s in [
            "a",
            "^\\s*# .*https?:\\/\\/.+",
            "\\x41",
            "\\x7f",
            "\\177",
            "\\1",
            "\\\\p{L}",
            "\\\\u00e9",
            "[[:alpha:]]",
            "\\h\\w\\s\\d\\X\\R",
            "(?x)a # b",
        ] {
            assert!(plain_ascii_pattern(s), "{s}");
        }
        for s in [
            "\u{e9}",
            "\\p{L}",
            "\\P{L}",
            "\\u00e9",
            "\\u0041",
            "\\xC3\\xA9",
            "\\x{e9}",
            "\\303\\251",
            "\\200",
            "\\o{351}",
            "\\M-a",
            "\\C-a",
            "\\ca",
            "\\N",
            "(?#\\p{L})x",
        ] {
            assert!(!plain_ascii_pattern(s), "{s}");
        }
    }

    #[test]
    fn binary_high_bytes_match_no_class() {
        let all: Vec<u8> = (0x80..=0xff).collect();
        let t = bytes_as_chars(&all);
        for re in [
            "[[:cntrl:]]",
            "[[:print:]]",
            "[[:graph:]]",
            "[[:alpha:]]",
            "[[:alnum:]]",
            "[[:punct:]]",
            "[[:space:]]",
            "[[:blank:]]",
            "[[:upper:]]",
            "[[:lower:]]",
            "[[:xdigit:]]",
            "[[:word:]]",
            "(?i)[[:upper:]]",
            "(?i)[[:lower:]]",
            "(?i)[a-z]",
            "(?u)\\w",
            "(?u)\\d",
            "(?u)\\s",
            "\\s",
            "\\h",
            "\\R",
            "(.)\\1",
            "(?i)(.)\\1",
        ] {
            let re = crate::config::regex::compile(re, 0).unwrap();
            assert!(re.find(&t).is_none(), "{re:?}");
        }
        for re in [
            "^..$",
            "^\\W\\W$",
            "^\\S\\S$",
            "^[^a]{2}$",
            "^[[:^cntrl:]]{2}$",
            "^\\H\\H$",
            "^\\X\\X$",
            "^[^\\x00-\\x7f]{2}$",
        ] {
            let re = crate::config::regex::compile(re, 0).unwrap();
            assert!(re.find(&bytes_as_chars(b"\xe9\xff")).is_some(), "{re:?}");
        }
    }
}
