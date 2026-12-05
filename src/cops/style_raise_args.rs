//! `Style/RaiseArgs`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` for receiver-less `raise`/`fail`
//! sends and checks their arguments for the `compact` or `exploded` style.
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send` is a `CallNode` without `&.` and without a literal
//!   `BlockNode` (with one it is a `block` node wrapping the send). The
//!   offense range is the send's, without the literal block (`send_range`).
//! * `node.arguments` is the `ArgumentsNode`'s list plus a `&blk`
//!   (`BlockArgumentNode`, Parser's `block_pass`). Keyword arguments are a
//!   `KeywordHashNode`, Parser's `hash` (rubocop-ast does not emit `kwargs`);
//!   `*` is a `SplatNode` without an expression (`forwarded_restarg`), `**`
//!   an `AssocSplatNode` without a value inside a `KeywordHashNode` (a
//!   `hash` holding `forwarded_kwrestarg`), `...` a `ForwardingArgumentsNode`.
//! * `node.parent` (for `parenthesize?`) is found on a stack of Prism
//!   ancestors. Prism's `ArgumentsNode` is no Parser node: the parent of an
//!   argument is the call/`super`/`yield` (or `return`/`break`/`next`, or an
//!   `Index*WriteNode`/`IndexTargetNode`, Parser's `send :[]`). A
//!   `StatementsNode` with several statements is a Parser `begin`; with one,
//!   the statement's parent is the node above (an endless `def`, a ternary
//!   `IfNode`, or a ternary's `ElseNode` whose parent is the ternary). The
//!   exception list of a `RescueNode` is Parser's `array` inside `resbody`.
//!   `AndNode`/`OrNode` are `and`/`or`, `ArrayNode` (also the implicit one of
//!   `a, b = 1, x` and `x = 1, 2`) is `array`, `AssocNode` is `pair`. A
//!   raise with a literal block has the `block` node as its parent.
//! * `heredoc?` (`each_node(:any_str).any?(&:heredoc?)`): a `StringNode`,
//!   `InterpolatedStringNode`, `XStringNode` or `InterpolatedXStringNode`
//!   whose opening starts with `<<`, at the node or anywhere below it.
//! * `ignore_node`/`inside_corrected_raise?` (`each_ancestor(:send)`): a
//!   raise whose corrector block ran is ignored while its arguments
//!   (including a `&blk`) are visited, not its literal block, which is not
//!   below the send in Parser. The block runs only when no directive
//!   disables any line of the offense (`enabled_lines?`).
//! * `const_name` of the `new` receiver: `Foo`, `A::B`, `::Foo` gives `Foo`,
//!   a non-constant namespace gives `::Name` (`"#{nil}::Name"`), anything
//!   else `nil` (which only a `~` entry in `AllowedCompactTypes` matches).

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ArgumentsNode, CallNode, ElseNode, EnsureNode, Node, RescueNode, StatementsNode, Visit,
};

pub const COP_NAME: &str = "Style/RaiseArgs";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RaiseArgs),
    notes: "spec corpus, 10 repos (own/default config), EnforcedStyle compact, \
            AllowedCompactTypes (exploded and compact): 0 diffs; autocorrect -a/-A on \
            rails/mastodon/discourse (default and compact) and specs -A: 0 diffs",
};

const EXPLODED_MSG: &str = "Provide an exception class and message as arguments to `%<method>s`.";
const COMPACT_MSG: &str = "Provide an exception object as an argument to `%<method>s`.";

pub struct RaiseArgs;

impl super::NativeCop for RaiseArgs {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `ConfigurableEnforcedStyle#style`: `to_sym`, checked against
        // `SupportedStyles`.
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) | Some(Value::Sym(s)) => s.as_str(),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a
                .iter()
                .map(|v| match v {
                    Value::Str(s) | Value::Sym(s) => Ok(s.clone()),
                    _ => Err("unsupported SupportedStyles".to_string()),
                })
                .collect::<Result<Vec<_>, _>>()?,
            _ => return Err("unsupported SupportedStyles".to_string()),
        };
        if !supported.iter().any(|s| s == style) {
            return Err(format!("unknown style {style}"));
        }
        let compact = match style {
            "compact" => true,
            "exploded" => false,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        // `Array(cop_config['AllowedCompactTypes']).include?(const_name)`:
        // only strings and `nil` can equal a `const_name`.
        let allowed = match cop_config.get("AllowedCompactTypes") {
            None | Some(Value::Nil) => vec![],
            Some(Value::Str(s)) => vec![Some(s.clone())],
            Some(Value::Array(a)) => a
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(Some(s.clone())),
                    Value::Nil => Some(None),
                    _ => None,
                })
                .collect(),
            Some(_) => vec![],
        };
        Ok(Box::new(Configured { compact, allowed }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    compact: bool,
    allowed: Vec<Option<String>>,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            src: file.source,
            stack: Vec::new(),
            ignored: 0,
            offenses: Vec::new(),
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// What a Prism ancestor is, as far as `requires_parens?` cares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// `ArgumentsNode`: not a Parser node.
    Args,
    /// `StatementsNode`; `one` when it holds a single statement (no
    /// Parser `begin`).
    Stmts {
        one: bool,
    },
    Else,
    /// A ternary `IfNode`.
    Ternary,
    /// An endless `def`.
    EndlessDef,
    /// `call`, `super`, `yield` (Parser's `send`/`csend` include index
    /// assignments).
    CallLike,
    /// `and`/`or`, `array`, `pair`, a `rescue` exception list: a direct
    /// child needs parentheses.
    Wrapping,
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Frame {
    kind: Kind,
    start: usize,
    end: usize,
}

fn kind_of(node: &Node<'_>) -> Kind {
    match node {
        Node::ArgumentsNode { .. } => Kind::Args,
        Node::StatementsNode { .. } => {
            let s = node.as_statements_node().unwrap();
            Kind::Stmts {
                one: s.body().iter().count() == 1,
            }
        }
        Node::ElseNode { .. } => Kind::Else,
        Node::IfNode { .. } => {
            if node.as_if_node().unwrap().if_keyword_loc().is_none() {
                Kind::Ternary
            } else {
                Kind::Other
            }
        }
        Node::DefNode { .. } => {
            if node.as_def_node().unwrap().equal_loc().is_some() {
                Kind::EndlessDef
            } else {
                Kind::Other
            }
        }
        Node::CallNode { .. }
        | Node::SuperNode { .. }
        | Node::YieldNode { .. }
        | Node::IndexAndWriteNode { .. }
        | Node::IndexOrWriteNode { .. }
        | Node::IndexOperatorWriteNode { .. }
        | Node::IndexTargetNode { .. } => Kind::CallLike,
        Node::AndNode { .. }
        | Node::OrNode { .. }
        | Node::ArrayNode { .. }
        | Node::AssocNode { .. }
        | Node::RescueNode { .. } => Kind::Wrapping,
        _ => Kind::Other,
    }
}

fn frame_of(node: &Node<'_>) -> Frame {
    let loc = node.location();
    Frame {
        kind: kind_of(node),
        start: loc.start() as usize,
        end: loc.end() as usize,
    }
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

/// A Parser `send`: a call without `&.` and without a literal block.
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(call)
}

/// Parser's `node.arguments`: the arguments plus a `&blk`.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

/// `use_new_method?`: `(send !nil? :new ...)`.
fn use_new_method<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = as_send(node)?;
    (call.receiver().is_some() && call.name().as_slice() == b"new").then_some(call)
}

/// `ACCEPTABLE_ARG_TYPES`: `hash forwarded_restarg splat
/// forwarded_kwrestarg forwarded_args`.
fn acceptable_exploded_args(args: &[Node<'_>]) -> bool {
    match args {
        [] => false,
        [arg] => matches!(
            arg,
            Node::HashNode { .. }
                | Node::KeywordHashNode { .. }
                | Node::SplatNode { .. }
                | Node::ForwardingArgumentsNode { .. }
        ),
        _ => true,
    }
}

/// `Node#const_name`.
fn const_name(node: &Node<'_>) -> Option<String> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(String::from_utf8_lossy(c.name().as_slice()).into_owned());
    }
    let p = node.as_constant_path_node()?;
    let short = p
        .name()
        .map(|n| String::from_utf8_lossy(n.as_slice()).into_owned())
        .unwrap_or_default();
    match p.parent() {
        None => Some(short),
        Some(ns) => Some(format!("{}::{short}", const_name(&ns).unwrap_or_default())),
    }
}

/// `heredoc?`: any string node at or below `node` is a heredoc.
fn heredoc(node: &Node<'_>) -> bool {
    let mut f = HeredocFinder(false);
    f.visit(node);
    f.0
}

struct HeredocFinder(bool);

fn is_heredoc_opening(loc: Option<ruby_prism::Location<'_>>) -> bool {
    loc.is_some_and(|l| l.as_slice().starts_with(b"<<"))
}

impl<'pr> Visit<'pr> for HeredocFinder {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.0 |= is_heredoc_opening(node.opening_loc());
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.0 |= is_heredoc_opening(node.opening_loc());
        if !self.0 {
            ruby_prism::visit_interpolated_string_node(self, node);
        }
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.0 |= is_heredoc_opening(Some(node.opening_loc()));
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.0 |= is_heredoc_opening(Some(node.opening_loc()));
        if !self.0 {
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }
    }
}

struct Walker<'c, 'a> {
    cfg: &'c Configured,
    file: &'c super::FileContext<'a>,
    src: &'a SourceFile,
    /// Prism ancestors of the node being visited (and the node itself).
    stack: Vec<Frame>,
    /// How many ignored raises the current node is an argument of.
    ignored: usize,
    offenses: Vec<Offense>,
}

/// A correction: `edits`-style replacement or a corrector tree.
enum Correction {
    Replace(usize, usize, String),
    Tree(Corrector),
}

impl Walker<'_, '_> {
    fn text(&self, node: &Node<'_>) -> String {
        let (b, e) = range(node);
        self.src.text(b, e).into_owned()
    }

    /// Visits a node reached through a typed field (not through `visit`, so
    /// without `visit_branch_node_enter`), with its frame pushed.
    fn framed(&mut self, node: Node<'_>, f: impl FnOnce(&mut Self)) {
        let frame = frame_of(&node);
        let pushed = self.stack.last() != Some(&frame);
        if pushed {
            self.stack.push(frame);
        }
        f(self);
        if pushed {
            self.stack.pop();
        }
    }

    /// `parenthesize?` for the raise whose parent frame is at `parent`.
    fn parenthesize(&self, call: &CallNode<'_>, parent: Option<usize>) -> bool {
        if parenthesized(call) {
            return true;
        }
        // A literal block makes the `block` node the parent.
        if call.block().is_some_and(|b| b.as_block_node().is_some()) {
            return false;
        }
        let Some(i) = parent else {
            return false;
        };
        let at = |j: Option<usize>| j.map(|j| self.stack[j].kind);
        match self.stack[i].kind {
            Kind::Ternary | Kind::EndlessDef | Kind::CallLike | Kind::Wrapping => true,
            Kind::Args => at(i.checked_sub(1)) == Some(Kind::CallLike),
            Kind::Stmts { one: true } => match at(i.checked_sub(1)) {
                Some(Kind::Ternary | Kind::EndlessDef) => true,
                Some(Kind::Else) => at(i.checked_sub(2)) == Some(Kind::Ternary),
                _ => false,
            },
            _ => false,
        }
    }

    /// `on_send` for a receiver-less `raise`/`fail`; returns whether the
    /// raise was ignored (`ignore_node`).
    fn check(&mut self, call: &CallNode<'_>, parent: Option<usize>) -> bool {
        let method = String::from_utf8_lossy(call.name().as_slice()).into_owned();
        let args = parser_args(call);
        let (begin, end) = super::util::send_range(call);
        if self.cfg.compact {
            if args.len() <= 1 {
                return false;
            }
            let exception = &args[0];
            if let Some(c) = as_send(exception)
                && parser_args(&c).first().is_some_and(|a| {
                    a.as_hash_node().is_some() || a.as_keyword_hash_node().is_some()
                })
            {
                return false;
            }
            if let Some(c) = use_new_method(exception)
                && super::util::has_parser_args(&c)
            {
                return false;
            }
            let message = COMPACT_MSG.replace("%<method>s", &method);
            self.add(begin, end, message, |w| {
                w.correct_to_compact(call, &args, &method, parent)
            })
        } else {
            if args.len() != 1 {
                return false;
            }
            let Some(new_call) = use_new_method(&args[0]) else {
                return false;
            };
            let new_args = parser_args(&new_call);
            if acceptable_exploded_args(&new_args) {
                return false;
            }
            let recv = new_call.receiver().unwrap();
            let ty = const_name(&recv);
            if self.cfg.allowed.contains(&ty) {
                return false;
            }
            let message = EXPLODED_MSG.replace("%<method>s", &method);
            self.add(begin, end, message, |w| {
                w.correct_to_exploded(call, &new_call, &new_args, &method, parent)
            })
        }
    }

    /// `add_offense` with `correct_raise`'s block.
    fn add(
        &mut self,
        begin: usize,
        end: usize,
        message: String,
        correct: impl FnOnce(&Self) -> Option<Correction>,
    ) -> bool {
        let yielded = self.file.enabled_lines(COP_NAME, begin, end);
        // `inside_corrected_raise?` returns before the correction and before
        // `ignore_node`.
        let inside = self.ignored > 0;
        let correction = if inside { None } else { correct(self) };
        let mut o = super::util::offense(COP_NAME, Severity::Convention, message, begin, end, None);
        match correction {
            Some(Correction::Replace(b, e, text)) => {
                o.correctable = true;
                o.edits = vec![crate::offense::Edit {
                    begin: b,
                    end: e,
                    replacement: text.into_bytes(),
                    replacement_json: None,
                }];
            }
            Some(Correction::Tree(c)) => {
                o.correctable = true;
                o.corrector = Some(c);
            }
            None => {}
        }
        self.offenses.push(o);
        yielded && !inside
    }

    fn correct_to_compact(
        &self,
        call: &CallNode<'_>,
        args: &[Node<'_>],
        method: &str,
        parent: Option<usize>,
    ) -> Option<Correction> {
        let exception = &args[0];
        let class_range = match use_new_method(exception) {
            Some(c) => range(&c.receiver().unwrap()),
            None => range(exception),
        };
        // `heredoc_message?`
        if parenthesized(call) && args.len() == 2 && heredoc(&args[1]) {
            let message = &args[1];
            let mut c = Corrector::new(self.src.raw.len());
            c.replace(class_range.1, range(message).0, ".new(").ok()?;
            c.insert_after(range(message).0, range(message).1, ")")
                .ok()?;
            return Some(Correction::Tree(c));
        }
        // `correction_exploded_to_compact` returns nil for more than one
        // message argument: `replace(node, nil)` leaves the corrector empty.
        if args.len() > 2 {
            return None;
        }
        let argument = self.text(&args[1]);
        let class = self.src.text(class_range.0, class_range.1).into_owned();
        let text = if self.parenthesize(call, parent) {
            format!("{method}({class}.new({argument}))")
        } else {
            format!("{method} {class}.new({argument})")
        };
        let (b, e) = super::util::send_range(call);
        Some(Correction::Replace(b, e, text))
    }

    fn correct_to_exploded(
        &self,
        call: &CallNode<'_>,
        new_call: &CallNode<'_>,
        new_args: &[Node<'_>],
        method: &str,
        parent: Option<usize>,
    ) -> Option<Correction> {
        let recv = new_call.receiver().unwrap();
        // `heredoc_new_argument?`
        if new_args.len() == 1
            && heredoc(&new_args[0])
            && (parenthesized(call) || !self.parenthesize(call, parent))
        {
            let mut c = Corrector::new(self.src.raw.len());
            c.replace(range(&recv).1, range(&new_args[0]).0, ", ")
                .ok()?;
            if let Some(close) = new_call.closing_loc() {
                c.remove(close.start() as usize, close.end() as usize)
                    .ok()?;
            }
            return Some(Correction::Tree(c));
        }
        let mut parts = vec![self.text(&recv)];
        if let Some(m) = new_args.first() {
            parts.push(self.text(m));
        }
        let arguments = parts.join(", ");
        let text = if self.parenthesize(call, parent) {
            format!("{method}({arguments})")
        } else {
            format!("{method} {arguments}")
        };
        let (b, e) = super::util::send_range(call);
        Some(Correction::Replace(b, e, text))
    }
}

/// `parenthesized?`: `loc.end` is `)`.
fn parenthesized(call: &CallNode<'_>) -> bool {
    call.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(frame_of(&node));
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_arguments_node(&mut self, node: &ArgumentsNode<'pr>) {
        self.framed(node.as_node(), |w| {
            ruby_prism::visit_arguments_node(w, node)
        });
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        self.framed(node.as_node(), |w| {
            ruby_prism::visit_statements_node(w, node)
        });
    }

    fn visit_else_node(&mut self, node: &ElseNode<'pr>) {
        self.framed(node.as_node(), |w| ruby_prism::visit_else_node(w, node));
    }

    fn visit_rescue_node(&mut self, node: &RescueNode<'pr>) {
        self.framed(node.as_node(), |w| ruby_prism::visit_rescue_node(w, node));
    }

    fn visit_ensure_node(&mut self, node: &EnsureNode<'pr>) {
        self.framed(node.as_node(), |w| ruby_prism::visit_ensure_node(w, node));
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // Reached through `visit`, the call's own frame is on top; through a
        // typed field (`MatchWriteNode#call`, Parser's `match_with_lvasgn`)
        // it is not, and it is no Parser `send`.
        let own = frame_of(&node.as_node());
        let via_visit = self.stack.last() == Some(&own);
        if !via_visit {
            self.stack.push(Frame {
                kind: Kind::Other,
                ..own
            });
        }
        let parent = self.stack.len().checked_sub(2);
        let name = node.name().as_slice();
        let ignored = node.receiver().is_none()
            && (name == b"raise" || name == b"fail")
            && self.check(node, parent);
        if ignored {
            // Arguments (and a `&blk`) are below the ignored send; a literal
            // block is not.
            self.ignored += 1;
            if let Some(a) = node.arguments() {
                self.visit_arguments_node(&a);
            }
            let block = node.block();
            if let Some(b) = block
                .as_ref()
                .filter(|b| b.as_block_argument_node().is_some())
            {
                self.visit(b);
            }
            self.ignored -= 1;
            if let Some(b) = block.filter(|b| b.as_block_node().is_some()) {
                self.visit(&b);
            }
        } else {
            ruby_prism::visit_call_node(self, node);
        }
        if !via_visit {
            self.stack.pop();
        }
    }
}
