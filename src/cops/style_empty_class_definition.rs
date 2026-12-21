//! `Style/EmptyClassDefinition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks, each gated on
//! `EnforcedStyle` (`ConfigurableEnforcedStyle#style`), and one `replace`
//! correction each:
//!
//! - `on_casgn` (styles `class_keyword` and the deprecated
//!   `class_definition`): `(casgn _ _ $(send (const _ :Class) :new _))`,
//!   skipped unless the single argument is a `const` or its source is in
//!   `AllowedParentClasses`. Reported at the whole `casgn`; the correction
//!   replaces it with `class <name> < <arg>\n<indent>end`, where `<name>`
//!   runs from the node's start to the end of `loc.name` and `<indent>` is
//!   `node.loc.column` spaces.
//! - `on_class` (style `class_new`): a `class` with a `parent_class` whose
//!   `body` is absent or has no children, unless the parent's source is in
//!   `AllowedParentClasses`. Reported at the whole `class`; the correction
//!   replaces it with `<identifier> = Class.new(<parent>)` (comments inside
//!   are dropped, as upstream drops them).
//!
//! Parser-vs-Prism mapping:
//!
//! * A three-child Parser `casgn` is Prism's `ConstantWriteNode` (`Foo = v`;
//!   `loc.name` is `name_loc`) or `ConstantPathWriteNode` (`A::Foo = v`,
//!   `::Foo = v`, `self::Foo = v`; `loc.name` ends where the target
//!   `ConstantPathNode` ends). The value-less `casgn` inside `||=`, `&&=`,
//!   `+=` and multiple assignment is a different Prism node, never matched.
//! * The `send`: a `CallNode` named `new`, not `&.`, whose receiver is a
//!   `ConstantReadNode` or `ConstantPathNode` named `Class`, with exactly
//!   one Parser argument. A Prism `block` makes it either a Parser `block`
//!   around the `send` (no match) or a `block_pass` argument, which is
//!   never a `const`; so any block means no offense.
//! * A Parser `const` argument is a `ConstantReadNode`, `ConstantPathNode`
//!   or `SourceEncodingNode` (`__ENCODING__` is
//!   `(const (const nil :Encoding) :UTF_8)` in rubocop-ast).
//! * Parser's `class` is Prism's `ClassNode`; `parent_class` is
//!   `superclass`, `identifier` is `constant_path`.
//! * `body.children.empty?`: Prism's body is a `BeginNode` when the class
//!   has `rescue`/`ensure` (Parser's `rescue`/`ensure`, with children), a
//!   `StatementsNode` of several statements (`begin`, with children), or
//!   one statement, whose Parser node has no children for `nil`, `true`,
//!   `false`, `self`, `()`, `begin; end`, `[]`/`%w[]`, `{}`, an empty
//!   xstring, `:""`/`%s()` (`dsym`), an empty `%q()`/`%Q()`/`%()`/heredoc
//!   (`dstr`; `""` and `''` are `(str "")`), `super()`, `super`, `yield`,
//!   `redo`, `retry`, and argument-less `break`/`next`/`return`.

use super::nodes::Kind;
use super::util::{column, offense};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ClassNode, Node};

pub const COP_NAME: &str = "Style/EmptyClassDefinition";

pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyClassDefinition),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (16), 5 repos own+default (163), default repos with class_new \
            (1041; also TargetRubyVersion 3.4), class_definition (82), AllowedParentClasses array \
            (30) and with class_new (568), string AllowedParentClasses with class_new (602); \
            difftest -a/-A (rails, mastodon, discourse), -A also under class_new and class_new + string \
            AllowedParentClasses, specs -A; ~85 hand-written edge cases \
            incl. -A under every style",
};

pub struct EmptyClassDefinition;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    /// `class_keyword` or the deprecated `class_definition`.
    ClassKeyword,
    ClassNew,
    /// A style listed in `SupportedStyles` the cop does not know: neither
    /// callback reports.
    Other,
}

/// `AllowedParentClasses` as `include?` sees it.
enum Allowed {
    /// An array: element equality with the source string.
    List(Vec<Vec<u8>>),
    /// A string: `String#include?`, a substring test.
    Substring(Vec<u8>),
}

impl Allowed {
    fn includes(&self, source: &[u8]) -> bool {
        match self {
            Allowed::List(l) => l.iter().any(|s| s == source),
            Allowed::Substring(s) => {
                source.len() <= s.len() && s.windows(source.len()).any(|w| w == source)
            }
        }
    }
}

struct Cfg {
    style: Style,
    allowed: Allowed,
}

impl super::NativeCop for EmptyClassDefinition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a
                .iter()
                .map(sym)
                .collect::<Option<Vec<String>>>()
                .ok_or("SupportedStyles holds a non-string")?,
            _ => return Err("SupportedStyles is not an array".into()),
        };
        if !supported.contains(&style) {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style.as_str() {
            "class_keyword" | "class_definition" => Style::ClassKeyword,
            "class_new" => Style::ClassNew,
            _ => Style::Other,
        };
        // `cop_config.fetch('AllowedParentClasses', [])`.
        let allowed = match cop_config.get("AllowedParentClasses") {
            None => Allowed::List(vec![]),
            Some(Value::Array(a)) => Allowed::List(
                a.iter()
                    .filter_map(|v| match v {
                        // A symbol or number never equals a String.
                        Value::Str(s) => Some(s.as_bytes().to_vec()),
                        _ => None,
                    })
                    .collect(),
            ),
            Some(Value::Str(s)) => Allowed::Substring(s.as_bytes().to_vec()),
            Some(v) => return Err(format!("unsupported AllowedParentClasses {v:?}")),
        };
        Ok(Box::new(Cfg { style, allowed }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.style == Style::Other {
            return vec![];
        }
        let mut v = Visitor {
            cfg: self,
            file,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::ConstantWriteNode,
            Kind::ConstantPathWriteNode,
            Kind::ClassNode,
        ]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_constant_write_node() {
                let start = node.location().start() as usize;
                v.check_casgn(start, node.name_loc().end() as usize, &node.value());
            } else if let Some(node) = n.as_constant_path_write_node() {
                let start = node.location().start() as usize;
                v.check_casgn(
                    start,
                    node.target().location().end() as usize,
                    &node.value(),
                );
            } else if let Some(node) = n.as_class_node() {
                v.check_class(&node);
            }
        }
        v.offenses
    }
}

struct Visitor<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// `(send (const _ :Class) :new _)` with a `const` argument: the argument.
fn class_new_const_arg<'pr>(value: &Node<'pr>) -> Option<Node<'pr>> {
    let call = value.as_call_node()?;
    if call.name().as_slice() != b"new" || call.is_safe_navigation() || call.block().is_some() {
        return None;
    }
    let recv = call.receiver()?;
    let is_class = match &recv {
        Node::ConstantReadNode { .. } => {
            recv.as_constant_read_node().unwrap().name().as_slice() == b"Class"
        }
        Node::ConstantPathNode { .. } => recv
            .as_constant_path_node()
            .unwrap()
            .name()
            .is_some_and(|n| n.as_slice() == b"Class"),
        _ => false,
    };
    if !is_class {
        return None;
    }
    let mut args = call.arguments()?.arguments().iter();
    let arg = args.next()?;
    if args.next().is_some() {
        return None;
    }
    matches!(
        arg,
        Node::ConstantReadNode { .. }
            | Node::ConstantPathNode { .. }
            | Node::SourceEncodingNode { .. }
    )
    .then_some(arg)
}

/// Whether the Parser node of a single statement has no children.
fn childless(node: &Node<'_>) -> bool {
    match node {
        Node::NilNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::SelfNode { .. }
        | Node::RedoNode { .. }
        | Node::RetryNode { .. } => true,
        Node::ParenthesesNode { .. } => node.as_parentheses_node().unwrap().body().is_none(),
        Node::BeginNode { .. } => {
            let b = node.as_begin_node().unwrap();
            b.statements().is_none()
                && b.rescue_clause().is_none()
                && b.else_clause().is_none()
                && b.ensure_clause().is_none()
        }
        Node::ArrayNode { .. } => node
            .as_array_node()
            .unwrap()
            .elements()
            .iter()
            .next()
            .is_none(),
        Node::HashNode { .. } => node
            .as_hash_node()
            .unwrap()
            .elements()
            .iter()
            .next()
            .is_none(),
        Node::XStringNode { .. } => node
            .as_x_string_node()
            .unwrap()
            .content_loc()
            .as_slice()
            .is_empty(),
        Node::SymbolNode { .. } => {
            let s = node.as_symbol_node().unwrap();
            s.content_loc().as_slice().is_empty()
                && s.opening_loc().is_some_and(|o| {
                    let o = o.as_slice();
                    o.starts_with(b":\"") || o.starts_with(b":'") || o.starts_with(b"%s")
                })
        }
        Node::StringNode { .. } => {
            let s = node.as_string_node().unwrap();
            s.content_loc().as_slice().is_empty()
                && s.opening_loc()
                    .is_some_and(|o| !matches!(o.as_slice(), b"\"" | b"'" | b"?"))
        }
        Node::SuperNode { .. } => {
            let s = node.as_super_node().unwrap();
            s.arguments().is_none() && s.block().is_none()
        }
        Node::ForwardingSuperNode { .. } => {
            node.as_forwarding_super_node().unwrap().block().is_none()
        }
        Node::YieldNode { .. } => node.as_yield_node().unwrap().arguments().is_none(),
        Node::BreakNode { .. } => node.as_break_node().unwrap().arguments().is_none(),
        Node::NextNode { .. } => node.as_next_node().unwrap().arguments().is_none(),
        Node::ReturnNode { .. } => node.as_return_node().unwrap().arguments().is_none(),
        _ => false,
    }
}

impl Visitor<'_, '_> {
    /// `on_casgn`: `start..value_end` is the `casgn`, `name_end` the end of
    /// its `loc.name`.
    /// Upstream compares the parent's source in the decoded (UTF-8) buffer
    /// against the configured names, so decode before comparing.
    fn allowed_parent(&self, loc: &ruby_prism::Location<'_>) -> bool {
        let text = self
            .file
            .source
            .text(loc.start() as usize, loc.end() as usize);
        self.cfg.allowed.includes(text.as_bytes())
    }

    fn check_casgn(&mut self, start: usize, name_end: usize, value: &Node<'_>) {
        if self.cfg.style != Style::ClassKeyword {
            return;
        }
        let Some(arg) = class_new_const_arg(value) else {
            return;
        };
        let parent_loc = arg.location();
        if self.allowed_parent(&parent_loc) {
            return;
        }
        let end = value.location().end() as usize;
        let indent = " ".repeat(column(self.file.source, start));
        let mut replacement = b"class ".to_vec();
        // Copied source goes through `buffer_bytes` so a non-UTF-8 file's
        // replacement is in the same (UTF-8, LF) form as the rewritten buffer.
        self.file
            .source
            .buffer_bytes(start, name_end, &mut replacement);
        replacement.extend_from_slice(b" < ");
        self.file.source.buffer_bytes(
            parent_loc.start() as usize,
            parent_loc.end() as usize,
            &mut replacement,
        );
        replacement.push(b'\n');
        replacement.extend_from_slice(indent.as_bytes());
        replacement.extend_from_slice(b"end");
        self.add(
            "Use the `class` keyword instead of `Class.new` to define an empty class.",
            start,
            end,
            replacement,
        );
    }

    fn check_class(&mut self, node: &ClassNode<'_>) {
        if self.cfg.style != Style::ClassNew {
            return;
        }
        let Some(parent) = node.superclass() else {
            return;
        };
        if let Some(body) = node.body() {
            let empty = match body.as_statements_node() {
                Some(st) => {
                    let mut it = st.body().iter();
                    match (it.next(), it.next()) {
                        (Some(only), None) => childless(&only),
                        (None, _) => true,
                        _ => false,
                    }
                }
                None => false,
            };
            if !empty {
                return;
            }
        }
        let parent_loc = parent.location();
        if self.allowed_parent(&parent_loc) {
            return;
        }
        let loc = node.location();
        let name = node.constant_path().location();
        let mut replacement = Vec::new();
        self.file
            .source
            .buffer_bytes(name.start() as usize, name.end() as usize, &mut replacement);
        replacement.extend_from_slice(b" = Class.new(");
        self.file.source.buffer_bytes(
            parent_loc.start() as usize,
            parent_loc.end() as usize,
            &mut replacement,
        );
        replacement.push(b')');
        self.add(
            "Use `Class.new` instead of the `class` keyword to define an empty class.",
            loc.start() as usize,
            loc.end() as usize,
            replacement,
        );
    }

    fn add(&mut self, message: &str, begin: usize, end: usize, replacement: Vec<u8>) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}
