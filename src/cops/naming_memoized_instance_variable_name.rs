//! `Naming/MemoizedInstanceVariableName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks:
//!
//! * `on_or_asgn` with an `ivasgn` lhs (Prism: `InstanceVariableOrWriteNode`)
//!   finds the definition, checks that the method body *is* the `or_asgn` or
//!   that the body's last Parser child equals it (`==`, structural), and
//!   flags the lhs name (`@foo` of `@foo ||= ...`), replacing it.
//! * `on_defined?` with an `ivar` first argument (Prism: `DefinedNode` whose
//!   value is an `InstanceVariableReadNode`; `defined? (@x)` is a `begin`,
//!   Prism's `ParenthesesNode`) finds the definition and matches its body
//!   against `(begin (if (defined? (ivar)) (return (ivar)) nil) ... (ivasgn
//!   ...))`, flagging the three ivars.
//!
//! Parser-vs-Prism mapping:
//!
//! * `find_definition` walks `each_ancestor(:any_def, :block)` and takes the
//!   first `def`/`defs` (Prism `DefNode`) or `block` whose send is
//!   `define_method`/`define_singleton_method` (any receiver, not `&.`) with
//!   one `sym`/`str` argument. A Parser `block` holds its send, so the
//!   receiver and arguments of such a call are inside the definition too;
//!   other blocks, `numblock`s (`_1`, Ruby >= 2.7) and `itblock`s (`it`,
//!   Ruby >= 3.4) are skipped. The walker keeps a stack of these
//!   definitions. A name from a `str` is a `String`, so it is never in
//!   `INITIALIZE_METHODS` (upstream quirk, reproduced).
//! * A method body: a `StatementsNode` of one statement is that statement,
//!   of several a `begin`; an implicit `BeginNode` (rescue/ensure in the
//!   body) is `rescue`/`ensure`. `children.last` is reconstructed for the
//!   Parser node kinds whose last child can be an expression (`begin`,
//!   `kwbegin`, `if`, `while`, `case`, `rescue`/`ensure`, `block`, sends,
//!   assignments, `and`/`or`, `return`, ...); only an `or_asgn` can equal
//!   the node, compared by name and `parser_sexp` of the value.
//! * A `nil` body (the node sits in a default argument of an empty method)
//!   makes upstream raise `NoMethodError` (`nil.children`), reproduced with
//!   `cop_error`; the `defined?` matcher just fails on `nil`.

use super::util::{offense, parser_sexp};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, DefNode, DefinedNode, InstanceVariableOrWriteNode, Node, StatementsNode,
    Visit,
};

pub const COP_NAME: &str = "Naming/MemoizedInstanceVariableName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MemoizedInstanceVariableName),
    notes: "0 diffs: specs, 5 repos (own/default), LeadingUnderscores required/optional, edge files (Ruby 2.6/2.7/3.4, all styles, invalid style); -a/-A on rails/mastodon/discourse and specs -A with native autocorrect",
};

const INITIALIZE_METHODS: &[&[u8]] = &[
    b"initialize",
    b"initialize_clone",
    b"initialize_copy",
    b"initialize_dup",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Disallowed,
    Required,
    Optional,
}

pub struct MemoizedInstanceVariableName;

pub struct Cfg {
    style: Style,
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for MemoizedInstanceVariableName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let raw = cop_config
            .str("EnforcedStyleForLeadingUnderscores")
            .ok_or("EnforcedStyleForLeadingUnderscores: not a string")?;
        let supported = cop_config.strings("SupportedStylesForLeadingUnderscores");
        if !supported.iter().any(|s| s == raw) {
            return Err(format!("Unknown style {raw} selected!"));
        }
        let style = match raw {
            "disallowed" => Style::Disallowed,
            "required" => Style::Required,
            "optional" => Style::Optional,
            other => return Err(format!("unsupported style {other}")),
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            style,
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            defs: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A Parser node reconstructed from Prism: one Prism node, or the `begin`
/// of a several-statement `StatementsNode`.
enum PNode<'pr> {
    Node(Node<'pr>),
    Begin(StatementsNode<'pr>),
}

/// The Parser node for a statement list (`None`: `nil`).
fn stmts_node<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<PNode<'pr>> {
    let stmts = stmts?;
    match stmts.body().len() {
        0 => None,
        1 => stmts.body().iter().next().map(PNode::Node),
        _ => Some(PNode::Begin(stmts)),
    }
}

/// The Parser node for a def/block/lambda body.
fn body_node<'pr>(body: Option<Node<'pr>>) -> Option<PNode<'pr>> {
    let body = body?;
    match body.as_statements_node() {
        Some(s) => stmts_node(Some(s)),
        None => Some(PNode::Node(body)),
    }
}

fn last_of<'pr>(list: Option<ruby_prism::NodeList<'pr>>) -> Option<PNode<'pr>> {
    list?.iter().last().map(PNode::Node)
}

fn call_last<'pr>(
    args: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Option<PNode<'pr>> {
    if let Some(b) = block {
        if let Some(bn) = b.as_block_node() {
            return body_node(bn.body());
        }
        // `(block_pass ...)`
        return None;
    }
    last_of(args.map(|a| a.arguments()))
}

/// Parser's `node.children.last`, when it is a node.
fn last_child<'pr>(p: &PNode<'pr>) -> Option<PNode<'pr>> {
    let n = match p {
        PNode::Begin(s) => return s.body().iter().last().map(PNode::Node),
        PNode::Node(n) => n,
    };
    if let Some(x) = n.as_parentheses_node() {
        let body = x.body()?;
        return match body.as_statements_node() {
            Some(s) => s.body().iter().last().map(PNode::Node),
            None => Some(PNode::Node(body)),
        };
    }
    if let Some(x) = n.as_begin_node() {
        if x.begin_keyword_loc().is_some() {
            if x.rescue_clause().is_some() || x.ensure_clause().is_some() {
                return None;
            }
            return x
                .statements()
                .and_then(|s| s.body().iter().last())
                .map(PNode::Node);
        }
        if let Some(e) = x.ensure_clause() {
            return stmts_node(e.statements());
        }
        return x.else_clause().and_then(|e| stmts_node(e.statements()));
    }
    if let Some(x) = n.as_if_node() {
        let sub = x.subsequent()?;
        return match sub.as_else_node() {
            Some(e) => stmts_node(e.statements()),
            None => Some(PNode::Node(sub)),
        };
    }
    if let Some(x) = n.as_unless_node() {
        return stmts_node(x.statements());
    }
    if let Some(x) = n.as_while_node() {
        return stmts_node(x.statements());
    }
    if let Some(x) = n.as_until_node() {
        return stmts_node(x.statements());
    }
    if let Some(x) = n.as_for_node() {
        return stmts_node(x.statements());
    }
    if let Some(x) = n.as_case_node() {
        return x.else_clause().and_then(|e| stmts_node(e.statements()));
    }
    if let Some(x) = n.as_case_match_node() {
        return x.else_clause().and_then(|e| stmts_node(e.statements()));
    }
    if let Some(x) = n.as_call_node() {
        return call_last(x.arguments(), x.block());
    }
    if let Some(x) = n.as_super_node() {
        return call_last(x.arguments(), x.block());
    }
    if let Some(x) = n.as_forwarding_super_node() {
        return x.block().and_then(|b| body_node(b.body()));
    }
    if let Some(x) = n.as_yield_node() {
        return last_of(x.arguments().map(|a| a.arguments()));
    }
    if let Some(x) = n.as_return_node() {
        return last_of(x.arguments().map(|a| a.arguments()));
    }
    if let Some(x) = n.as_next_node() {
        return last_of(x.arguments().map(|a| a.arguments()));
    }
    if let Some(x) = n.as_break_node() {
        return last_of(x.arguments().map(|a| a.arguments()));
    }
    if let Some(x) = n.as_lambda_node() {
        return body_node(x.body());
    }
    if let Some(x) = n.as_singleton_class_node() {
        return body_node(x.body());
    }
    if let Some(x) = n.as_and_node() {
        return Some(PNode::Node(x.right()));
    }
    if let Some(x) = n.as_or_node() {
        return Some(PNode::Node(x.right()));
    }
    if let Some(x) = n.as_range_node() {
        return x.right().map(PNode::Node);
    }
    if let Some(x) = n.as_defined_node() {
        return Some(PNode::Node(x.value()));
    }
    if let Some(x) = n.as_array_node() {
        return last_of(Some(x.elements()));
    }
    if let Some(x) = n.as_match_write_node() {
        return last_of(x.call().arguments().map(|a| a.arguments()));
    }
    if let Some(x) = n.as_post_execution_node() {
        return stmts_node(x.statements());
    }
    if let Some(x) = n.as_pre_execution_node() {
        return stmts_node(x.statements());
    }
    assignment_value(n).map(PNode::Node)
}

/// The value (last Parser child) of an assignment node.
fn assignment_value<'pr>(n: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value_of {
        ($($m:ident),* $(,)?) => {
            $(if let Some(x) = n.$m() { return Some(x.value()); })*
        };
    }
    value_of!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_constant_path_write_node,
        as_local_variable_or_write_node,
        as_instance_variable_or_write_node,
        as_class_variable_or_write_node,
        as_global_variable_or_write_node,
        as_constant_or_write_node,
        as_constant_path_or_write_node,
        as_call_or_write_node,
        as_index_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_and_write_node,
        as_global_variable_and_write_node,
        as_constant_and_write_node,
        as_constant_path_and_write_node,
        as_call_and_write_node,
        as_index_and_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_operator_write_node,
        as_constant_operator_write_node,
        as_constant_path_operator_write_node,
        as_call_operator_write_node,
        as_index_operator_write_node,
        as_multi_write_node,
    );
    None
}

/// A method definition `find_definition` returns.
struct Def<'pr> {
    name: Vec<u8>,
    /// The name is a `String` (from a `str` argument).
    from_str: bool,
    body: Option<PNode<'pr>>,
}

struct Walker<'a, 'f, 'pr> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    defs: Vec<Def<'pr>>,
    offenses: Vec<Offense>,
}

/// `nameable_method?`: `/\A[a-zA-Z_]\w*\z/` on the name without `!?=`.
fn strip(name: &[u8]) -> Vec<u8> {
    name.iter()
        .copied()
        .filter(|b| !matches!(b, b'!' | b'?' | b'='))
        .collect()
}

fn nameable(name: &[u8]) -> bool {
    let s = strip(name);
    match s.split_first() {
        Some((first, rest)) => {
            (first.is_ascii_alphabetic() || *first == b'_')
                && rest.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        }
        None => false,
    }
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

impl<'pr> Walker<'_, '_, 'pr> {
    /// The `block (send _ {define_method define_singleton_method} ({sym
    /// str} $_))` shape: the name and whether it is a `String`.
    fn dynamic_definition(&self, call: &CallNode<'pr>) -> Option<(Vec<u8>, bool, BlockNode<'pr>)> {
        let block = call.block()?.as_block_node()?;
        match super::util::block_kind(&block) {
            super::util::BlockKind::Numblock if self.cfg.numblock => return None,
            super::util::BlockKind::Itblock if self.cfg.itblock => return None,
            _ => {}
        }
        if call.is_safe_navigation() {
            return None;
        }
        let name = call.name();
        if !matches!(
            name.as_slice(),
            b"define_method" | b"define_singleton_method"
        ) {
            return None;
        }
        let args: Vec<Node<'pr>> = call.arguments()?.arguments().iter().collect();
        if args.len() != 1 {
            return None;
        }
        let arg = &args[0];
        let sexp = parser_sexp(&self.file.source.raw, arg);
        if let Some(s) = arg.as_symbol_node() {
            return sexp
                .starts_with(b"(sym")
                .then(|| (s.unescaped().to_vec(), false, block));
        }
        let s = arg.as_string_node()?;
        sexp.starts_with(b"(str")
            .then(|| (s.unescaped().to_vec(), true, block))
    }

    fn matches(&self, def: &Def<'_>, ivar_name: &[u8]) -> bool {
        if !def.from_str && INITIALIZE_METHODS.contains(&def.name.as_slice()) {
            return true;
        }
        let m = strip(&def.name);
        let var = ivar_name.strip_prefix(b"@").unwrap_or(ivar_name);
        let no_underscore = m.strip_prefix(b"_").unwrap_or(&m).to_vec();
        let mut with_underscore = b"_".to_vec();
        with_underscore.extend_from_slice(&m);
        let candidates: Vec<Vec<u8>> = match self.cfg.style {
            Style::Required => {
                let mut v = vec![with_underscore];
                if m.starts_with(b"_") {
                    v.push(m.clone());
                }
                v
            }
            Style::Disallowed => vec![m.clone(), no_underscore],
            Style::Optional => vec![m.clone(), with_underscore, no_underscore],
        };
        candidates.iter().any(|c| c.as_slice() == var)
    }

    fn suggested_var(&self, def: &Def<'_>) -> String {
        let s = text(&strip(&def.name));
        if self.cfg.style == Style::Required {
            format!("_{s}")
        } else {
            s
        }
    }

    fn message(&self, def: &Def<'_>, var: &[u8], suggested: &str) -> String {
        let var_name = var.strip_prefix(b"@").unwrap_or(var);
        if self.cfg.style == Style::Required && !var_name.starts_with(b"_") {
            format!(
                "Memoized variable `{}` does not start with `_`. Use `@{suggested}` instead.",
                text(var)
            )
        } else {
            format!(
                "Memoized variable `{}` does not match method name `{}`. Use `@{suggested}` instead.",
                text(var),
                text(&def.name)
            )
        }
    }

    fn add(&mut self, message: &str, begin: usize, end: usize, replacement: &str) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edits = vec![Edit {
            begin,
            end,
            replacement: replacement.as_bytes().to_vec(),
            replacement_json: None,
        }];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }

    /// `node == other` for an `or_asgn` (Parser structural equality).
    fn equals_or_asgn(
        &self,
        p: Option<&PNode<'_>>,
        node: &InstanceVariableOrWriteNode<'_>,
    ) -> bool {
        let Some(PNode::Node(n)) = p else {
            return false;
        };
        let Some(other) = n.as_instance_variable_or_write_node() else {
            return false;
        };
        if other.location().start() == node.location().start()
            && other.location().end() == node.location().end()
        {
            return true;
        }
        let src = &self.file.source.raw;
        other.name().as_slice() == node.name().as_slice()
            && parser_sexp(src, &other.value()) == parser_sexp(src, &node.value())
    }

    fn on_or_asgn(&mut self, node: &InstanceVariableOrWriteNode<'pr>) {
        let Some(def) = self.defs.last() else {
            return;
        };
        if !nameable(&def.name) {
            return;
        }
        let Some(body) = &def.body else {
            let (line, column) = self
                .file
                .source
                .line_index()
                .line_col(node.location().start() as usize);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `children' for nil".into(),
            });
            return;
        };
        if !self.equals_or_asgn(Some(body), node)
            && !self.equals_or_asgn(last_child(body).as_ref(), node)
        {
            return;
        }
        let name = node.name();
        let name = name.as_slice();
        let def = self.defs.last().expect("definition");
        if self.matches(def, name) {
            return;
        }
        let suggested = self.suggested_var(def);
        let msg = self.message(def, name, &suggested);
        let loc = node.name_loc();
        self.add(
            &msg,
            loc.start() as usize,
            loc.end() as usize,
            &format!("@{suggested}"),
        );
    }

    fn on_defined(&mut self, node: &DefinedNode<'pr>) {
        let value = node.value();
        let Some(arg) = value.as_instance_variable_read_node() else {
            return;
        };
        let Some(def) = self.defs.last() else {
            return;
        };
        if !nameable(&def.name) {
            return;
        }
        let name = arg.name();
        let name = name.as_slice();
        let Some((defined_ivar, return_ivar, assign)) = defined_memoized(def.body.as_ref(), name)
        else {
            return;
        };
        if self.matches(def, name) {
            return;
        }
        let suggested = self.suggested_var(def);
        let msg = self.message(def, name, &suggested);
        let replacement = format!("@{suggested}");
        for (b, e) in [defined_ivar, return_ivar, assign] {
            self.add(&msg, b, e, &replacement);
        }
    }
}

type Range = (usize, usize);

/// `(begin (if (defined? $(ivar %1)) (return $(ivar %1)) nil?) ... $(ivasgn
/// %1 _))`: the ranges of the two ivars and of the assignment's name.
fn defined_memoized(body: Option<&PNode<'_>>, name: &[u8]) -> Option<(Range, Range, Range)> {
    let children: Vec<Node<'_>> = match body? {
        PNode::Begin(s) => s.body().iter().collect(),
        PNode::Node(n) => {
            let paren = n.as_parentheses_node()?;
            match paren.body() {
                Some(b) => match b.as_statements_node() {
                    Some(s) => s.body().iter().collect(),
                    None => vec![b],
                },
                None => vec![],
            }
        }
    };
    if children.len() < 2 {
        return None;
    }
    let if_node = children[0].as_if_node()?;
    if_node.if_keyword_loc()?;
    if let Some(sub) = if_node.subsequent() {
        let e = sub.as_else_node()?;
        if e.statements().is_some() {
            return None;
        }
    }
    let defined = if_node.predicate();
    let defined = defined.as_defined_node()?;
    let dv = defined.value();
    let div = dv.as_instance_variable_read_node()?;
    if div.name().as_slice() != name {
        return None;
    }
    let then: Vec<Node<'_>> = if_node.statements()?.body().iter().collect();
    if then.len() != 1 {
        return None;
    }
    let ret = then[0].as_return_node()?;
    let rargs: Vec<Node<'_>> = ret.arguments()?.arguments().iter().collect();
    if rargs.len() != 1 {
        return None;
    }
    let riv = rargs[0].as_instance_variable_read_node()?;
    if riv.name().as_slice() != name {
        return None;
    }
    let assign = children.last()?.as_instance_variable_write_node()?;
    if assign.name().as_slice() != name {
        return None;
    }
    let r = |l: ruby_prism::Location<'_>| (l.start() as usize, l.end() as usize);
    Some((r(div.location()), r(riv.location()), r(assign.name_loc())))
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.defs.push(Def {
            name: node.name().as_slice().to_vec(),
            from_str: false,
            body: body_node(node.body()),
        });
        ruby_prism::visit_def_node(self, node);
        self.defs.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        match self.dynamic_definition(node) {
            Some((name, from_str, block)) => {
                self.defs.push(Def {
                    name,
                    from_str,
                    body: body_node(block.body()),
                });
                ruby_prism::visit_call_node(self, node);
                self.defs.pop();
            }
            None => ruby_prism::visit_call_node(self, node),
        }
    }

    fn visit_instance_variable_or_write_node(&mut self, node: &InstanceVariableOrWriteNode<'pr>) {
        self.on_or_asgn(node);
        ruby_prism::visit_instance_variable_or_write_node(self, node);
    }

    fn visit_defined_node(&mut self, node: &DefinedNode<'pr>) {
        self.on_defined(node);
        ruby_prism::visit_defined_node(self, node);
    }
}
