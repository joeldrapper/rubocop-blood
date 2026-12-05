//! `Naming/RescuedExceptionsVariableName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `resbody` whose exception
//! variable responds to `name` (`lvasgn`/`ivasgn`/`cvasgn`/`gvasgn`/`casgn`;
//! not the `send` of `rescue => a.b` or `rescue => a[0]`), skips one nested
//! in another `resbody`, and flags the variable when its name differs from
//! `PreferredName` (`_` prefixed when the name starts with `_`) unless some
//! `lvar` in the `resbody` is named exactly `PreferredName` (upstream calls
//! `preferred_name(lvar_node)`, whose `to_s` never starts with `_`, so the
//! shadowing check never uses the prefixed form; reproduced). The
//! correction, skipped (offense not correctable) when the nearest `kwbegin`
//! ancestor of the `rescue` node has a `send`/`csend` parent, replaces the
//! variable, then renames the `lvar`s of the `resbody` body and of the
//! `kwbegin`'s right siblings in pre-order, stopping at the first
//! `lvasgn`/`masgn` that reassigns it (whose right-hand side is corrected
//! first). Parser-vs-Prism mapping:
//!
//! * `resbody` = a RescueNode without its `subsequent` chain (Parser's
//!   resbodies are siblings); its variable is `reference`. A modifier
//!   `rescue` (RescueModifierNode) has no variable, but its rescue
//!   expression is inside a `resbody`, which matters for nesting.
//! * `kwbegin` = a BeginNode with `begin_keyword_loc`; the BeginNode Prism
//!   adds around a `def`/block body with `rescue` has no Parser node.
//! * `lvar` = LocalVariableReadNode (also inside the ImplicitNode of a
//!   `key:` shorthand, whose Parser `pair#value_omission?` correction
//!   replaces the colon, the key's `closing_loc`, with `: name`), and an
//!   ItLocalVariableReadNode when upstream parses with
//!   `Prism::Translation::Parser` for Ruby 3.4 or later (`(lvar :it)`;
//!   the Parser gem and older targets give `(send nil :it)`).
//! * `lvasgn` = LocalVariableWriteNode (rhs: its value), the target of
//!   LocalVariable{Operator,Or,And}WriteNode (Parser's `op_asgn` holds an
//!   `lvasgn` without rhs before the value), and a LocalVariableTargetNode
//!   in a multiple assignment, `rescue =>` or `for` index. The
//!   LocalVariableTargetNodes of patterns (`match_var`) and of named
//!   captures (`match_with_lvasgn`) are not `lvasgn`s.
//! * `masgn` = MultiWriteNode; MultiTargetNode is `mlhs`.
//! * Pre-order follows Parser's child order, which is Prism's except for
//!   `unless` (Parser's `if` holds the `else` body before the `unless`
//!   body).
//! * `kwbegin.right_siblings` are rebuilt from Prism's ancestors (see
//!   `parser_context`): a StatementsNode of two or more statements is a
//!   Parser body sequence, one with a single statement is transparent, and
//!   each other parent lists the Parser children after the `kwbegin`.
//!
//! Names: Prism's are bytes in the source encoding, while Parser's buffer
//! transcodes a non-UTF-8 source to UTF-8 first, so the message shows the
//! name transcoded (`decode_bytes`) and the comparisons with
//! `PreferredName` (UTF-8 from the config) transcode it too. In a binary
//! (`# encoding: binary`) source Parser's names are binary, so a non-ASCII
//! one never equals `PreferredName`, and the message keeps its bytes;
//! with a non-ASCII `PreferredName` too, upstream's `format` raises
//! `Encoding::CompatibilityError` (reproduced as a cop error).

use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Naming/RescuedExceptionsVariableName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RescuedExceptionsVariableName),
    notes: "0 diffs: spec corpus, real repos (own and default config), PreferredName \
            err/error/ex/exception/_err/\u{e9} on default repos, Ruby 3.4 implicit `it` edge cases, \
            non-UTF-8 sources (ISO-8859-1, Windows-1252, Shift_JIS, binary, CRLF, BOM) at no \
            target, 2.7, 3.4, 3.4 parser_prism and 3.4 parser_whitequark incl. -a/-A (with a \
            non-ASCII PreferredName: offenses, and -a/-A on UTF-8 sources only), difftest \
            -a/-A on rails/mastodon/discourse and -A on the rubocop spec corpus",
};

pub struct RescuedExceptionsVariableName;

pub struct Cfg {
    preferred: String,
    /// Whether upstream's AST reads an implicit `it` as `(lvar :it)`.
    it_lvar: bool,
}

impl super::NativeCop for RescuedExceptionsVariableName {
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
        let preferred = match cop_config.get("PreferredName") {
            None => "e".to_string(),
            Some(v) => v
                .as_str()
                .ok_or("PreferredName is not a string")?
                .to_string(),
        };
        let it_lvar =
            config.parser_engine() != "parser_whitequark" && config.target_ruby_version() >= 3.4;
        Ok(Box::new(Cfg { preferred, it_lvar }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: file.source,
            stack: vec![],
            depth: 0,
            offenses: vec![],
            errors: vec![],
        };
        w.visit(&file.parse.node());
        if !w.errors.is_empty() {
            let idx = file.source.line_index();
            for begin in w.errors {
                let (line, column) = idx.line_col(begin);
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "Encoding::CompatibilityError".into(),
                    message: "incompatible character encodings: UTF-8 and ASCII-8BIT".into(),
                });
            }
        }
        w.offenses
    }
}

/// One Parser node of interest, in pre-order.
enum Ev<'pr> {
    Lvar {
        name: &'pr [u8],
        begin: usize,
        end: usize,
        /// The pair's colon when the value is omitted (`key:`).
        colon: Option<(usize, usize)>,
    },
    /// `end`: the index after the node's subtree (its rhs).
    Lvasgn { name: &'pr [u8], end: usize },
    /// `rhs`: the index where the rhs's events start.
    Masgn { rhs: usize, end: usize },
}

/// Flattens Prism subtrees into the Parser pre-order events.
struct Flat<'pr> {
    ev: Vec<Ev<'pr>>,
    it_lvar: bool,
}

impl<'pr> Flat<'pr> {
    fn new(it_lvar: bool) -> Self {
        Flat {
            ev: vec![],
            it_lvar,
        }
    }

    fn lvasgn(&mut self, name: &'pr [u8]) {
        let end = self.ev.len() + 1;
        self.ev.push(Ev::Lvasgn { name, end });
    }

    /// A target of a multiple assignment, `rescue =>` or `for`.
    fn target(&mut self, node: &Node<'pr>) {
        if let Some(t) = node.as_local_variable_target_node() {
            self.lvasgn(t.name().as_slice());
        } else if let Some(s) = node.as_splat_node() {
            if let Some(e) = s.expression() {
                self.target(&e);
            }
        } else if let Some(m) = node.as_multi_target_node() {
            self.visit_multi_target_node(&m);
        } else {
            self.visit(node);
        }
    }

    fn targets(
        &mut self,
        lefts: ruby_prism::NodeList<'pr>,
        rest: Option<Node<'pr>>,
        rights: ruby_prism::NodeList<'pr>,
    ) {
        for n in lefts.iter() {
            self.target(&n);
        }
        if let Some(r) = rest {
            self.target(&r);
        }
        for n in rights.iter() {
            self.target(&n);
        }
    }
}

impl<'pr> Visit<'pr> for Flat<'pr> {
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let loc = node.location();
        self.ev.push(Ev::Lvar {
            name: node.name().as_slice(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            colon: None,
        });
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        if self.it_lvar {
            let loc = node.location();
            self.ev.push(Ev::Lvar {
                name: b"it",
                begin: loc.start() as usize,
                end: loc.end() as usize,
                colon: None,
            });
        }
    }

    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        let value = node.value();
        let omitted = value
            .as_implicit_node()
            .and_then(|i| i.value().as_local_variable_read_node());
        let colon = node
            .key()
            .as_symbol_node()
            .and_then(|s| s.closing_loc())
            .map(|c| (c.start() as usize, c.end() as usize));
        match (omitted, colon) {
            (Some(lvar), Some(colon)) => {
                self.visit(&node.key());
                let loc = lvar.location();
                self.ev.push(Ev::Lvar {
                    name: lvar.name().as_slice(),
                    begin: loc.start() as usize,
                    end: loc.end() as usize,
                    colon: Some(colon),
                });
            }
            _ => ruby_prism::visit_assoc_node(self, node),
        }
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        let i = self.ev.len();
        self.lvasgn(node.name().as_slice());
        self.visit(&node.value());
        let end = self.ev.len();
        if let Ev::Lvasgn { end: e, .. } = &mut self.ev[i] {
            *e = end;
        }
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice());
        self.visit(&node.value());
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice());
        self.visit(&node.value());
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.lvasgn(node.name().as_slice());
        self.visit(&node.value());
    }

    fn visit_multi_write_node(&mut self, node: &ruby_prism::MultiWriteNode<'pr>) {
        let i = self.ev.len();
        self.ev.push(Ev::Masgn { rhs: 0, end: 0 });
        self.targets(node.lefts(), node.rest(), node.rights());
        let rhs = self.ev.len();
        self.visit(&node.value());
        let end = self.ev.len();
        self.ev[i] = Ev::Masgn { rhs, end };
    }

    fn visit_multi_target_node(&mut self, node: &ruby_prism::MultiTargetNode<'pr>) {
        self.targets(node.lefts(), node.rest(), node.rights());
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        for e in node.exceptions().iter() {
            self.visit(&e);
        }
        if let Some(r) = node.reference() {
            self.target(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        if let Some(s) = node.subsequent() {
            self.visit_rescue_node(&s);
        }
    }

    fn visit_for_node(&mut self, node: &ruby_prism::ForNode<'pr>) {
        self.target(&node.index());
        self.visit(&node.collection());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// `correct_node` over the events `lo..hi`: renames the matching `lvar`s,
/// and returns true at the first reassignment (after correcting its rhs).
fn correct(
    ev: &[Ev<'_>],
    lo: usize,
    hi: usize,
    off: &[u8],
    pref: &str,
    edits: &mut Vec<Edit>,
) -> bool {
    for i in lo..hi {
        match &ev[i] {
            Ev::Lvar {
                name,
                begin,
                end,
                colon,
            } if *name == off => {
                let (b, e, text) = match colon {
                    Some((b, e)) => (*b, *e, format!(": {pref}")),
                    None => (*begin, *end, pref.to_string()),
                };
                edits.push(edit(b, e, text));
            }
            Ev::Lvasgn { name, end } if *name == off => {
                correct(ev, i + 1, *end, off, pref, edits);
                return true;
            }
            Ev::Masgn { rhs, end }
                if ev[i + 1..*end]
                    .iter()
                    .any(|e| matches!(e, Ev::Lvasgn { name, .. } if *name == off)) =>
            {
                correct(ev, *rhs, *end, off, pref, edits);
                return true;
            }
            _ => {}
        }
    }
    false
}

fn edit(begin: usize, end: usize, text: String) -> Edit {
    Edit {
        begin,
        end,
        replacement: text.into_bytes(),
        replacement_json: None,
    }
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b)
        && a.location().start() == b.location().start()
        && a.location().end() == b.location().end()
}

fn is_opt(a: Option<Node<'_>>, b: &Node<'_>) -> bool {
    a.is_some_and(|a| same(&a, b))
}

/// The nodes after `child` in `list`.
fn after<'pr>(list: ruby_prism::NodeList<'pr>, child: &Node<'_>) -> Vec<Node<'pr>> {
    let mut seen = false;
    let mut out = vec![];
    for n in list.iter() {
        if seen {
            out.push(n);
        } else if same(&n, child) {
            seen = true;
        }
    }
    out
}

fn push_opt<'pr>(out: &mut Vec<Node<'pr>>, n: Option<Node<'pr>>) {
    if let Some(n) = n {
        out.push(n);
    }
}

/// For the `kwbegin` at `stack[k]`: whether its Parser parent is a
/// `send`/`csend`, and Prism nodes whose flattening gives its Parser right
/// siblings, in order.
fn parser_context<'pr>(stack: &[Node<'pr>], k: usize) -> (bool, Vec<Node<'pr>>) {
    let mut c = k;
    while c > 0 {
        let parent = &stack[c - 1];
        let child = &stack[c];
        let grand = if c >= 2 { Some(&stack[c - 2]) } else { None };
        let mut sibs = vec![];
        match parent {
            Node::StatementsNode { .. } => {
                let s = parent.as_statements_node().unwrap();
                if s.body().len() >= 2 {
                    return (false, after(s.body(), child));
                }
                c -= 1;
                continue;
            }
            Node::BeginNode { .. } => {
                let b = parent.as_begin_node().unwrap();
                if is_opt(b.statements().map(|s| s.as_node()), child) {
                    if let Some(r) = b.rescue_clause() {
                        sibs.push(r.as_node());
                        push_opt(&mut sibs, b.else_clause().map(|e| e.as_node()));
                    } else if let Some(e) = b.ensure_clause() {
                        sibs.push(e.as_node());
                    }
                }
            }
            Node::ElseNode { .. } => {
                if let Some(u) = grand.and_then(|g| g.as_unless_node()) {
                    push_opt(&mut sibs, u.statements().map(|s| s.as_node()));
                }
            }
            Node::IfNode { .. } => {
                let i = parent.as_if_node().unwrap();
                if same(&i.predicate(), child) {
                    push_opt(&mut sibs, i.statements().map(|s| s.as_node()));
                    push_opt(&mut sibs, i.subsequent());
                } else if is_opt(i.statements().map(|s| s.as_node()), child) {
                    push_opt(&mut sibs, i.subsequent());
                }
            }
            Node::UnlessNode { .. } => {
                let u = parent.as_unless_node().unwrap();
                if same(&u.predicate(), child) {
                    push_opt(&mut sibs, u.else_clause().map(|e| e.as_node()));
                    push_opt(&mut sibs, u.statements().map(|s| s.as_node()));
                }
            }
            Node::WhileNode { .. } => {
                let w = parent.as_while_node().unwrap();
                if same(&w.predicate(), child) {
                    push_opt(&mut sibs, w.statements().map(|s| s.as_node()));
                }
            }
            Node::UntilNode { .. } => {
                let w = parent.as_until_node().unwrap();
                if same(&w.predicate(), child) {
                    push_opt(&mut sibs, w.statements().map(|s| s.as_node()));
                }
            }
            Node::CaseNode { .. } => {
                let cn = parent.as_case_node().unwrap();
                if is_opt(cn.predicate(), child) {
                    sibs.extend(cn.conditions().iter());
                    push_opt(&mut sibs, cn.else_clause().map(|e| e.as_node()));
                }
            }
            Node::CaseMatchNode { .. } => {
                let cn = parent.as_case_match_node().unwrap();
                if is_opt(cn.predicate(), child) {
                    sibs.extend(cn.conditions().iter());
                    push_opt(&mut sibs, cn.else_clause().map(|e| e.as_node()));
                }
            }
            Node::WhenNode { .. } => {
                let wn = parent.as_when_node().unwrap();
                if wn.conditions().iter().any(|n| same(&n, child)) {
                    sibs = after(wn.conditions(), child);
                    push_opt(&mut sibs, wn.statements().map(|s| s.as_node()));
                }
            }
            Node::AndNode { .. } => {
                let a = parent.as_and_node().unwrap();
                if same(&a.left(), child) {
                    sibs.push(a.right());
                }
            }
            Node::OrNode { .. } => {
                let o = parent.as_or_node().unwrap();
                if same(&o.left(), child) {
                    sibs.push(o.right());
                }
            }
            Node::ArrayNode { .. } => {
                sibs = after(parent.as_array_node().unwrap().elements(), child);
            }
            Node::AssocNode { .. } => {
                let a = parent.as_assoc_node().unwrap();
                if same(&a.key(), child) {
                    sibs.push(a.value());
                }
            }
            Node::RangeNode { .. } => {
                let r = parent.as_range_node().unwrap();
                if is_opt(r.left(), child) {
                    push_opt(&mut sibs, r.right());
                }
            }
            Node::FlipFlopNode { .. } => {
                let r = parent.as_flip_flop_node().unwrap();
                if is_opt(r.left(), child) {
                    push_opt(&mut sibs, r.right());
                }
            }
            Node::ForNode { .. } => {
                let f = parent.as_for_node().unwrap();
                if same(&f.collection(), child) {
                    push_opt(&mut sibs, f.statements().map(|s| s.as_node()));
                }
            }
            Node::MatchPredicateNode { .. } => {
                let m = parent.as_match_predicate_node().unwrap();
                if same(&m.value(), child) {
                    sibs.push(m.pattern());
                }
            }
            Node::MatchRequiredNode { .. } => {
                let m = parent.as_match_required_node().unwrap();
                if same(&m.value(), child) {
                    sibs.push(m.pattern());
                }
            }
            Node::RescueModifierNode { .. } => {
                let r = parent.as_rescue_modifier_node().unwrap();
                if same(&r.expression(), child) {
                    sibs.push(r.rescue_expression());
                }
            }
            Node::ClassNode { .. } => {
                let cl = parent.as_class_node().unwrap();
                if is_opt(cl.superclass(), child) {
                    push_opt(&mut sibs, cl.body());
                }
            }
            Node::SingletonClassNode { .. } => {
                let cl = parent.as_singleton_class_node().unwrap();
                if same(&cl.expression(), child) {
                    push_opt(&mut sibs, cl.body());
                }
            }
            Node::ConstantPathNode { .. } => {
                // `begin ... end::Foo = value` is `(casgn (kwbegin) :Foo value)`.
                if let Some(w) = grand.and_then(|g| g.as_constant_path_write_node())
                    && same(&w.target().as_node(), parent)
                {
                    sibs.push(w.value());
                }
            }
            Node::ArgumentsNode { .. } => {
                let args = parent.as_arguments_node().unwrap().arguments();
                match grand {
                    Some(Node::CallNode { .. }) => {
                        let mw = c >= 3 && stack[c - 3].as_match_write_node().is_some();
                        return (!mw, vec![]);
                    }
                    Some(
                        Node::IndexOperatorWriteNode { .. }
                        | Node::IndexOrWriteNode { .. }
                        | Node::IndexAndWriteNode { .. }
                        | Node::IndexTargetNode { .. },
                    ) => return (true, vec![]),
                    Some(Node::SuperNode { .. }) => {
                        sibs = after(args, child);
                        let s = grand.unwrap().as_super_node().unwrap();
                        push_opt(
                            &mut sibs,
                            s.block().filter(|b| b.as_block_argument_node().is_some()),
                        );
                    }
                    Some(
                        Node::YieldNode { .. }
                        | Node::ReturnNode { .. }
                        | Node::BreakNode { .. }
                        | Node::NextNode { .. },
                    ) => sibs = after(args, child),
                    _ => {}
                }
            }
            Node::CallNode { .. } => {
                if grand.is_some_and(|g| g.as_match_write_node().is_some()) {
                    return (false, vec![]);
                }
                let call = parent.as_call_node().unwrap();
                // A literal block's body is not a child of the send.
                let in_block = call
                    .block()
                    .is_some_and(|b| b.as_block_node().is_some() && same(&b, child));
                return (!in_block, vec![]);
            }
            Node::CallOperatorWriteNode { .. } => {
                let w = parent.as_call_operator_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::CallOrWriteNode { .. } => {
                let w = parent.as_call_or_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::CallAndWriteNode { .. } => {
                let w = parent.as_call_and_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::IndexOperatorWriteNode { .. } => {
                let w = parent.as_index_operator_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::IndexOrWriteNode { .. } => {
                let w = parent.as_index_or_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::IndexAndWriteNode { .. } => {
                let w = parent.as_index_and_write_node().unwrap();
                return (!same(&w.value(), child), vec![]);
            }
            Node::CallTargetNode { .. } | Node::IndexTargetNode { .. } => return (true, vec![]),
            _ => {}
        }
        return (false, sibs);
    }
    (false, vec![])
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    src: &'a SourceFile,
    /// Prism ancestors of the node being visited: pushed by the branch hooks,
    /// and by the overrides below for the children Prism's default visitors
    /// visit by type (which bypasses the hooks).
    stack: Vec<Node<'pr>>,
    /// How many Parser `resbody` nodes enclose the node being visited.
    depth: usize,
    offenses: Vec<Offense>,
    /// Where upstream's `message` raised (the `resbody`'s start).
    errors: Vec<usize>,
}

impl<'pr> Walker<'_, 'pr> {
    fn push(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|t| same(t, &node)) {
            return false;
        }
        self.stack.push(node);
        true
    }

    /// Whether a name (Prism's bytes, in the source encoding) equals `text`
    /// (UTF-8, from the config) as upstream compares them: Parser's names
    /// are transcoded to UTF-8 from a non-UTF-8 source, and are binary
    /// strings in a binary one, where a non-ASCII name never equals a UTF-8
    /// string or symbol.
    fn is_named(&self, name: &[u8], text: &str) -> bool {
        if name.is_ascii() {
            return name == text.as_bytes();
        }
        !self.src.encoding().is_binary() && self.src.decode_bytes(name) == text
    }

    fn on_resbody(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let Some(var) = node.reference() else { return };
        let name: &[u8] = match &var {
            Node::LocalVariableTargetNode { .. } => var
                .as_local_variable_target_node()
                .unwrap()
                .name()
                .as_slice(),
            Node::InstanceVariableTargetNode { .. } => var
                .as_instance_variable_target_node()
                .unwrap()
                .name()
                .as_slice(),
            Node::ClassVariableTargetNode { .. } => var
                .as_class_variable_target_node()
                .unwrap()
                .name()
                .as_slice(),
            Node::GlobalVariableTargetNode { .. } => var
                .as_global_variable_target_node()
                .unwrap()
                .name()
                .as_slice(),
            Node::ConstantTargetNode { .. } => {
                var.as_constant_target_node().unwrap().name().as_slice()
            }
            Node::ConstantPathTargetNode { .. } => {
                match var.as_constant_path_target_node().unwrap().name() {
                    Some(n) => n.as_slice(),
                    None => return,
                }
            }
            _ => return,
        };
        if self.depth > 0 {
            return;
        }
        let pref = self.cfg.preferred.as_str();
        let preferred = if name.starts_with(b"_") {
            format!("_{pref}")
        } else {
            pref.to_string()
        };
        if self.is_named(name, &preferred) {
            return;
        }

        let mut body = Flat::new(self.cfg.it_lvar);
        if let Some(s) = node.statements() {
            body.visit_statements_node(&s);
        }
        let mut head = Flat::new(self.cfg.it_lvar);
        for e in node.exceptions().iter() {
            head.visit(&e);
        }
        head.visit(&var);
        let shadowed = head
            .ev
            .iter()
            .chain(body.ev.iter())
            .any(|e| matches!(e, Ev::Lvar { name, .. } if self.is_named(name, pref)));
        if shadowed {
            return;
        }

        if self.src.encoding().is_binary() && !name.is_ascii() && !preferred.is_ascii() {
            // `format` raises on the binary name after the UTF-8 one.
            self.errors.push(node.location().start() as usize);
            return;
        }
        let loc = var.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let message = format!(
            "Use `{preferred}` instead of `{}`.",
            self.src.decode_bytes(name)
        );

        let kwbegin = self.stack.iter().rposition(|n| {
            n.as_begin_node()
                .is_some_and(|b| b.begin_keyword_loc().is_some())
        });
        let mut flat = body;
        if let Some(k) = kwbegin {
            let (call_parent, sibs) = parser_context(&self.stack, k);
            if call_parent {
                self.offenses.push(super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    message,
                    begin,
                    end,
                    None,
                ));
                return;
            }
            for s in &sibs {
                flat.visit(s);
            }
        }
        let mut edits = vec![edit(begin, end, preferred.clone())];
        correct(&flat.ev, 0, flat.ev.len(), name, &preferred, &mut edits);
        // Upstream's corrector (a TreeRewriter) reports its replacements in
        // source order (a modifier `if`/`unless` walks its condition first),
        // and merges a repeated identical replacement.
        edits.sort_by_key(|e| (e.begin, e.end));
        edits.dedup_by(|a, b| {
            a.begin == b.begin && a.end == b.end && a.replacement == b.replacement
        });
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        self.on_resbody(node);
        let pushed = self.push(node.as_node());
        self.depth += 1;
        for e in node.exceptions().iter() {
            self.visit(&e);
        }
        if let Some(r) = node.reference() {
            self.visit(&r);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
        self.depth -= 1;
        if pushed {
            self.stack.pop();
        }
        if let Some(s) = node.subsequent() {
            self.visit_rescue_node(&s);
        }
    }

    fn visit_rescue_modifier_node(&mut self, node: &ruby_prism::RescueModifierNode<'pr>) {
        self.visit(&node.expression());
        self.depth += 1;
        self.visit(&node.rescue_expression());
        self.depth -= 1;
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_else_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_block_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_block_argument_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_call_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        let pushed = self.push(node.as_node());
        ruby_prism::visit_parameters_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// The messages for `src` under `.rubocop.yml` `options` (which must
    /// configure natively, or the runner would bridge the cop).
    fn messages(options: &str, src: impl AsRef<[u8]>) -> Vec<String> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-rescued-exceptions-variable-name-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  NewCops: disable\n{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = RescuedExceptionsVariableName
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .expect("configures natively");
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_ref().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let out = cop
            .investigate(&file)
            .into_iter()
            .map(|o| o.message)
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    const SRC: &str = "begin\n  foo\nrescue StandardError => zzz\n  bar(zzz)\nend\n";

    #[test]
    fn configures_natively_with_default_config() {
        assert_eq!(messages("", SRC), ["Use `e` instead of `zzz`."]);
    }

    #[test]
    fn configures_natively_with_preferred_name() {
        for name in ["_err", "error", "ex", "exception"] {
            let options = format!("{COP_NAME}:\n  PreferredName: {name}\n");
            assert_eq!(
                messages(&options, SRC),
                [format!("Use `{name}` instead of `zzz`.")]
            );
        }
    }

    /// `begin; x; rescue => {var}; {body}; end` in an ISO-8859-1 source.
    fn latin1(var: &[u8], body: &[u8]) -> Vec<u8> {
        let mut src = b"# encoding: iso-8859-1\nbegin\n  x\nrescue => ".to_vec();
        src.extend_from_slice(var);
        src.extend_from_slice(b"\n  ");
        src.extend_from_slice(body);
        src.extend_from_slice(b"\nend\n");
        src
    }

    #[test]
    fn transcodes_a_non_utf8_name_for_the_message() {
        assert_eq!(
            messages("", latin1(b"caf\xe9", b"caf\xe9")),
            ["Use `e` instead of `caf\u{e9}`."]
        );
        assert_eq!(
            messages("", latin1(b"A::Na\xefve", b"x")),
            ["Use `e` instead of `Na\u{ef}ve`."]
        );
        assert_eq!(
            messages("", latin1(b"@na\xefve", b"x")),
            ["Use `e` instead of `@na\u{ef}ve`."]
        );
        let sjis = b"# encoding: shift_jis\nbegin\n  x\nrescue => a\x93\xfa\n  a\x93\xfa\nend\n";
        assert_eq!(messages("", sjis), ["Use `e` instead of `a\u{65e5}`."]);
    }

    #[test]
    fn compares_a_non_utf8_name_with_preferred_name_transcoded() {
        let options = format!("{COP_NAME}:\n  PreferredName: \u{e9}\n");
        // The variable is the preferred name.
        assert!(messages(&options, latin1(b"\xe9", b"\xe9")).is_empty());
        // A local variable named like the preferred name shadows it.
        assert!(messages(&options, latin1(b"ex", b"\xe9 = 1; \xe9")).is_empty());
        assert_eq!(
            messages(&options, latin1(b"ex", b"ex")),
            ["Use `\u{e9}` instead of `ex`."]
        );
    }

    #[test]
    fn keeps_a_binary_name_unequal_to_preferred_name() {
        let options = format!("{COP_NAME}:\n  PreferredName: \u{e9}\n");
        // The non-ASCII binary name is no match, and the message raises.
        let src = "# encoding: binary\nbegin\n  x\nrescue => \u{e9}\n  \u{e9}\nend\n";
        assert!(messages(&options, src).is_empty());
        // A binary local variable does not shadow the preferred name.
        let src = "# encoding: binary\nbegin\n  x\nrescue => ex\n  \u{e9} = 1; \u{e9}\nend\n";
        assert_eq!(messages(&options, src), ["Use `\u{e9}` instead of `ex`."]);
        // An ASCII preferred name: the message keeps the name's bytes.
        let src = "# encoding: binary\nbegin\n  x\nrescue => caf\u{e9}\nend\n";
        assert_eq!(messages("", src), ["Use `e` instead of `caf\u{e9}`."]);
    }
}
