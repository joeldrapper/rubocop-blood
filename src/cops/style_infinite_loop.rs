//! `Style/InfiniteLoop`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags `while`/`while_post` loops whose
//! condition is a `truthy_literal?` and `until`/`until_post` loops whose
//! condition is a `falsey_literal?`, at the loop keyword, unless some
//! local variable of the file (every `VariableForce` scope's variables,
//! collected in `after_leaving_scope` before the cop's walk) is assigned
//! inside the loop, not assigned before it and referenced after it. Those
//! checks are positional only, so what has to match upstream is which
//! assignments and references `VariableForce` files under which variable:
//!
//! * Assignments: `lvasgn` (`LocalVariableWriteNode`, whole node; a
//!   `LocalVariableTargetNode` outside a pattern, i.e. multiple assignment,
//!   `for`, `rescue => e`), the `lvasgn` of `op_asgn`/`or_asgn`/`and_asgn`
//!   (the name only) and `match_with_lvasgn` (`MatchWriteNode`, whole node,
//!   once per target). Pattern variables (`match_var`) and arguments only
//!   declare.
//! * References: `lvar`, the whole operator assignment, a `binding` send
//!   whose first argument is absent or has no children (every accessible
//!   variable), and `zsuper` (accessible method arguments).
//! * Scopes: `def`/`defs`/`class`/`sclass`/`module` stop name lookup, block
//!   scopes (`BlockNode`, `LambdaNode`) do not. The receiver of a `defs`,
//!   class name and superclass, `sclass` subject, module name and a block's
//!   call belong to the outer scope. Post-condition loops scan their body
//!   first, `for` its collection, multiple assignment its right side, and an
//!   `in` pattern comes before its guard. A redeclared argument replaces the
//!   earlier variable in its scope's table.
//!
//! Prism, like Parser, turns a range or regexp condition into a flip-flop or
//! `match_current_line`, so those are not literals; `__FILE__` is a `str`
//! and `__LINE__` an `int` in Parser, `__ENCODING__` a `const`.
//!
//! The correction makes upstream's `replace`/`remove` calls: `begin` becomes
//! `loop do` and the condition after `end` goes for a post-condition loop; a
//! modifier loop becomes `loop { body }` on one line or a `loop do` block
//! indented with `Alignment#indentation` otherwise (`IndentationWidth` of
//! the cop, else `Layout/IndentationWidth`'s `Width`, else 2); otherwise the
//! keyword through `do` or the condition becomes `loop do`.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    BlockLocalVariableNode, BlockNode, BlockParameterNode, CallNode, ClassNode, DefNode, ForNode,
    ForwardingSuperNode, InNode, KeywordRestParameterNode, LambdaNode, LocalVariableAndWriteNode,
    LocalVariableOperatorWriteNode, LocalVariableOrWriteNode, LocalVariableReadNode,
    LocalVariableTargetNode, LocalVariableWriteNode, MatchPredicateNode, MatchRequiredNode,
    MatchWriteNode, ModuleNode, MultiWriteNode, Node, OptionalKeywordParameterNode,
    OptionalParameterNode, PinnedExpressionNode, RequiredKeywordParameterNode,
    RequiredParameterNode, RestParameterNode, SingletonClassNode, StatementsNode, UntilNode, Visit,
    WhileNode,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/InfiniteLoop";

const MSG: &str = "Use `Kernel#loop` for infinite loops.";

pub const COP: super::Cop = super::Cop {
    native: Some(&InfiniteLoop),
    status: super::Status::Ported,
    notes: "0 diffs: spec corpus, real-world corpus (--only), adversarial scratch files (VariableForce scoping, binding/zsuper references, pattern variables, post-condition and modifier loops, CRLF, multibyte, IndentationWidth), -a/-A",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct InfiniteLoop;

struct Configured {
    /// `Alignment#configured_indentation_width`.
    width: usize,
    /// `safe_autocorrect?` (`Offense#correction_safe`).
    safe: bool,
    /// parser_whitequark: a spaced sign folds into a numeric literal (`while
    /// - 1` loops on `(int -1)`; Prism has a `-@` CallNode,
    /// `util::signed_numeric`).
    whitequark: bool,
}

impl super::NativeCop for InfiniteLoop {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            width: configured_indentation_width(cop_config, config)?,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
/// Anything but a non-negative integer (which upstream's `' ' * width`
/// would truncate or raise on) goes to the bridge.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<usize, String> {
    use crate::config::Value;
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) if *i >= 0 => return Ok(*i as usize),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, &file.parse.node(), self);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

fn check(source: &SourceFile, root: &Node<'_>, cfg: &Configured) -> Vec<Offense> {
    let mut finder = LoopFinder {
        source,
        cfg,
        loops: Vec::new(),
    };
    finder.visit(root);
    if finder.loops.is_empty() {
        return Vec::new();
    }
    let mut vf = VariableForce {
        scopes: Vec::new(),
        vars: Vec::new(),
        in_pattern: false,
    };
    vf.push_scope(ScopeKind::Other);
    vf.visit(root);
    let vars: Vec<&Var> = vf.vars.iter().filter(|v| !v.dropped).collect();
    finder
        .loops
        .into_iter()
        .filter(|lp| {
            !vars.iter().any(|v| {
                v.assigns.iter().any(|&(b, e)| b >= lp.begin && e <= lp.end)
                    && !v.assigns.iter().any(|&(_, e)| e < lp.begin)
                    && v.refs.iter().any(|&r| r > lp.end)
            })
        })
        .map(|lp| Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: lp.kw.0,
            end: lp.kw.1,
            correctable: true,
            edits: lp.edits,
            ..Default::default()
        })
        .collect()
}

/// A loop upstream reports unless a variable keeps it.
struct Loop {
    begin: usize,
    end: usize,
    kw: (usize, usize),
    edits: Vec<Edit>,
}

/// The parts of a `WhileNode`/`UntilNode` the cop looks at.
struct LoopParts<'pr> {
    node: (usize, usize),
    kw: (usize, usize),
    do_kw: Option<(usize, usize)>,
    end_kw: Option<(usize, usize)>,
    predicate: Node<'pr>,
    statements: Option<StatementsNode<'pr>>,
    post: bool,
}

fn range(loc: &ruby_prism::Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// `truthy_literal?`: `str dstr xstr int float sym dsym array hash regexp
/// true irange erange complex rational regopt`.
fn truthy_literal(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::SourceFileNode { .. }
            | Node::XStringNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::IntegerNode { .. }
            | Node::SourceLineNode { .. }
            | Node::FloatNode { .. }
            | Node::SymbolNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::RegularExpressionNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::TrueNode { .. }
            | Node::RangeNode { .. }
            | Node::ImaginaryNode { .. }
            | Node::RationalNode { .. }
    )
}

/// `falsey_literal?`: `false nil`.
fn falsey_literal(node: &Node<'_>) -> bool {
    matches!(node, Node::FalseNode { .. } | Node::NilNode { .. })
}

struct LoopFinder<'a> {
    source: &'a SourceFile,
    cfg: &'a Configured,
    loops: Vec<Loop>,
}

impl LoopFinder<'_> {
    fn found(&mut self, lp: LoopParts<'_>) {
        let edits = self.autocorrect(&lp);
        self.loops.push(Loop {
            begin: lp.node.0,
            end: lp.node.1,
            kw: lp.kw,
            edits,
        });
    }

    fn autocorrect(&self, lp: &LoopParts<'_>) -> Vec<Edit> {
        let edit = |begin: usize, end: usize, text: String| Edit {
            begin,
            end,
            replacement: text.into_bytes(),
            replacement_json: None,
        };
        let body = lp.statements.as_ref().and_then(|s| s.body().iter().next());
        if lp.post {
            // `replace_begin_end_with_modifier`.
            let Some(Node::BeginNode { .. }) = body else {
                return Vec::new();
            };
            let begin = body.unwrap();
            let begin = begin.as_begin_node().unwrap();
            let (Some(b), Some(e)) = (begin.begin_keyword_loc(), begin.end_keyword_loc()) else {
                return Vec::new();
            };
            let b = range(&b);
            let e = range(&e);
            vec![
                edit(b.0, b.1, "loop do".into()),
                edit(e.1, lp.node.1, String::new()),
            ]
        } else if lp.end_kw.is_none() {
            // Modifier form: `modifier_replacement`.
            let Some(body) = body else {
                return Vec::new();
            };
            let src = self.source;
            let (bb, be) = range(&body.location());
            let body_src = src.text(bb, be);
            let idx = src.line_index();
            let text = if idx.line_of(lp.node.0) == idx.line_of(lp.node.1) {
                format!("loop {{ {body_src} }}")
            } else {
                let line = src.line_text(idx.line_of(bb));
                let leading: String = line
                    .chars()
                    .take_while(|&c| c.is_ascii() && super::util::is_space(c as u8))
                    .collect();
                let indent = " ".repeat(super::util::column(src, lp.node.0) + self.cfg.width);
                // `body.source.gsub(/^/, indent)`: before every line but an
                // empty one after a final newline.
                let mut indented = String::with_capacity(body_src.len() + indent.len());
                let mut at_line_start = true;
                for c in body_src.chars() {
                    if at_line_start {
                        indented.push_str(&indent);
                    }
                    indented.push(c);
                    at_line_start = c == '\n';
                }
                if body_src.is_empty() {
                    indented.push_str(&indent);
                }
                let sep = format!("\n{leading}");
                ["loop do", &indented, "end"].join(&sep)
            };
            vec![edit(lp.node.0, lp.node.1, text)]
        } else {
            // `non_modifier_range`.
            let end = match lp.do_kw {
                Some((_, e)) => e,
                None => lp.predicate.location().end() as usize,
            };
            vec![edit(lp.kw.0, end, "loop do".into())]
        }
    }
}

impl<'pr> Visit<'pr> for LoopFinder<'_> {
    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        let predicate = node.predicate();
        let signed = self.cfg.whitequark
            && predicate
                .as_call_node()
                .is_some_and(|c| super::util::signed_numeric(&c).is_some());
        if signed || truthy_literal(&predicate) {
            self.found(LoopParts {
                node: range(&node.location()),
                kw: range(&node.while_keyword_loc()),
                do_kw: node.do_keyword_loc().map(|l| range(&l)),
                end_kw: node.end_keyword_loc().map(|l| range(&l)),
                predicate: node.predicate(),
                statements: node.statements(),
                post: node.is_begin_modifier(),
            });
        }
        ruby_prism::visit_while_node(self, node);
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if falsey_literal(&node.predicate()) {
            self.found(LoopParts {
                node: range(&node.location()),
                kw: range(&node.until_keyword_loc()),
                do_kw: node.do_keyword_loc().map(|l| range(&l)),
                end_kw: node.end_keyword_loc().map(|l| range(&l)),
                predicate: node.predicate(),
                statements: node.statements(),
                post: node.is_begin_modifier(),
            });
        }
        ruby_prism::visit_until_node(self, node);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    /// `block`/`numblock`/`itblock`: name lookup continues outwards.
    Block,
    /// `def`/`defs`.
    Def,
    /// The top level, `class`, `sclass`, `module`.
    Other,
}

struct Scope {
    kind: ScopeKind,
    vars: HashMap<Vec<u8>, usize>,
}

/// A `VariableForce::Variable`: where it is assigned and referenced.
struct Var {
    /// Declared by an argument node.
    argument: bool,
    /// Its scope is a `def`/`defs` (`method_argument?` with `argument`).
    def_scope: bool,
    /// Replaced in its scope's table by a later declaration, so not among
    /// the scope's variables when it is left.
    dropped: bool,
    /// Assignment node ranges.
    assigns: Vec<(usize, usize)>,
    /// Reference node starts.
    refs: Vec<usize>,
}

struct VariableForce {
    scopes: Vec<Scope>,
    vars: Vec<Var>,
    /// Inside a pattern, where a target is a `match_var`.
    in_pattern: bool,
}

impl VariableForce {
    fn push_scope(&mut self, kind: ScopeKind) {
        self.scopes.push(Scope {
            kind,
            vars: HashMap::new(),
        });
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    /// `VariableTable#find_variable`.
    fn find(&self, name: &[u8]) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if let Some(&v) = scope.vars.get(name) {
                return Some(v);
            }
            if scope.kind != ScopeKind::Block {
                return None;
            }
        }
        None
    }

    /// `VariableTable#declare_variable`.
    fn declare(&mut self, name: &[u8], argument: bool) -> usize {
        let id = self.vars.len();
        let scope = self.scopes.last_mut().unwrap();
        self.vars.push(Var {
            argument,
            def_scope: scope.kind == ScopeKind::Def,
            dropped: false,
            assigns: Vec::new(),
            refs: Vec::new(),
        });
        if let Some(old) = scope.vars.insert(name.to_vec(), id) {
            self.vars[old].dropped = true;
        }
        id
    }

    fn declare_unless_exists(&mut self, name: &[u8]) {
        if self.find(name).is_none() {
            self.declare(name, false);
        }
    }

    fn assign(&mut self, name: &[u8], range: (usize, usize)) {
        if let Some(v) = self.find(name) {
            self.vars[v].assigns.push(range);
        }
    }

    fn reference(&mut self, name: &[u8], begin: usize) {
        if let Some(v) = self.find(name) {
            self.vars[v].refs.push(begin);
        }
    }

    /// `VariableTable#accessible_variables`.
    fn accessible(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for scope in self.scopes.iter().rev() {
            out.extend(scope.vars.values().copied());
            if scope.kind != ScopeKind::Block {
                break;
            }
        }
        out
    }

    fn scope<F: FnOnce(&mut Self)>(&mut self, kind: ScopeKind, f: F) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        self.push_scope(kind);
        f(self);
        self.pop_scope();
        self.in_pattern = saved;
    }

    fn pattern<'pr>(&mut self, node: &Node<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, true);
        self.visit(node);
        self.in_pattern = saved;
    }

    fn param(&mut self, name: Option<ruby_prism::ConstantId<'_>>) {
        if let Some(n) = name {
            self.declare(n.as_slice(), true);
        }
    }
}

/// `process_send`'s `return if args && !args.children.empty?` for the
/// first Parser argument.
fn first_arg_has_children(node: &Node<'_>) -> bool {
    match node {
        Node::NilNode { .. }
        | Node::TrueNode { .. }
        | Node::FalseNode { .. }
        | Node::SelfNode { .. }
        | Node::ForwardingArgumentsNode { .. } => false,
        // `super()` and `yield` are childless `super`/`yield` nodes.
        Node::SuperNode { .. } => node
            .as_super_node()
            .is_some_and(|s| s.arguments().is_some() || s.block().is_some()),
        Node::YieldNode { .. } => node
            .as_yield_node()
            .is_some_and(|y| y.arguments().is_some()),
        Node::ForwardingSuperNode { .. } => node
            .as_forwarding_super_node()
            .is_some_and(|s| s.block().is_some()),
        Node::ArrayNode { .. } => node
            .as_array_node()
            .is_some_and(|a| a.elements().iter().next().is_some()),
        Node::HashNode { .. } => node
            .as_hash_node()
            .is_some_and(|h| h.elements().iter().next().is_some()),
        Node::ParenthesesNode { .. } => node
            .as_parentheses_node()
            .is_some_and(|p| p.body().is_some()),
        Node::SplatNode { .. } => node
            .as_splat_node()
            .is_some_and(|s| s.expression().is_some()),
        _ => true,
    }
}

impl<'pr> Visit<'pr> for VariableForce {
    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        self.visit(&node.value());
        self.assign(name, range(&node.location()));
    }

    fn visit_local_variable_target_node(&mut self, node: &LocalVariableTargetNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        if !self.in_pattern {
            self.assign(name, range(&node.location()));
        }
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &LocalVariableOperatorWriteNode<'pr>,
    ) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        self.reference(name, node.location().start() as usize);
        self.visit(&node.value());
        self.assign(name, range(&node.name_loc()));
    }

    fn visit_local_variable_or_write_node(&mut self, node: &LocalVariableOrWriteNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        self.reference(name, node.location().start() as usize);
        self.visit(&node.value());
        self.assign(name, range(&node.name_loc()));
    }

    fn visit_local_variable_and_write_node(&mut self, node: &LocalVariableAndWriteNode<'pr>) {
        let name = node.name();
        let name = name.as_slice();
        self.declare_unless_exists(name);
        self.reference(name, node.location().start() as usize);
        self.visit(&node.value());
        self.assign(name, range(&node.name_loc()));
    }

    fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
        self.reference(node.name().as_slice(), node.location().start() as usize);
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `process_regexp_named_captures`: declare, rhs, regexp, assign.
        let names: Vec<Vec<u8>> = node
            .targets()
            .iter()
            .filter_map(|t| t.as_local_variable_target_node())
            .map(|t| t.name().as_slice().to_vec())
            .collect();
        for n in &names {
            self.declare_unless_exists(n);
        }
        let call = node.call();
        if let Some(args) = call.arguments() {
            self.visit_arguments_node(&args);
        }
        if let Some(recv) = call.receiver() {
            self.visit(&recv);
        }
        let r = range(&node.location());
        for n in &names {
            self.assign(n, r);
        }
    }

    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        self.visit(&node.value());
        for n in node.lefts().iter() {
            self.visit(&n);
        }
        if let Some(r) = node.rest() {
            self.visit(&r);
        }
        for n in node.rights().iter() {
            self.visit(&n);
        }
    }

    fn visit_while_node(&mut self, node: &WhileNode<'pr>) {
        if node.is_begin_modifier() {
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&node.predicate());
        } else {
            ruby_prism::visit_while_node(self, node);
        }
    }

    fn visit_until_node(&mut self, node: &UntilNode<'pr>) {
        if node.is_begin_modifier() {
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
            self.visit(&node.predicate());
        } else {
            ruby_prism::visit_until_node(self, node);
        }
    }

    fn visit_for_node(&mut self, node: &ForNode<'pr>) {
        self.visit(&node.collection());
        self.visit(&node.index());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_in_node(&mut self, node: &InNode<'pr>) {
        let pattern = node.pattern();
        // An `if`/`unless` pattern is Parser's guard, after its pattern.
        let guard = match &pattern {
            Node::IfNode { .. } => {
                let n = pattern.as_if_node().unwrap();
                Some((n.statements(), n.predicate()))
            }
            Node::UnlessNode { .. } => {
                let n = pattern.as_unless_node().unwrap();
                Some((n.statements(), n.predicate()))
            }
            _ => None,
        };
        match guard {
            Some((statements, predicate)) => {
                if let Some(s) = statements {
                    for p in s.body().iter() {
                        self.pattern(&p);
                    }
                }
                self.visit(&predicate);
            }
            None => self.pattern(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &PinnedExpressionNode<'pr>) {
        let saved = std::mem::replace(&mut self.in_pattern, false);
        self.visit(&node.expression());
        self.in_pattern = saved;
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // `process_send` (a `csend` is not a `send`).
        if node.name().as_slice() == b"binding" && !node.is_safe_navigation() {
            let first = node
                .arguments()
                .and_then(|a| a.arguments().iter().next())
                .or_else(|| {
                    node.block()
                        .filter(|b| matches!(b, Node::BlockArgumentNode { .. }))
                });
            if first.is_none_or(|a| !first_arg_has_children(&a)) {
                let begin = node.location().start() as usize;
                for v in self.accessible() {
                    self.vars[v].refs.push(begin);
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        // `process_zero_arity_super`.
        let begin = node.location().start() as usize;
        for v in self.accessible() {
            if self.vars[v].argument && self.vars[v].def_scope {
                self.vars[v].refs.push(begin);
            }
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_block_node(&mut self, node: &BlockNode<'pr>) {
        self.scope(ScopeKind::Block, |s| ruby_prism::visit_block_node(s, node));
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.scope(ScopeKind::Block, |s| ruby_prism::visit_lambda_node(s, node));
    }

    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        self.scope(ScopeKind::Def, |s| {
            if let Some(p) = node.parameters() {
                s.visit_parameters_node(&p);
            }
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(sc) = node.superclass() {
            self.visit(&sc);
        }
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.visit(&node.constant_path());
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_singleton_class_node(&mut self, node: &SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        self.scope(ScopeKind::Other, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_required_parameter_node(&mut self, node: &RequiredParameterNode<'pr>) {
        self.param(Some(node.name()));
    }

    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.param(Some(node.name()));
        self.visit(&node.value());
    }

    fn visit_rest_parameter_node(&mut self, node: &RestParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_required_keyword_parameter_node(&mut self, node: &RequiredKeywordParameterNode<'pr>) {
        self.param(Some(node.name()));
    }

    fn visit_optional_keyword_parameter_node(&mut self, node: &OptionalKeywordParameterNode<'pr>) {
        self.param(Some(node.name()));
        self.visit(&node.value());
    }

    fn visit_keyword_rest_parameter_node(&mut self, node: &KeywordRestParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_block_parameter_node(&mut self, node: &BlockParameterNode<'pr>) {
        self.param(node.name());
    }

    fn visit_block_local_variable_node(&mut self, node: &BlockLocalVariableNode<'pr>) {
        self.param(Some(node.name()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<Offense> {
        run_engine(src, false)
    }

    fn run_engine(src: &str, whitequark: bool) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let cfg = Configured {
            width: 2,
            safe: false,
            whitequark,
        };
        let mut offs = check(&file, &result.node(), &cfg);
        crate::offense::sort(&mut offs);
        offs
    }

    fn corrected(src: &str) -> String {
        let mut out = src.as_bytes().to_vec();
        let mut edits: Vec<Edit> = run(src).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.splice(e.begin..e.end, e.replacement);
        }
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn literals() {
        assert_eq!(run("while true; x; end\n").len(), 1);
        assert_eq!(run("while 1; x; end\n").len(), 1);
        assert_eq!(run("while __FILE__; x; end\n").len(), 1);
        assert_eq!(run("until nil; x; end\n").len(), 1);
        assert_eq!(run("while (true); x; end\n").len(), 0);
        assert_eq!(run("while 1..2; x; end\n").len(), 0);
        assert_eq!(run("while /a/; x; end\n").len(), 0);
        assert_eq!(run("until true; x; end\n").len(), 0);
    }

    #[test]
    fn spaced_signed_literals_under_whitequark() {
        assert_eq!(run_engine("while - 1; x; end\n", true).len(), 1);
        assert_eq!(run_engine("while + 1.5; x; end\n", true).len(), 1);
        assert_eq!(run_engine("while - 1; x; end\n", false).len(), 0);
        assert_eq!(run_engine("while - -1; x; end\n", true).len(), 0);
        assert_eq!(run_engine("while - 1.abs; x; end\n", true).len(), 0);
    }

    #[test]
    fn variables() {
        assert_eq!(run("while true\n  a = 1\nend\np a\n").len(), 0);
        assert_eq!(run("a = 0\nwhile true\n  a = 1\nend\np a\n").len(), 1);
        assert_eq!(run("while true\n  a = 1\nend\n").len(), 1);
        assert_eq!(
            run("[1].each do\n  while true\n    a = 1\n  end\nend\na = 2\np a\n").len(),
            1
        );
        assert_eq!(
            run("def m(a)\n  while true\n    a = 1\n  end\n  super\nend\n").len(),
            0
        );
        assert_eq!(run("while true\n  a = 1\nend\nbinding\n").len(), 0);
        assert_eq!(run("while true\n  a = 1\nend\nbinding(1)\n").len(), 1);
    }

    #[test]
    fn corrections() {
        assert_eq!(
            corrected("while true do\n  x\nend\n"),
            "loop do\n  x\nend\n"
        );
        assert_eq!(corrected("x while true\n"), "loop { x }\n");
        assert_eq!(
            corrected("begin\n  x\nend until false\n"),
            "loop do\n  x\nend\n"
        );
        assert_eq!(
            corrected("  foo(\n    1\n  ) while true\n"),
            "  loop do\n      foo(\n        1\n      )\n  end\n"
        );
    }
}
