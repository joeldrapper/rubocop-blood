//! `Lint/SuppressedExceptionInNumberConversion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `rescue` node. When its
//! parent is a `kwbegin` holding only that `rescue`, whose body is a numeric
//! constructor call and whose single `resbody` has no variable, an optional
//! exception list and a `nil` or empty body (and no `else`), the offense is
//! the `kwbegin`, provided every rescued class's source is one of
//! `ArgumentError`, `TypeError`, `::ArgumentError`, `::TypeError` (otherwise
//! nothing). Failing that, a `rescue` whose body is a numeric constructor and
//! whose single `resbody` has no exceptions, no variable and a literal `nil`
//! body (no `else`) is the offense itself. Calls that already pass an
//! `exception:` key are skipped. The correction replaces the offense with
//! `Recv<dot>Name(args, exception: false)`. Parser-vs-Prism mapping:
//!
//! * Parser `rescue` = a Prism RescueModifierNode (`expr rescue nil`: body
//!   `expr`, one `resbody` with no exceptions or variable and body
//!   `rescue_expression`), or a BeginNode with a `rescue_clause` (explicit
//!   `begin`, or the implicit body of a `def`, block, lambda, class, module or
//!   singleton class): body = its statements (only a lone statement can be a
//!   call), one `resbody` per RescueNode in the `subsequent` chain, `else` =
//!   the else clause's statements (an empty `else` is `nil` in Parser, so it
//!   still matches).
//! * The `rescue`'s parent is a `kwbegin` holding only it when the BeginNode
//!   has a `begin` keyword and no `ensure` (with `ensure` the parent is an
//!   `ensure` node), or, for a RescueModifierNode, when it is the lone
//!   statement of a BeginNode with a `begin` keyword and no rescue, else or
//!   ensure clause.
//! * The Parser `rescue` range of an implicit-begin body runs from the body
//!   statement to the `resbody`'s end (its `nil`), or to the `else` keyword
//!   when an empty `else` follows. A RescueModifierNode's range is Parser's.
//! * `(call recv {:Integer ...} _ _?)`: a CallNode (`send`/`csend`) without a
//!   literal block, whose Parser arguments (a `&blk` included, via
//!   `parser_args`) number 1 or 2 (exactly 1 for `Float`); the receiver is
//!   absent or `Kernel`/`::Kernel` (`util::is_global_const`).
//! * `hash_type?` = HashNode or KeywordHashNode; its `pairs` are the
//!   AssocNodes; `sym_type?` = SymbolNode (`:"a#{b}"` is an
//!   InterpolatedSymbolNode, a `dsym`).
//! * Exception list sources are each exception node's source (a splat
//!   includes its `*`).

use super::nodes::Kind;
use super::util::{is_global_const, offense, parser_args};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BeginNode, CallNode, Node, RescueModifierNode, RescueNode};

pub const COP_NAME: &str = "Lint/SuppressedExceptionInNumberConversion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SuppressedExceptionInNumberConversion),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), edge cases at \
            TargetRubyVersion 2.5/2.6/3.3; autocorrect a/A on rails, mastodon, \
            discourse and the spec corpus",
};

const EXPECTED_EXCEPTION_CLASSES: &[&[u8]] = &[
    b"ArgumentError",
    b"TypeError",
    b"::ArgumentError",
    b"::TypeError",
];

pub struct SuppressedExceptionInNumberConversion;

pub struct Cfg;

impl super::NativeCop for SuppressedExceptionInNumberConversion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            offenses: vec![],
        };
        let nodes = file.nodes();
        // A `begin` holding nothing but a rescue modifier reports it itself;
        // the old walk then visited the modifier's children without
        // visiting the modifier.
        let mut wrapped_by: Option<u32> = None;
        for id in nodes.ids_of_any(&[Kind::BeginNode, Kind::RescueModifierNode]) {
            let node = nodes.node(id);
            if let Some(begin) = node.as_begin_node() {
                if w.on_begin(&begin) {
                    wrapped_by = Some(id);
                }
            } else {
                let m = node.as_rescue_modifier_node().unwrap();
                if wrapped_by.is_some()
                    && nodes.parent(id).and_then(|p| nodes.parent(p)) == wrapped_by
                {
                    continue;
                }
                w.on_rescue_modifier(&m, None);
            }
        }
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    offenses: Vec<Offense>,
}

/// `numeric_method?`: the call, when the node is a numeric constructor call.
fn numeric_method<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    if let Some(r) = call.receiver()
        && !is_global_const(&r, &[b"Kernel"])
    {
        return None;
    }
    let n = parser_args(call.arguments(), call.block()).len();
    let ok = match call.name().as_slice() {
        b"Integer" | b"BigDecimal" | b"Complex" | b"Rational" => n == 1 || n == 2,
        b"Float" => n == 1,
        _ => false,
    };
    ok.then_some(call)
}

/// The lone statement of an optional StatementsNode.
fn lone_statement<'pr>(stmts: Option<ruby_prism::StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let body = stmts?.body();
    if body.len() != 1 {
        return None;
    }
    body.iter().next()
}

/// Whether the statements are exactly a literal `nil` (`(nil)`).
fn is_nil_body(stmts: Option<ruby_prism::StatementsNode<'_>>) -> bool {
    lone_statement(stmts).is_some_and(|n| n.as_nil_node().is_some())
}

/// A BeginNode's `else`: `Ok(None)` for none, `Ok(Some(end of the else
/// keyword))` for an empty one (Parser's `else` child is still `nil`), and
/// `Err` for one with a body.
fn else_state(begin: &BeginNode<'_>) -> Result<Option<usize>, ()> {
    match begin.else_clause() {
        None => Ok(None),
        Some(e) if e.statements().is_none() => Ok(Some(e.else_keyword_loc().end() as usize)),
        Some(_) => Err(()),
    }
}

fn exception_keyword_argument(call: &CallNode<'_>) -> bool {
    parser_args(call.arguments(), call.block())
        .iter()
        .any(|arg| {
            let elements: Vec<Node<'_>> = if let Some(h) = arg.as_hash_node() {
                h.elements().iter().collect()
            } else if let Some(h) = arg.as_keyword_hash_node() {
                h.elements().iter().collect()
            } else {
                return false;
            };
            elements.iter().any(|e| {
                e.as_assoc_node().is_some_and(|pair| {
                    pair.key()
                        .as_symbol_node()
                        .is_some_and(|s| s.unescaped() == b"exception")
                })
            })
        })
}

fn node_src<'s>(src: &'s [u8], node: &Node<'_>) -> &'s [u8] {
    let l = node.location();
    &src[l.start() as usize..l.end() as usize]
}

impl Walker<'_> {
    /// The rest of `on_rescue` once `method` and the offense node's range
    /// are known.
    fn report(&mut self, method: &CallNode<'_>, begin: usize, end: usize) {
        if exception_keyword_argument(method) {
            return;
        }
        let src = self.src;
        let mut prefer: Vec<u8> = method.name().as_slice().to_vec();
        prefer.push(b'(');
        for arg in parser_args(method.arguments(), method.block()) {
            prefer.extend_from_slice(node_src(src, &arg));
            prefer.extend_from_slice(b", ");
        }
        prefer.extend_from_slice(b"exception: false)");
        if let Some(recv) = method.receiver() {
            let mut p = node_src(src, &recv).to_vec();
            if let Some(dot) = method.call_operator_loc() {
                p.extend_from_slice(dot.as_slice());
            }
            p.extend_from_slice(&prefer);
            prefer = p;
        }
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let prefer_s = String::from_utf8_lossy(&prefer).into_owned();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Use `{prefer_s}` instead."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: prefer,
                replacement_json: None,
            }]),
        ));
    }

    /// `on_rescue` for a RescueModifierNode; `kwbegin` is the enclosing
    /// BeginNode's range when it is a `kwbegin` holding only this node.
    fn on_rescue_modifier(
        &mut self,
        node: &RescueModifierNode<'_>,
        kwbegin: Option<(usize, usize)>,
    ) {
        let Some(method) = numeric_method(&node.expression()) else {
            return;
        };
        let body_nil = node.rescue_expression().as_nil_node().is_some();
        if let Some((b, e)) = kwbegin {
            // `begin_numeric_constructor_rescue_nil` with no exception list.
            if body_nil {
                self.report(&method, b, e);
            }
            return;
        }
        if body_nil {
            let l = node.location();
            self.report(&method, l.start() as usize, l.end() as usize);
        }
    }

    /// `on_rescue` for a BeginNode with a rescue clause.
    fn on_rescue_begin(&mut self, begin: &BeginNode<'_>, rescue: &RescueNode<'_>) {
        if rescue.subsequent().is_some() || rescue.reference().is_some() {
            return;
        }
        let Some(stmt) = lone_statement(begin.statements()) else {
            return;
        };
        let Some(method) = numeric_method(&stmt) else {
            return;
        };
        let Ok(empty_else) = else_state(begin) else {
            return;
        };
        let kwbegin = begin.begin_keyword_loc().is_some() && begin.ensure_clause().is_none();
        if kwbegin {
            let body = rescue.statements();
            if !(body.is_none() || is_nil_body(body)) {
                return;
            }
            for exc in rescue.exceptions().iter() {
                if !EXPECTED_EXCEPTION_CLASSES.contains(&node_src(self.src, &exc)) {
                    return;
                }
            }
            let l = begin.location();
            self.report(&method, l.start() as usize, l.end() as usize);
            return;
        }
        if !rescue.exceptions().is_empty() || !is_nil_body(rescue.statements()) {
            return;
        }
        let start = stmt.location().start() as usize;
        let end = empty_else.unwrap_or_else(|| {
            lone_statement(rescue.statements()).map_or(0, |n| n.location().end() as usize)
        });
        self.report(&method, start, end);
    }
}

impl Walker<'_> {
    /// Whether the `begin` reported its lone rescue modifier.
    fn on_begin(&mut self, node: &BeginNode<'_>) -> bool {
        if let Some(rescue) = node.rescue_clause() {
            self.on_rescue_begin(node, &rescue);
        } else if node.begin_keyword_loc().is_some()
            && node.ensure_clause().is_none()
            && node.else_clause().is_none()
            && let Some(stmt) = lone_statement(node.statements())
            && let Some(m) = stmt.as_rescue_modifier_node()
        {
            let l = node.location();
            self.on_rescue_modifier(&m, Some((l.start() as usize, l.end() as usize)));
            // The modifier's children are still checked, the modifier not again.
            return true;
        }
        false
    }
}
