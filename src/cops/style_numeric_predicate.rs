//! `Style/NumericPredicate`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) on every Parser
//! `send` named `==`, `>`, `<`, `positive?`, `negative?` or `zero?`, and
//! matches `(send [$(...) !gvar_type?] ${:== :> :<} (int 0))` and its yoda
//! form (`predicate` style) or `(send $(...) ${:zero? :positive? :negative?})`
//! (`comparison` style). How Parser's shapes map onto Prism's here:
//!
//! * A Parser `send` is a `CallNode` without `&.` (that is a `csend`). A
//!   call with a literal block is the `send_node` of a `block` node: the
//!   offense and the replaced range are the send part
//!   ([`send_range`]), the block's parent is the call's Parser parent, and
//!   the `block` (not the `send`) is the ancestor of the block's body. As a
//!   receiver or operand, though, the whole `CallNode` is the Parser `block`
//!   (its source includes the block, and it is not a `send`).
//! * Parser's arguments are Prism's arguments plus the block-pass
//!   (`BlockArgumentNode`, Prism's `block`).
//! * `(int 0)` is an `IntegerNode` of value 0 (`0`, `-0`, `0x0`, ...), or
//!   `- 0`/`+ 0` (a sign, whitespace, a literal), which Prism parses as a
//!   `-@`/`+@` call and parser_whitequark as one literal
//!   ([`signed_numeric`]); such a call is no Parser `send` either there.
//!   parser_whitequark also folds the sign below postfix calls (`- 1.abs`
//!   is `(send (int -1) :abs)`, `signed_numeric_operand`): that operand is
//!   the Parser `send`. parser_prism keeps the `-@` send.
//! * `gvar` is `GlobalVariableReadNode` (`$1` and `$&` are `nth_ref` and
//!   `back_ref`, Prism's numbered and back reference reads).
//! * `(begin ...)` around the `&` of `bitwise_predicate_candidate?` is a
//!   `ParenthesesNode` with exactly one statement.
//! * Ancestors (`each_ancestor(:send, :any_block)` for `AllowedMethods`,
//!   `each_ancestor(:send)` for `ignored_node?`) are tracked on a stack:
//!   a call is a `send` ancestor of its receiver and arguments (a `csend`
//!   is not), its literal block an `any_block` ancestor of everything in it
//!   (named after the call), `super`/`zsuper` with a literal block a block
//!   named `super`, and `-> {}` a block named `lambda`. Prism's
//!   `Call*WriteNode`/`Index*WriteNode` hold Parser's `(send recv :name)`
//!   / `(send recv :[] args)` (an `op_asgn` child, so the value is outside
//!   it), `CallTargetNode`/`IndexTargetNode` a `(send recv :name=)` /
//!   `(send recv :[]= args)`, and `MatchWriteNode`'s `=~` call is Parser's
//!   `match_with_lvasgn`, not a `send`.
//! * `comparison_requires_parentheses?` asks for the Parser parent: a
//!   `send`/`csend` when the node is a `CallNode`'s receiver or one of its
//!   arguments (not inside a `&` block-pass, a hash pair, a splat...).
//! * `node.source` is the CRLF-normalized source (`SourceFile::text`).
//! * The corrector block runs only for an offense on enabled lines; it
//!   skips the correction (the offense is then not correctable) inside a
//!   `send` it already corrected, and marks the node as corrected
//!   otherwise (`ignore_node`).

use super::mixins::allowed_methods::AllowedMethods;
use super::util::{
    literal_block, operator_method, send_range, signed_numeric, signed_numeric_operand,
};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/NumericPredicate";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumericPredicate),
    notes: "0 diffs on the spec corpus, 10 real-world trees (own and default config), both EnforcedStyles, AllowedMethods/AllowedPatterns, Style/BitwisePredicate on/off, TargetRubyVersion 2.2/2.4, adversarial inputs (yoda, `- 0`, gvars, blocks, csend, super/lambda ancestors, op-assign, directives, CRLF); autocorrect -a/-A 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NumericPredicate;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Predicate,
    Comparison,
}

pub struct Config {
    style: Style,
    allowed: AllowedMethods,
    /// `target_ruby_version >= 2.3` (`replacement_supported?`).
    ruby23: bool,
    /// `config.for_cop('Style/BitwisePredicate').fetch('Enabled')` and
    /// `BitwisePredicate.support_target_ruby_version?` (2.5+).
    bitwise: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for NumericPredicate {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for anything else.
        let style = match cop_config.str("EnforcedStyle") {
            Some("predicate") => Style::Predicate,
            Some("comparison") => Style::Comparison,
            other => return Err(format!("EnforcedStyle {other:?}")),
        };
        let supported = cop_config.strings("SupportedStyles");
        let name = match style {
            Style::Predicate => "predicate",
            Style::Comparison => "comparison",
        };
        if !supported.iter().any(|s| s == name) {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        let allowed = AllowedMethods::from_config(cop_config)?;
        let ruby = config.target_ruby_version();
        let bitwise_cfg = config.for_cop_owned("Style/BitwisePredicate");
        let Some(enabled) = bitwise_cfg.get("Enabled") else {
            // `fetch` raises.
            return Err("Style/BitwisePredicate has no Enabled".into());
        };
        Ok(Box::new(Config {
            style,
            allowed,
            ruby23: ruby >= 2.3,
            bitwise: enabled.truthy() && ruby >= 2.5,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enabled = |b: usize, e: usize| file.enabled_lines(COP_NAME, b, e);
        let mut v = Checker {
            enabled: Some(&enabled),
            source: file.source,
            cfg: self,
            anc: vec![],
            next: Rel::None,
            cur: Rel::None,
            ignored: HashSet::new(),
            locations: HashSet::new(),
            offenses: vec![],
        };
        // Only `on_send` adds offenses, for a non-`&.` call that `check`
        // matches (pure, configuration only): a file without one has none,
        // and the ancestor walk is skipped.
        let candidate = file.nodes().calls().any(|(_, call)| {
            !call.is_safe_navigation()
                && matches!(
                    call.name().as_slice(),
                    b"==" | b">" | b"<" | b"positive?" | b"negative?" | b"zero?"
                )
                && v.check(&call).is_some()
        });
        if candidate {
            v.visit(&file.parse.node());
        }
        v.offenses
    }
}

/// How the node being visited hangs off its Parser parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rel {
    /// Anything but a `send`/`csend`.
    None,
    /// The receiver of a `send`/`csend`.
    Receiver,
    /// An argument of a `send`/`csend`; `operator`: the parent is an
    /// operator method other than `[]`/`[]=`.
    Arg { operator: bool },
}

/// A Parser `send` or `any_block` ancestor.
struct Anc<'pr> {
    name: &'pr [u8],
    /// Seen by `each_ancestor(:send, :any_block)` (a `csend` is not).
    allowed: bool,
    /// The `send`'s identity, for `ignored_node?` (`None`: not a `send`).
    send_id: Option<(usize, usize)>,
}

struct Checker<'a, 'pr> {
    /// `enabled_lines?` (`None` in unit tests: every line).
    enabled: Option<&'a dyn Fn(usize, usize) -> bool>,
    source: &'a crate::source::SourceFile,
    cfg: &'a Config,
    anc: Vec<Anc<'pr>>,
    /// The relation the next visited node gets.
    next: Rel,
    /// The relation of the node just entered.
    cur: Rel,
    /// `ignored_nodes`.
    ignored: HashSet<(usize, usize)>,
    /// `current_offense_locations`.
    locations: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn id(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `(int 0)`; `wq` (parser_whitequark) folds a spaced sign into it.
fn int_zero(node: &Node<'_>, wq: bool) -> bool {
    if let Some(i) = node.as_integer_node() {
        let value = i.value();
        let (_, digits) = value.to_u32_digits();
        return digits.iter().all(|&d| d == 0);
    }
    wq && node
        .as_call_node()
        .and_then(|c| signed_numeric(&c))
        .is_some_and(|n| n.as_integer_node().is_some() && int_zero(&n, wq))
}

fn gvar(node: &Node<'_>) -> bool {
    node.as_global_variable_read_node().is_some()
}

/// A Parser `send` (not `csend`, `block`, or a signed literal). Under
/// parser_whitequark (`wq`) a sign folded below postfix calls stands for
/// its operand.
fn parser_send<'pr>(node: &Node<'pr>, wq: bool) -> Option<CallNode<'pr>> {
    let mut c = node.as_call_node()?;
    if wq && let Some((operand, _)) = signed_numeric_operand(&c) {
        c = operand.as_call_node()?;
    }
    (!c.is_safe_navigation() && literal_block(&c).is_none()).then_some(c)
}

/// Parser's arguments: Prism's, then the block-pass.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call
        .block()
        .filter(|b| b.as_block_argument_node().is_some())
    {
        args.push(b);
    }
    args
}

/// `(send _ :& _)`.
fn bitwise_and(node: &Node<'_>, wq: bool) -> bool {
    parser_send(node, wq).is_some_and(|c| c.name().as_slice() == b"&" && parser_args(&c).len() == 1)
}

/// `{(begin (send _ :& _)) (send _ :& _)}`.
fn bitwise_receiver(node: &Node<'_>, wq: bool) -> bool {
    if bitwise_and(node, wq) {
        return true;
    }
    let Some(p) = node.as_parentheses_node() else {
        return false;
    };
    match p.body() {
        Some(b) => match b.as_statements_node() {
            Some(s) => {
                let body: Vec<Node<'_>> = s.body().iter().collect();
                body.len() == 1 && bitwise_and(&body[0], wq)
            }
            None => bitwise_and(&b, wq),
        },
        None => false,
    }
}

/// `bitwise_predicate_candidate?`.
fn bitwise_predicate_candidate(call: &CallNode<'_>, wq: bool) -> bool {
    if !call.receiver().is_some_and(|r| bitwise_receiver(&r, wq)) {
        return false;
    }
    let args = parser_args(call);
    match call.name().as_slice() {
        b"positive?" | b"zero?" => args.is_empty(),
        b">" | b"==" => args.len() == 1 && int_zero(&args[0], wq),
        _ => false,
    }
}

/// `require_parentheses?`: `send_type? && operator_method? && !parenthesized?`.
fn require_parentheses(node: &Node<'_>, wq: bool) -> bool {
    parser_send(node, wq).is_some_and(|c| {
        operator_method(c.name().as_slice())
            && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
    })
}

impl<'pr> Checker<'_, 'pr> {
    /// `check`: the numeric node and the operator (after `invert`).
    fn check(&self, call: &CallNode<'pr>) -> Option<(Node<'pr>, &'static [u8])> {
        let recv = call.receiver()?;
        let mut args = parser_args(call);
        let name = call.name().as_slice();
        let (numeric, op): (Node<'pr>, &'static [u8]) = match self.cfg.style {
            Style::Predicate => {
                let op: &'static [u8] = match name {
                    b"==" => b"==",
                    b">" => b">",
                    b"<" => b"<",
                    _ => return None,
                };
                if args.len() != 1 {
                    return None;
                }
                let wq = self.cfg.whitequark;
                if !gvar(&recv) && int_zero(&args[0], wq) {
                    (recv, op)
                } else if int_zero(&recv, wq) && !gvar(&args[0]) {
                    let inverted: &'static [u8] = match op {
                        b">" => b"<",
                        b"<" => b">",
                        _ => op,
                    };
                    (args.swap_remove(0), inverted)
                } else {
                    return None;
                }
            }
            Style::Comparison => {
                let op: &'static [u8] = match name {
                    b"zero?" => b"zero?",
                    b"positive?" => b"positive?",
                    b"negative?" => b"negative?",
                    _ => return None,
                };
                if !args.is_empty() {
                    return None;
                }
                (recv, op)
            }
        };
        // `replacement_supported?`.
        if matches!(op, b">" | b"<") && !self.cfg.ruby23 {
            return None;
        }
        Some((numeric, op))
    }

    fn text(&self, node: &Node<'_>) -> String {
        let (b, e) = id(node);
        self.source.exact_text(b, e)
    }

    fn replacement(&self, call: &CallNode<'_>, rel: Rel, numeric: &Node<'_>, op: &[u8]) -> String {
        let src = self.text(numeric);
        match self.cfg.style {
            Style::Predicate => {
                let pred = match op {
                    b"==" => "zero?",
                    b">" => "positive?",
                    _ => "negative?",
                };
                if require_parentheses(numeric, self.cfg.whitequark) {
                    format!("({src}).{pred}")
                } else {
                    format!("{src}.{pred}")
                }
            }
            Style::Comparison => {
                let cmp = match op {
                    b"zero?" => "==",
                    b"positive?" => ">",
                    _ => "<",
                };
                // `comparison_requires_parentheses?`: a call with a literal
                // block has the `block` as its parent.
                let parens = literal_block(call).is_none()
                    && match rel {
                        Rel::None => false,
                        Rel::Receiver => true,
                        Rel::Arg { operator } => operator,
                    };
                if parens {
                    format!("({src} {cmp} 0)")
                } else {
                    format!("{src} {cmp} 0")
                }
            }
        }
    }

    fn allowed(&self, name: &[u8]) -> bool {
        // Method names are UTF-8 in Ruby source here; a non-UTF-8 name
        // matches nothing a YAML string could hold.
        std::str::from_utf8(name).is_ok_and(|n| self.cfg.allowed.allowed(n))
    }

    fn on_send(&mut self, call: &CallNode<'pr>, rel: Rel) {
        let name = call.name().as_slice();
        if !matches!(
            name,
            b"==" | b">" | b"<" | b"positive?" | b"negative?" | b"zero?"
        ) {
            return;
        }
        let Some((numeric, op)) = self.check(call) else {
            return;
        };
        if self.cfg.bitwise && bitwise_predicate_candidate(call, self.cfg.whitequark) {
            return;
        }
        if self.allowed(name) || self.anc.iter().any(|a| a.allowed && self.allowed(a.name)) {
            return;
        }
        let (begin, end) = send_range(call);
        if !self.locations.insert((begin, end)) {
            return;
        }
        let replacement = self.replacement(call, rel, &numeric, op);
        let current = self.source.exact_text(begin, end);
        let message = format!("Use `{replacement}` instead of `{current}`.");
        let message_state = self.source.formatted_state(&message);
        let enabled = self.enabled.is_none_or(|f| f(begin, end));
        let mut edits = None;
        if enabled {
            let inside = self
                .anc
                .iter()
                .any(|a| a.send_id.is_some_and(|i| self.ignored.contains(&i)));
            if !inside {
                edits = Some(vec![Edit {
                    begin,
                    end,
                    replacement: self.source.text_bytes(&replacement),
                    replacement_json: None,
                }]);
                self.ignored.insert(id(&call.as_node()));
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            message_state,
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Default::default()
        });
    }

    fn visit_rel(&mut self, node: &Node<'pr>, rel: Rel) {
        self.next = rel;
        self.visit(node);
        self.next = Rel::None;
    }

    /// Visits a `send`'s receiver and arguments under its ancestor entry.
    fn visit_send_parts(
        &mut self,
        anc: Anc<'pr>,
        receiver: Option<Node<'pr>>,
        args: Option<ruby_prism::ArgumentsNode<'pr>>,
        block_arg: Option<Node<'pr>>,
    ) {
        let name = anc.name;
        let operator = operator_method(name) && name != b"[]" && name != b"[]=";
        self.anc.push(anc);
        if let Some(r) = receiver {
            self.visit_rel(&r, Rel::Receiver);
        }
        if let Some(a) = args {
            for arg in a.arguments().iter() {
                self.visit_rel(&arg, Rel::Arg { operator });
            }
        }
        if let Some(b) = block_arg {
            self.visit_rel(&b, Rel::None);
        }
        self.anc.pop();
    }

    fn with_block(&mut self, name: &'pr [u8], f: impl FnOnce(&mut Self)) {
        self.anc.push(Anc {
            name,
            allowed: true,
            send_id: None,
        });
        f(self);
        self.anc.pop();
    }
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, _node: Node<'pr>) {
        self.cur = std::mem::replace(&mut self.next, Rel::None);
    }

    fn visit_leaf_node_enter(&mut self, _node: Node<'pr>) {
        self.cur = std::mem::replace(&mut self.next, Rel::None);
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let rel = self.cur;
        if self.cfg.whitequark && signed_numeric(node).is_some() {
            // Parser's numeric literal.
            return;
        }
        let csend = node.is_safe_navigation();
        if !csend {
            self.on_send(node, rel);
        }
        let name = node.name().as_slice();
        let block = literal_block(node);
        let block_arg = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some());
        let anc = Anc {
            name,
            // A `csend` is no `send` ancestor, but its block still is.
            allowed: !csend || block.is_some(),
            send_id: (!csend).then(|| id(&node.as_node())),
        };
        self.visit_send_parts(anc, node.receiver(), node.arguments(), block_arg);
        if let Some(b) = block {
            self.with_block(name, |s| s.visit_rel(&b.as_node(), Rel::None));
        }
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        if node.block().is_some_and(|b| b.as_block_node().is_some()) {
            self.with_block(b"super", |s| ruby_prism::visit_super_node(s, node));
        } else {
            ruby_prism::visit_super_node(self, node);
        }
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        if node.block().is_some() {
            self.with_block(b"super", |s| {
                ruby_prism::visit_forwarding_super_node(s, node)
            });
        } else {
            ruby_prism::visit_forwarding_super_node(self, node);
        }
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.with_block(b"lambda", |s| ruby_prism::visit_lambda_node(s, node));
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: its `=~` call is no `send`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit_rel(&r, Rel::None);
        }
        if let Some(a) = call.arguments() {
            for arg in a.arguments().iter() {
                self.visit_rel(&arg, Rel::None);
            }
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        let anc = Anc {
            name: node.read_name().as_slice(),
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        self.visit_send_parts(anc, node.receiver(), None, None);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        let anc = Anc {
            name: node.read_name().as_slice(),
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        self.visit_send_parts(anc, node.receiver(), None, None);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        let anc = Anc {
            name: node.read_name().as_slice(),
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        self.visit_send_parts(anc, node.receiver(), None, None);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        let anc = Anc {
            name: b"[]",
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        let block = node.block().map(|b| b.as_node());
        self.visit_send_parts(anc, node.receiver(), node.arguments(), block);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        let anc = Anc {
            name: b"[]",
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        let block = node.block().map(|b| b.as_node());
        self.visit_send_parts(anc, node.receiver(), node.arguments(), block);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        let anc = Anc {
            name: b"[]",
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        let block = node.block().map(|b| b.as_node());
        self.visit_send_parts(anc, node.receiver(), node.arguments(), block);
        self.visit_rel(&node.value(), Rel::None);
    }

    fn visit_index_target_node(&mut self, node: &ruby_prism::IndexTargetNode<'pr>) {
        let anc = Anc {
            name: b"[]=",
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        let block = node.block().map(|b| b.as_node());
        self.visit_send_parts(anc, Some(node.receiver()), node.arguments(), block);
    }

    fn visit_call_target_node(&mut self, node: &ruby_prism::CallTargetNode<'pr>) {
        let anc = Anc {
            name: node.name().as_slice(),
            allowed: !node.is_safe_navigation(),
            send_id: None,
        };
        self.visit_send_parts(anc, Some(node.receiver()), None, None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::SourceFile;

    fn cfg(style: Style, allowed: &[&str], patterns: &[&str]) -> Config {
        use crate::config::Value;
        let mut params = crate::config::value::Hash::default();
        let arr = |v: &[&str]| Value::array(v.iter().map(|s| Value::str(*s)).collect());
        params.insert(Value::str("AllowedMethods"), arr(allowed));
        params.insert(Value::str("AllowedPatterns"), arr(patterns));
        let cc = crate::config::CopConfig {
            name: COP_NAME.into(),
            params,
        };
        Config {
            style,
            allowed: AllowedMethods::from_config(&cc).unwrap(),
            ruby23: true,
            bitwise: true,
            whitequark: false,
        }
    }

    /// (offense source, message, corrected source or None) per offense.
    fn run(src: &str, cfg: &Config) -> Vec<(String, String, Option<String>)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut v = Checker {
            enabled: None,
            source: &file,
            cfg,
            anc: vec![],
            next: Rel::None,
            cur: Rel::None,
            ignored: HashSet::new(),
            locations: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&result.node());
        let mut offs = v.offenses;
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let corrected = o.correctable.then(|| {
                    let mut out = src.as_bytes().to_vec();
                    for e in o.edits.iter().rev() {
                        out.splice(e.begin..e.end, e.replacement.iter().copied());
                    }
                    String::from_utf8(out).unwrap()
                });
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    corrected,
                )
            })
            .collect()
    }

    #[test]
    fn spaced_signs_fold_only_under_whitequark() {
        let prism = cfg(Style::Predicate, &[], &[]);
        let wq = Config {
            whitequark: true,
            ..cfg(Style::Predicate, &[], &[])
        };
        assert_eq!(run("x == - 0", &wq)[0].2.as_deref(), Some("x.zero?"));
        assert_eq!(run("x > + 0", &wq)[0].2.as_deref(), Some("x.positive?"));
        assert!(run("x == - 0", &prism).is_empty());
        assert_eq!(
            run("- 1.abs > 0", &wq)[0].2.as_deref(),
            Some("- 1.abs.positive?")
        );
        assert_eq!(
            run("- 1.abs > 0", &prism)[0].2.as_deref(),
            Some("(- 1.abs).positive?")
        );
    }

    #[test]
    fn predicate_style() {
        let c = cfg(Style::Predicate, &[], &[]);
        let r = run("-foo == 0\n0 > a - 1\n$x == 0\nx != 0\nx&.==(0)\n", &c);
        assert_eq!(r.len(), 2);
        assert_eq!(r[0].1, "Use `(-foo).zero?` instead of `-foo == 0`.");
        assert_eq!(r[1].1, "Use `(a - 1).negative?` instead of `0 > a - 1`.");
        assert!(run("a & b == 0\n(a & b) > 0\n", &c).is_empty());
        assert_eq!(run("(a & b) < 0\n", &c).len(), 1);
        let r = run("foo.count { |x| x < 0 } < 0\n", &c);
        assert_eq!(r.len(), 2);
        assert_eq!(
            r[0].2.as_deref(),
            Some("foo.count { |x| x < 0 }.negative?\n")
        );
        assert_eq!(r[1].2, None);
    }

    #[test]
    fn comparison_style() {
        let c = cfg(Style::Comparison, &[], &[]);
        let r = run(
            "!n.zero?\nfoo == n.zero?\nn.positive?.to_s\nfoo[n.zero?]\nf(n.zero?)\n",
            &c,
        );
        let msgs: Vec<&str> = r.iter().map(|x| x.1.as_str()).collect();
        assert_eq!(
            msgs,
            [
                "Use `(n == 0)` instead of `n.zero?`.",
                "Use `(n == 0)` instead of `n.zero?`.",
                "Use `(n > 0)` instead of `n.positive?`.",
                "Use `n == 0` instead of `n.zero?`.",
                "Use `n == 0` instead of `n.zero?`.",
            ]
        );
    }

    #[test]
    fn allowed() {
        let c = cfg(Style::Predicate, &["where"], &["order"]);
        assert!(run("where(x > 0)\nfoo.order { _1 > 0 }\nwhere { x > 0 }\n", &c).is_empty());
        assert_eq!(run("a&.where(x > 0)\nexclude { x > 0 }\n", &c).len(), 2);
        assert!(run("a&.where(x > 0) { }\n", &c).is_empty());
    }
}
