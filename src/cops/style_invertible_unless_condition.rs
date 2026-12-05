//! `Style/InvertibleUnlessCondition`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_if`, which only looks at
//! `unless` nodes (Prism's `UnlessNode`, modifier or keyword form). The
//! condition is invertible when, in Parser terms, it is:
//!
//! * a `begin` with exactly one child that is invertible: a Prism
//!   `ParenthesesNode` whose body holds one statement (`()` and `(a; b)` are
//!   not);
//! * a `send` (a Prism `CallNode` without a literal block and without `&.`)
//!   that is `!` (`!x`, `not x`, `x.!`) or a symbol key of `InverseMethods`,
//!   unless it is an inheritance check: `<` whose first argument is a Parser
//!   `const` whose name is not all upper case. Parser lexes a name starting
//!   with a non-ASCII letter (`Ägypten`, `Foo::Ägypten`) as a method call, so
//!   such a "constant" is no `const` there. `x.<` (no argument) raises
//!   `NoMethodError` upstream (`nil.const_type?`): reproduced as a cop error;
//! * an `and`/`or` both of whose operands are invertible.
//!
//! The correction is built with the same corrector calls upstream makes
//! (replacements, removals and `wrap` of an `and` inside an `or`). A
//! selector-less send (`x.()`, with `call` configured) makes upstream's
//! `corrector.replace(nil, ...)` raise `TypeError`: reproduced as a cop
//! error with no offense.
//!
//! A Symbol `InverseMethods` value (the default config's are all Symbols)
//! makes upstream's `corrector.replace(selector, :sym)` a Symbol replacement
//! ([`Corrector::replace_symbol`]): under rubocop-md,
//! `Markdown::Document#corrected_source` calls `gsub!` on it, and the runner
//! ends the run (exit 2) at the first such Markdown file, as upstream does
//! (with `--no-parallel`; in parallel, upstream's workers may already have
//! corrected other files when the run ends).
//!
//! Verified: offenses and corrections (`-a`/`-A`) match upstream on the spec
//! corpus, the repos, the rubocop spec suite, every `InverseMethods` shape
//! and adversarial inputs (see `notes`).

use crate::config::value::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/InvertibleUnlessCondition";

pub const COP: super::Cop = super::Cop {
    native: Some(&InvertibleUnlessCondition),
    status: super::Status::Verified,
    notes: "zero diffs (offenses + corrections, -a/-A): spec corpus, 5 repos src/default, rubocop spec suite, Markdown (rubocop-md); InverseMethods with symbol/string keys and values, `:it` key (Ruby 3.3/3.4), parser_whitequark, Safe/SafeAutoCorrect, Ruby 2.7/3.3/3.4, adversarial inputs (CRLF, Latin-1, Shift_JIS, heredoc args, `&.`, numblock/itblock, `in ... unless` guards). `x.<` and selector-less sends (`x.()`) crash upstream: same cop errors. A Symbol `InverseMethods` value is a Symbol replacement: with rubocop-md, correcting a Markdown file with one aborts the run (`gsub!` on a Symbol), as upstream. Non-symbol/string values and `:it` where `it` is a send go to the bridge",
};

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// The native-cop hook ([`super::NativeCop`]).
pub struct InvertibleUnlessCondition;

impl super::NativeCop for InvertibleUnlessCondition {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(hash) = cop_config.get("InverseMethods").and_then(Value::as_hash) else {
            return Err("unsupported InverseMethods".into());
        };
        let mut inverse = HashMap::new();
        let mut symbol = HashSet::new();
        for (k, v) in hash.iter() {
            // Only a symbol key can equal `node.method_name`.
            let Value::Sym(name) = k else {
                continue;
            };
            let value = match v {
                Value::Sym(s) => {
                    symbol.insert(name.as_bytes().to_vec());
                    s.clone()
                }
                Value::Str(s) => s.clone(),
                _ => return Err(format!("unsupported InverseMethods value {}", v.inspect())),
            };
            inverse.insert(name.as_bytes().to_vec(), value);
        }
        // Where a parameterless block's `it` is Parser `(send nil :it)` (the
        // Parser gem, or Prism below Ruby 3.4), an `:it` entry would make it
        // invertible; that shape is not modelled natively, so the bridge
        // runs such a configuration.
        if inverse.contains_key(&b"it"[..])
            && (config.parser_engine() == "parser_whitequark" || config.target_ruby_version() < 3.4)
        {
            return Err("InverseMethods with :it (implicit it as a send)".into());
        }
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            inverse,
            symbol,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            pre33: config.target_ruby_version() < 3.3,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `cop_config['InverseMethods']`, by symbol key, values as `to_s`.
    inverse: HashMap<Vec<u8>, String>,
    /// The keys whose value is a Symbol, not a String.
    symbol: HashSet<Vec<u8>>,
    safe: bool,
    /// Parser `@parser.version < 33` (static-regexp rule).
    pre33: bool,
    /// `ParserEngine: parser_whitequark` (non-ASCII constant names).
    whitequark: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            src: &file.source.raw,
            buffer: std::cell::OnceCell::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A Parser condition shape this cop distinguishes.
enum Cond<'pr> {
    /// `begin` with exactly one child.
    Begin(Node<'pr>),
    /// `begin` with zero or several children.
    OtherBegin,
    Send(CallNode<'pr>),
    /// `and`/`or`: whether it is `or`, lhs, rhs, the operator's range.
    Logical(bool, Node<'pr>, Node<'pr>, (usize, usize)),
    Other,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn classify<'pr>(node: &Node<'pr>, pre33: bool, whitequark: bool) -> Cond<'pr> {
    if let Some(p) = node.as_parentheses_node() {
        return match p.body() {
            None => Cond::OtherBegin,
            Some(b) => match b.as_statements_node() {
                Some(s) => {
                    let body = s.body();
                    if body.len() == 1 {
                        Cond::Begin(body.iter().next().unwrap())
                    } else {
                        Cond::OtherBegin
                    }
                }
                None => Cond::Begin(b),
            },
        };
    }
    if let Some(c) = node.as_call_node() {
        if c.is_safe_navigation() || super::util::literal_block(&c).is_some() {
            return Cond::Other;
        }
        // The Parser gem lexes `- 1` as one numeric literal.
        if whitequark && super::util::signed_numeric(&c).is_some() {
            return Cond::Other;
        }
        // `=~` with a static regexp receiver is Parser's `match_with_lvasgn`,
        // not a `send`, whether or not it has named captures.
        if c.name().as_slice() == b"=~"
            && c.call_operator_loc().is_none()
            && c.receiver()
                .is_some_and(|r| super::style_string_methods::static_regexp(&r, pre33))
        {
            return Cond::Other;
        }
        return Cond::Send(c);
    }
    if let Some(a) = node.as_and_node() {
        let op = a.operator_loc();
        return Cond::Logical(
            false,
            a.left(),
            a.right(),
            (op.start() as usize, op.end() as usize),
        );
    }
    if let Some(o) = node.as_or_node() {
        let op = o.operator_loc();
        return Cond::Logical(
            true,
            o.left(),
            o.right(),
            (op.start() as usize, op.end() as usize),
        );
    }
    Cond::Other
}

fn is_and(node: &Node<'_>) -> bool {
    node.as_and_node().is_some()
}

/// Parser's arguments of a send: Prism's arguments and a `&blk`.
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

/// The name of a Parser `const` node, if `node` is one.
fn parser_const_name<'a>(node: &Node<'a>, whitequark: bool) -> Option<&'a [u8]> {
    let name = match node.as_constant_read_node() {
        Some(c) => c.name().as_slice(),
        None => node.as_constant_path_node()?.name()?.as_slice(),
    };
    // The Parser gem lexes a name starting with a non-ASCII letter as a
    // method call; Prism (`parser_prism`) keeps it a constant.
    (!whitequark || name.first().is_some_and(|b| b.is_ascii())).then_some(name)
}

/// An upstream exception raised in `invertible?`: `(class, message)`.
struct Raise(&'static str, &'static str);

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    /// `Node#source` as Parser's buffer holds it (UTF-8, CRLF as LF).
    fn source(&self, (begin, end): (usize, usize)) -> String {
        let bytes = match self.buffer.get_or_init(|| self.file.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        };
        String::from_utf8_lossy(&bytes).into_owned()
    }

    fn invertible(&self, node: &Node<'_>) -> Result<bool, Raise> {
        Ok(match classify(node, self.cfg.pre33, self.cfg.whitequark) {
            Cond::Begin(child) => self.invertible(&child)?,
            Cond::OtherBegin | Cond::Other => false,
            Cond::Send(call) => {
                if self.inheritance_check(&call)? {
                    return Ok(false);
                }
                let name = call.name().as_slice();
                name == b"!" || self.cfg.inverse.contains_key(name)
            }
            Cond::Logical(_, lhs, rhs, _) => self.invertible(&lhs)? && self.invertible(&rhs)?,
        })
    }

    fn inheritance_check(&self, call: &CallNode<'_>) -> Result<bool, Raise> {
        if call.name().as_slice() != b"<" {
            return Ok(false);
        }
        let Some(arg) = parser_args(call).into_iter().next() else {
            return Err(Raise(
                "NoMethodError",
                "undefined method `const_type?' for nil",
            ));
        };
        let Some(name) = parser_const_name(&arg, self.cfg.whitequark) else {
            return Ok(false);
        };
        let name = String::from_utf8_lossy(name);
        Ok(name.to_uppercase() != name)
    }

    fn preferred(&self, node: &Node<'_>) -> String {
        match classify(node, self.cfg.pre33, self.cfg.whitequark) {
            Cond::Begin(child) => format!("({})", self.preferred(&child)),
            Cond::Send(call) => self.preferred_send(&call),
            Cond::Logical(is_or, lhs, rhs, op) => {
                let pl = self.preferred_operand(is_or, &lhs);
                let pr = self.preferred_operand(is_or, &rhs);
                format!("{pl} {} {pr}", self.inverse_operator(op))
            }
            Cond::OtherBegin | Cond::Other => String::new(),
        }
    }

    fn inverse_operator(&self, op: (usize, usize)) -> &'static str {
        match &self.src[op.0..op.1] {
            b"&&" => "||",
            b"||" => "&&",
            b"and" => "or",
            _ => "and",
        }
    }

    fn preferred_operand(&self, is_or: bool, operand: &Node<'_>) -> String {
        let p = self.preferred(operand);
        if is_or && is_and(operand) {
            format!("({p})")
        } else {
            p
        }
    }

    fn preferred_send(&self, call: &CallNode<'_>) -> String {
        let receiver = call.receiver().map(|r| self.source(range(&r)));
        let name = call.name().as_slice();
        if name == b"!" {
            return receiver.unwrap_or_default();
        }
        let dotted = receiver.as_ref().map_or(String::new(), |r| format!("{r}."));
        let inverse = &self.cfg.inverse[name];
        let args = parser_args(call);
        if args.is_empty() {
            return format!("{dotted}{inverse}");
        }
        let list = args
            .iter()
            .map(|a| self.source(range(a)))
            .collect::<Vec<_>>()
            .join(", ");
        if OPERATOR_METHODS.contains(&name) {
            return format!("{} {inverse} {list}", receiver.unwrap_or_default());
        }
        let parenthesized = call.opening_loc().is_some_and(|o| o.as_slice() == b"(");
        if parenthesized {
            return format!("{dotted}{inverse}({list})");
        }
        format!("{dotted}{inverse} {list}")
    }

    /// Upstream's `autocorrect`; `Err` where `corrector.replace(nil, ...)`
    /// raises.
    fn autocorrect(&self, c: &mut Corrector, node: &Node<'_>) -> Result<(), ()> {
        match classify(node, self.cfg.pre33, self.cfg.whitequark) {
            Cond::Begin(child) => self.autocorrect(c, &child),
            Cond::Send(call) => {
                let Some(sel) = call.message_loc() else {
                    return Err(());
                };
                let (b, e) = (sel.start() as usize, sel.end() as usize);
                let name = call.name().as_slice();
                if name == b"!" {
                    c.remove(b, e).map_err(|_| ())
                } else {
                    let inverse = self.cfg.inverse[name].as_bytes().to_vec();
                    if self.cfg.symbol.contains(name) {
                        c.replace_symbol(b, e, inverse).map_err(|_| ())
                    } else {
                        c.replace(b, e, inverse).map_err(|_| ())
                    }
                }
            }
            Cond::Logical(is_or, lhs, rhs, op) => {
                c.replace(op.0, op.1, self.inverse_operator(op))
                    .map_err(|_| ())?;
                for operand in [lhs, rhs] {
                    self.autocorrect(c, &operand)?;
                    if is_or && is_and(&operand) {
                        let (b, e) = range(&operand);
                        c.wrap(b, e, "(", ")").map_err(|_| ())?;
                    }
                }
                Ok(())
            }
            Cond::OtherBegin | Cond::Other => Ok(()),
        }
    }

    fn cop_error(&self, at: usize, class: &str, message: &str) {
        let (line, column) = self.file.source.line_index().line_col(at);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: class.into(),
            message: message.into(),
        });
    }

    fn on_unless(&mut self, node: &ruby_prism::UnlessNode<'_>) {
        let condition = node.predicate();
        let (nb, ne) = range(&node.as_node());
        match self.invertible(&condition) {
            Ok(true) => {}
            Ok(false) => return,
            Err(Raise(class, message)) => {
                self.cop_error(nb, class, message);
                return;
            }
        }
        let message = format!(
            "Prefer `if {}` over `unless {}`.",
            self.preferred(&condition),
            self.source(range(&condition))
        );
        let kw = node.unless_keyword_loc();
        let mut c = Corrector::new(self.src.len());
        let built = c
            .replace(kw.start() as usize, kw.end() as usize, "if")
            .map_err(|_| ())
            .and_then(|_| self.autocorrect(&mut c, &condition));
        if built.is_err() {
            // `corrector.replace(nil, ...)`: the corrector block runs only on
            // enabled lines, and the offense is lost with the exception.
            if self.file.enabled_lines(COP_NAME, nb, ne) {
                self.cop_error(
                    nb,
                    "TypeError",
                    "Expected a Parser::Source::Range, Comment or RuboCop::AST::Node, got NilClass",
                );
                return;
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: nb,
            end: ne,
            correctable: true,
            corrector: built.is_ok().then_some(c),
            correction_safe: self.cfg.safe,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.on_unless(node);
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        // A guard is Parser's `unless_guard`, not an `if` node.
        let pattern = node.pattern();
        if let Some(guard) = pattern.as_unless_node() {
            ruby_prism::visit_unless_node(self, &guard);
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}
