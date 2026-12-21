//! `Lint/FloatComparison`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags a Parser `send`/`csend` of `==`, `!=`,
//! `eql?` or `equal?` with exactly one argument when neither side is a
//! "safe literal" (a zero numeric or `nil`, possibly parenthesized) and
//! either side is "float-like" (`float?`); and, in a `case` (not
//! `case ... in`), every `when` condition that is float-like and not a safe
//! literal. It never corrects. Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode (`csend` when it uses `&.`). A call
//!   with a literal block is a Parser `block` wrapping the send: `on_send`
//!   still sees the send (range: `util::send_range`), but as an operand it
//!   is a `block`, which is never float-like. `float?` only looks into
//!   `send`, so a `csend` operand is never float-like either.
//! * Parser's arguments include a block-pass (`&blk` is Prism's
//!   BlockArgumentNode in `block`): `util::parser_args`.
//! * `begin` = ParenthesesNode; its first child is the first statement of
//!   the body (none for `()`).
//! * `float` = FloatNode; `int` = IntegerNode, and SourceLineNode
//!   (`__LINE__` is `(int N)` with source `__LINE__`); `rational` =
//!   RationalNode, `complex` = ImaginaryNode (zero when its numeric is);
//!   `nil` = NilNode.
//! * Under parser_whitequark, `- 1.0` (a sign, then whitespace, then a
//!   numeric literal) is one Parser literal (`util::signed_numeric`), and
//!   the sign binds to the literal before any postfix call: `- 1.0.abs` is
//!   `(send (float -1.0) :abs)` where Prism has `-@` around `1.0.abs`. Such
//!   a sign call is read by pushing the sign down its receiver spine to the
//!   literal (except over a binary `**`, which Parser keeps under the `-@`,
//!   as Prism does); the sends on that spine start at the sign. The
//!   literal's source then holds whitespace, so upstream's
//!   `Float(node.receiver.source)` (`angle`/`arg`/`phase`) and
//!   `Integer(precision.source)` (`ceil`/`floor`/`round`/`truncate`) raise
//!   `ArgumentError`, as `Integer('__LINE__')` does: reproduced as cop
//!   errors. parser_prism keeps the `-@` send, as Prism does.

use super::nodes::Kind;
use super::util::{offense, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, CaseNode, Node};
use std::collections::HashMap;

pub const COP_NAME: &str = "Lint/FloatComparison";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FloatComparison),
    notes: "0 diffs: spec corpus, 5 repos own+default config, whitequark/prism \
            sign-folding and `Float()`/`Integer()` ArgumentError stress cases. No options.",
};

const MSG_EQUALITY: &str = "Avoid equality comparisons of floats as they are unreliable.";
const MSG_INEQUALITY: &str = "Avoid inequality comparisons of floats as they are unreliable.";
const MSG_CASE: &str = "Avoid float literal comparisons in case statements as they are unreliable.";

const EQUALITY_METHODS: &[&[u8]] = &[b"==", b"!=", b"eql?", b"equal?"];
const FLOAT_RETURNING_METHODS: &[&[u8]] = &[b"to_f", b"Float", b"fdiv"];
// Upstream lists `@-`, which is no method name (unary minus is `-@`).
const FLOAT_INSTANCE_METHODS: &[&[u8]] = &[
    b"abs",
    b"magnitude",
    b"modulo",
    b"next_float",
    b"prev_float",
    b"quo",
];
const ARITHMETIC_OPERATORS: &[&[u8]] = &[b"+", b"-", b"*", b"/", b"%", b"**"];

pub struct FloatComparison;

pub struct Cfg;

impl super::NativeCop for FloatComparison {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: &file.source.raw,
            whitequark: file.config.parser_engine() == "parser_whitequark",
            folded: HashMap::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::CaseNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                w.visit_call_node(&n);
            } else if let Some(n) = node.as_case_node() {
                w.visit_case_node(&n);
            }
        }
        w.offenses
    }
}

/// A sign folded into a numeric literal: where the literal starts in
/// Parser, and whether it negates.
#[derive(Clone, Copy)]
struct Sign {
    start: usize,
    neg: bool,
}

/// A Parser node, as far as this cop looks at it.
enum V<'pr> {
    Float {
        value: f64,
        begin: usize,
        end: usize,
    },
    Int {
        positive: bool,
        zero: bool,
        /// `Integer(source)` raises (a folded sign, `__LINE__`).
        raises: bool,
        begin: usize,
        end: usize,
    },
    /// `rational`, `complex`.
    Numeric {
        zero: bool,
    },
    Nil,
    Begin(Option<Node<'pr>>),
    Send {
        call: CallNode<'pr>,
        sign: Option<Sign>,
    },
    Other,
}

/// An upstream `ArgumentError` from `Float()`/`Integer()`.
struct Raise(String);

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    whitequark: bool,
    /// The calls on a folded sign's receiver spine, by location.
    folded: HashMap<(usize, usize), Sign>,
    offenses: Vec<Offense>,
}

fn loc(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn int_zero(v: &ruby_prism::Integer<'_>) -> bool {
    v.to_u32_digits().1.iter().all(|&d| d == 0)
}

fn is_numeric_literal(node: &Node<'_>) -> bool {
    node.as_integer_node().is_some()
        || node.as_float_node().is_some()
        || node.as_rational_node().is_some()
        || node.as_imaginary_node().is_some()
}

/// A postfix call on the receiver spine below a sign (`.abs`, `[0]`).
fn spine_link<'pr>(node: &Node<'pr>) -> Option<(CallNode<'pr>, Node<'pr>)> {
    let c = node.as_call_node()?;
    let r = c.receiver()?;
    (r.location().start() == c.location().start()).then_some((c, r))
}

/// Ruby's `String#inspect` for the plain-ASCII sources that reach it.
fn inspect(bytes: &[u8]) -> String {
    let mut s = String::from("\"");
    for ch in String::from_utf8_lossy(bytes).chars() {
        match ch {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\t' => s.push_str("\\t"),
            '\r' => s.push_str("\\r"),
            '\x0c' => s.push_str("\\f"),
            '\x0b' => s.push_str("\\v"),
            '\x1b' => s.push_str("\\e"),
            c => s.push(c),
        }
    }
    s.push('"');
    s
}

impl<'pr> Walker<'_, '_> {
    /// A whitequark sign call (`- 1.0`, `- 1.0.abs`) and the receiver its
    /// sign folds into.
    fn fold(&self, call: &CallNode<'pr>) -> Option<(Sign, Node<'pr>)> {
        if !self.whitequark {
            return None;
        }
        let name = call.name();
        let neg = match name.as_slice() {
            b"-@" => true,
            b"+@" => false,
            _ => return None,
        };
        let r = call.receiver()?;
        let start = call.location().start();
        if call.call_operator_loc().is_some()
            || call.arguments().is_some()
            || call.block().is_some()
            || start >= r.location().start()
        {
            return None;
        }
        // Walk to the literal; the link right above it must not be a
        // binary `**` (Parser's `tUMINUS_NUM simple_numeric tPOW arg`).
        let mut node = r;
        let mut above: Option<CallNode<'pr>> = None;
        while !is_numeric_literal(&node) {
            let (c, next) = spine_link(&node)?;
            above = Some(c);
            node = next;
        }
        if above.is_some_and(|c| c.call_operator_loc().is_none() && c.name().as_slice() == b"**") {
            return None;
        }
        // `- -1.0` is `(send (float -1.0) :-@)`: a signed literal keeps the
        // outer sign as a send.
        if !node
            .location()
            .as_slice()
            .first()
            .is_some_and(u8::is_ascii_digit)
        {
            return None;
        }
        Some((
            Sign {
                start: start as usize,
                neg,
            },
            call.receiver()?,
        ))
    }

    fn view(&self, node: &Node<'pr>, sign: Option<Sign>) -> V<'pr> {
        let (begin, end) = loc(node);
        let begin = sign.map_or(begin, |s| s.start);
        let neg = sign.is_some_and(|s| s.neg);
        if let Some(f) = node.as_float_node() {
            let value = if neg { -f.value() } else { f.value() };
            return V::Float { value, begin, end };
        }
        if let Some(i) = node.as_integer_node() {
            let (n, _) = i.value().to_u32_digits();
            let zero = int_zero(&i.value());
            return V::Int {
                positive: !zero && n == neg,
                zero,
                raises: sign.is_some(),
                begin,
                end,
            };
        }
        if node.as_source_line_node().is_some() {
            return V::Int {
                positive: true,
                zero: false,
                raises: true,
                begin,
                end,
            };
        }
        if let Some(r) = node.as_rational_node() {
            return V::Numeric {
                zero: int_zero(&r.numerator()),
            };
        }
        if let Some(i) = node.as_imaginary_node() {
            let zero = match self.view(&i.numeric(), None) {
                V::Float { value, .. } => value == 0.0,
                V::Int { zero, .. } | V::Numeric { zero } => zero,
                _ => false,
            };
            return V::Numeric { zero };
        }
        if node.as_nil_node().is_some() {
            return V::Nil;
        }
        if let Some(p) = node.as_parentheses_node() {
            let first = p.body().and_then(|b| match b.as_statements_node() {
                Some(s) => s.body().iter().next(),
                None => Some(b),
            });
            return V::Begin(first);
        }
        if let Some(call) = node.as_call_node() {
            if let Some((s, r)) = sign.is_none().then(|| self.fold(&call)).flatten() {
                return self.view(&r, Some(s));
            }
            if call.block().is_some_and(|b| b.as_block_node().is_some())
                || call.is_safe_navigation()
            {
                return V::Other;
            }
            return V::Send { call, sign };
        }
        V::Other
    }

    fn opt_view(&self, node: Option<Node<'pr>>, sign: Option<Sign>) -> V<'pr> {
        node.map_or(V::Other, |n| self.view(&n, sign))
    }

    fn literal_safe(&self, v: &V<'pr>) -> bool {
        match v {
            V::Begin(first) => first
                .as_ref()
                .is_some_and(|n| self.literal_safe(&self.view(n, None))),
            V::Float { value, .. } => *value == 0.0,
            V::Int { zero, .. } | V::Numeric { zero } => *zero,
            V::Nil => true,
            _ => false,
        }
    }

    fn float(&self, v: &V<'pr>) -> Result<bool, Raise> {
        match v {
            V::Float { .. } => Ok(true),
            V::Send { call, sign } => self.float_send(call, *sign),
            V::Begin(Some(n)) => self.float(&self.view(n, None)),
            _ => Ok(false),
        }
    }

    fn float_send(&self, call: &CallNode<'pr>, sign: Option<Sign>) -> Result<bool, Raise> {
        let name = call.name();
        let name = name.as_slice();
        let recv = self.opt_view(call.receiver(), sign);
        let first_arg = || {
            self.opt_view(
                parser_args(call.arguments(), call.block())
                    .into_iter()
                    .next(),
                None,
            )
        };
        if ARITHMETIC_OPERATORS.contains(&name) {
            return Ok(self.float(&recv)? || self.float(&first_arg())?);
        }
        if FLOAT_RETURNING_METHODS.contains(&name) {
            return Ok(true);
        }
        let V::Float { value, begin, end } = recv else {
            return Ok(false);
        };
        if FLOAT_INSTANCE_METHODS.contains(&name) {
            return Ok(true);
        }
        match name {
            b"angle" | b"arg" | b"phase" => {
                if sign.is_some() {
                    return Err(Raise(format!(
                        "invalid value for Float(): {}",
                        inspect(&self.src[begin..end])
                    )));
                }
                Ok(value < 0.0)
            }
            b"ceil" | b"floor" | b"round" | b"truncate" => match first_arg() {
                V::Int {
                    raises: true,
                    begin,
                    end,
                    ..
                } => Err(Raise(format!(
                    "invalid value for Integer(): {}",
                    inspect(&self.src[begin..end])
                ))),
                V::Int { positive, .. } => Ok(positive),
                _ => Ok(false),
            },
            _ => Ok(false),
        }
    }

    fn add(&mut self, message: &str, begin: usize, end: usize) {
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                message.to_string(),
                begin,
                end,
                None,
            ));
        }
    }

    fn raise(&self, at: usize, Raise(message): Raise) {
        let (line, column) = self.file.source.line_index().line_col(at);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "ArgumentError".into(),
            message,
        });
    }

    fn on_send(&mut self, call: &CallNode<'pr>, sign: Option<Sign>) {
        let args = parser_args(call.arguments(), call.block());
        if args.len() != 1 {
            return;
        }
        let lhs = self.opt_view(call.receiver(), sign);
        let rhs = self.view(&args[0], None);
        if self.literal_safe(&lhs) || self.literal_safe(&rhs) {
            return;
        }
        let begin = sign.map_or(call.location().start() as usize, |s| s.start);
        let message = if call.name().as_slice() == b"!=" {
            MSG_INEQUALITY
        } else {
            MSG_EQUALITY
        };
        let float = match self.float(&lhs) {
            Ok(true) => Ok(true),
            Ok(false) => self.float(&rhs),
            Err(e) => Err(e),
        };
        match float {
            Ok(true) => self.add(message, begin, send_range(call).1),
            Ok(false) => {}
            Err(e) => self.raise(begin, e),
        }
    }

    fn on_case(&mut self, node: &CaseNode<'pr>) {
        for when in node.conditions().iter() {
            let Some(when) = when.as_when_node() else {
                continue;
            };
            for cond in when.conditions().iter() {
                let v = self.view(&cond, None);
                match self.float(&v) {
                    Ok(true) if !self.literal_safe(&v) => {
                        let (b, e) = loc(&cond);
                        self.add(MSG_CASE, b, e);
                    }
                    Ok(_) => {}
                    Err(e) => {
                        self.raise(node.location().start() as usize, e);
                        return;
                    }
                }
            }
        }
    }
}

impl<'pr> Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some((sign, r)) = self.fold(node) {
            let mut n = r;
            while let Some((c, next)) = spine_link(&n) {
                self.folded.insert(loc(&c.as_node()), sign);
                n = next;
            }
        }
        if EQUALITY_METHODS.contains(&node.name().as_slice()) {
            let sign = self.folded.get(&loc(&node.as_node())).copied();
            self.on_send(node, sign);
        }
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.on_case(node);
    }
}
