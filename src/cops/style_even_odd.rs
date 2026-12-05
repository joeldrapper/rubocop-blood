//! `Style/EvenOdd`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` (no `on_csend`),
//! restricted to `==`/`!=`, matching
//!
//! ```text
//! (send
//!   {(send $_ :% (int 2))
//!    (begin (send $_ :% (int 2)))}
//!   ${:== :!=}
//!   (int ${0 1}))
//! ```
//!
//! In Prism: a `CallNode` without `&.` named `==`/`!=` whose only Parser
//! argument (no `&blk`; a literal block wraps the send in Parser and does not
//! count) is an integer literal 0 or 1, and whose receiver is, bare or inside
//! parentheses holding exactly one statement, a `CallNode` without `&.` and
//! without any block named `%` whose only Parser argument is the integer 2.
//!
//! Parser integer literals: `__LINE__` is `(int line)`, and under
//! parser_whitequark a sign followed by whitespace folds into the literal
//! (`- 0` is `(int 0)`, `+ 2` is `(int 2)`); Prism's translation keeps the
//! `-@`/`+@` send.
//!
//! The offense is the `==`/`!=` send (without a literal block); the
//! correction replaces it with the receiver's source and `.even?`/`.odd?`,
//! the receiver in parentheses when it is a Parser `send` (not `csend`, not a
//! call with a literal block, which is a `block` node, and not a folded
//! signed literal) of an operator method other than `[]`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/EvenOdd";
pub const COP: super::Cop = super::Cop {
    native: Some(&EvenOdd),
    status: super::Status::Verified,
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EvenOdd;

impl super::NativeCop for EvenOdd {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner. `Offense#correction_safe` is
        // `safe_autocorrect?`: `cop_config.fetch('Safe', true) &&
        // cop_config.fetch('SafeAutoCorrect', true)`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut offenses = check(file.source, &file.parse.node(), whitequark);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Runs the cop over one parsed file. `whitequark`: the file is parsed with
/// parser_whitequark (signed numeric literals fold).
pub fn check(
    source: &crate::source::SourceFile,
    root: &Node<'_>,
    whitequark: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        whitequark,
        buffer: std::cell::OnceCell::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    whitequark: bool,
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
}

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// The call's only Parser argument, if it has exactly one (a `&blk` counts).
fn single_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let args = call.arguments()?.arguments();
    if args.len() != 1 {
        return None;
    }
    args.iter().next()
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    /// The value of a Parser `int` node, if `node` is one (small values
    /// only; `None` for anything else or out of range).
    fn int_value(&self, node: &Node<'_>) -> Option<i64> {
        if let Some(i) = node.as_integer_node() {
            return small_int(&i.value(), false);
        }
        if node.as_source_line_node().is_some() {
            let line = 1 + self.src[..node.location().start() as usize]
                .iter()
                .filter(|&&b| b == b'\n')
                .count();
            return Some(line as i64);
        }
        if self.whitequark {
            let call = node.as_call_node()?;
            let lit = folded_signed_numeric(&call)?;
            let i = lit.as_integer_node()?;
            return small_int(&i.value(), call.name().as_slice() == b"-@");
        }
        None
    }

    /// `(send $_ :% (int 2))`: the receiver.
    fn modulo_two<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        let call = node.as_call_node()?;
        if call.name().as_slice() != b"%" || call.is_safe_navigation() || call.block().is_some() {
            return None;
        }
        let arg = single_arg(&call)?;
        if self.int_value(&arg) != Some(2) {
            return None;
        }
        call.receiver()
    }

    /// `{(send $_ :% (int 2)) (begin (send $_ :% (int 2)))}`.
    fn candidate_receiver<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        if let Some(p) = node.as_parentheses_node() {
            let body = p.body()?;
            let stmts = body.as_statements_node()?;
            let list = stmts.body();
            if list.len() != 1 {
                return None;
            }
            return self.modulo_two(&list.iter().next()?);
        }
        self.modulo_two(node)
    }

    /// Whether the receiver is a Parser `send` of an operator method other
    /// than `[]`.
    fn operator_send(&self, node: &Node<'_>) -> bool {
        let Some(call) = node.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation()
            || call.block().is_some_and(|b| b.as_block_node().is_some())
            || (self.whitequark && folded_signed_numeric(&call).is_some())
        {
            return false;
        }
        let name = call.name().as_slice();
        name != b"[]" && OPERATOR_METHODS.contains(&name)
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let method = node.name().as_slice();
        let equal = match method {
            b"==" => true,
            b"!=" => false,
            _ => return,
        };
        if node.is_safe_navigation() {
            return;
        }
        let Some(recv) = node.receiver() else {
            return;
        };
        let Some(arg) = single_arg(node) else {
            return;
        };
        let even = match self.int_value(&arg) {
            Some(0) => equal,
            Some(1) => !equal,
            _ => return,
        };
        let Some(base) = self.candidate_receiver(&recv) else {
            return;
        };
        let replacement_method: &[u8] = if even { b"even" } else { b"odd" };
        let bl = base.location();
        let base_src = self.buffer_slice(bl.start() as usize, bl.end() as usize);
        let mut replacement = Vec::with_capacity(base_src.len() + 8);
        if self.operator_send(&base) {
            replacement.push(b'(');
            replacement.extend_from_slice(&base_src);
            replacement.push(b')');
        } else {
            replacement.extend_from_slice(&base_src);
        }
        replacement.push(b'.');
        replacement.extend_from_slice(replacement_method);
        replacement.push(b'?');
        let (begin, end) = super::util::send_range(node);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!(
                "Replace with `Integer#{}?`.",
                String::from_utf8_lossy(replacement_method)
            ),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// The literal parser_whitequark folds a sign followed by whitespace into
/// (`- 1` is `(int -1)`): [`super::util::signed_numeric`], when the literal
/// itself is unsigned. `- -1` and `- +1` stay `-@` sends of `(int -1)` and
/// `(int 1)`.
fn folded_signed_numeric<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    super::util::signed_numeric(call).filter(|lit| lit.location().as_slice()[0].is_ascii_digit())
}

/// `i` as an `i64` (negated when `negate`), if it fits.
fn small_int(i: &ruby_prism::Integer<'_>, negate: bool) -> Option<i64> {
    let (neg, digits) = i.to_u32_digits();
    let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
    if len > 1 {
        return None;
    }
    let mag = if len == 0 { 0 } else { digits[0] as i64 };
    Some(if neg != negate { -mag } else { mag })
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
