//! `Style/ZeroLengthPredicate`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has `on_send`/`on_csend` callbacks for
//! `length`/`size` calls (`RESTRICT_ON_SEND`) and matches the call's parent:
//!
//! * `(call (call (...) {:length :size}) :zero?)`: `x.length.zero?`, the
//!   offense running from `length` to the end of the `zero?` send;
//! * `x.length == 0`, `0 == x.length`, `x.length < 1`, `1 > x.length`
//!   (`(int 0)`/`(int 1)`), the whole comparison;
//! * from `on_send` only (not for `x&.length`): `x.length > 0`,
//!   `x.length != 0`, `0 < x.length`, `0 != x.length`.
//!
//! Here every Prism `CallNode` is tried as that parent, with its receiver or
//! its single argument as the `length`/`size` call (visiting the parent
//! first gives upstream's callback order). Parser shapes this relies on:
//!
//! * The `length`/`size` call is a `send`/`csend` with a receiver (`(...)`
//!   matches any node) and no arguments: a Prism `CallNode` without
//!   arguments, block-pass (an argument in Parser) or literal block (Parser
//!   wraps it in a `block` node, which is then the parent's receiver).
//! * The parent may have a literal block: it is the parent's parent in
//!   Parser, so the parent's range (offense and replaced range) stops before
//!   it (`shapes::send_range`).
//! * `(int 0)`/`(int 1)`: a Prism `IntegerNode` (Parser folds `-0`/`+0`
//!   alike; `- 0` with a space is a `-@` send in both), or `__LINE__`, which
//!   Parser emits as `(int line)`: `x.size < __LINE__` on line 1 is an
//!   offense.
//! * `non_polymorphic_collection?` uses `send`, not `call`: a `&.` anywhere
//!   in `File.stat(f).size.zero?` and the like defeats the exception, as does
//!   a literal block on `File.open(f) { }` or the int on the left
//!   (`0 == File.stat(f).size`).
//! * `replacement`'s `zero_length_node` also uses `send`: a zero comparison
//!   made with `&.` (`x.length&.==(0)`) is corrected to `!x.empty?`
//!   (upstream bug, reproduced).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ZeroLengthPredicate";

pub const COP: super::Cop = super::Cop {
    native: Some(&ZeroLengthPredicate),
    status: super::Status::Verified,
    notes: "no options but Safe/SafeAutoCorrect; 0 diffs on main 2026-12-05: copdiff spec corpus + default/src (713), difftest repos and rubocop spec suite, -a/-A on repos and mini corpus, Ruby 2.7/3.4, parser_prism, Safe/SafeAutoCorrect true, edge file (`&.`, `__LINE__`, `- 0`, block-pass/literal blocks, File/Tempfile/StringIO exceptions, heredoc, CRLF, multibyte, numblock/itblock); reproduces the `x.length&.==(0)` -> `!x.empty?` bug",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ZeroLengthPredicate;

impl super::NativeCop for ZeroLengthPredicate {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner. `Offense#correction_safe` is
        // `safe_autocorrect?` (`Safe: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            fold_signed: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    /// parser_whitequark (every target version) lexes `- 0` (a sign, then
    /// space) as one literal, `(int 0)`.
    fold_signed: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder {
            file,
            fold_signed: self.fold_signed,
            offenses: vec![],
        };
        finder.visit(&file.parse.node());
        for o in &mut finder.offenses {
            o.correction_safe = self.safe;
        }
        finder.offenses
    }
}

struct Finder<'a, 'f> {
    file: &'a super::FileContext<'f>,
    fold_signed: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Finder<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// Parser's arguments of a call: Prism's arguments plus a block-pass.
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

/// A Parser `send`/`csend` node: a call without a literal block (with one,
/// the node in its place is the `block`).
fn parser_call<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node()
        .filter(|c| c.block().is_none_or(|b| b.as_block_node().is_none()))
}

/// `(call (...) {:length :size})`: a `length`/`size` call with a receiver
/// and no arguments.
fn length_call<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    parser_call(node).filter(|c| {
        matches!(c.name().as_slice(), b"length" | b"size")
            && c.receiver().is_some()
            && parser_args(c).is_empty()
    })
}

/// `(send ...)`: a Parser `send` (not `csend`).
fn parser_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    parser_call(node).filter(|c| !c.is_safe_navigation())
}

impl Finder<'_, '_> {
    /// The value of `(int N)` when `node` is one with N 0 or 1.
    fn small_int(&self, node: &Node<'_>) -> Option<u8> {
        let int_value = |i: &ruby_prism::IntegerNode<'_>, negate: bool| {
            let value = i.value();
            let (neg, digits) = value.to_u32_digits();
            let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
            match &digits[..len] {
                [] => Some(0),
                [1] if neg == negate => Some(1),
                _ => None,
            }
        };
        if let Some(i) = node.as_integer_node() {
            return int_value(&i, false);
        }
        if let Some(c) = node.as_call_node().filter(|_| self.fold_signed) {
            // `- 0`: the sign token, then an unsigned integer literal.
            let int = super::util::signed_numeric(&c)
                .and_then(|r| r.as_integer_node())
                .filter(|i| i.location().as_slice()[0].is_ascii_digit());
            if let Some(i) = int {
                return int_value(&i, c.name().as_slice() == b"-@");
            }
        }
        if node.as_source_line_node().is_some() {
            let line = self
                .file
                .source
                .line_index()
                .line_of(node.location().start() as usize);
            return (line == 0).then_some(1);
        }
        None
    }

    fn check(&mut self, parent: &CallNode<'_>) {
        let args = parser_args(parent);
        let recv = parent.receiver();
        let method = parent.name();
        let method = method.as_slice();
        let recv_length = recv.as_ref().and_then(length_call);
        let arg_int = match args.as_slice() {
            [a] => self.small_int(a),
            _ => None,
        };

        // check_zero_length_predicate
        if method == b"zero?"
            && args.is_empty()
            && let Some(len) = &recv_length
        {
            if !non_polymorphic_collection(parent) {
                self.predicate(parent, len);
            }
            return;
        }

        // (lhs, opr, rhs) and the length call, in the matchers' order.
        let recv_int = recv.as_ref().and_then(|r| self.small_int(r));
        let arg_length = match args.as_slice() {
            [a] => length_call(a),
            _ => None,
        };
        let name = |c: &CallNode<'_>| String::from_utf8_lossy(c.name().as_slice()).into_owned();
        let op = String::from_utf8_lossy(method).into_owned();
        let zero = match (&recv_length, recv_int, &arg_length, arg_int) {
            (Some(l), _, _, Some(0)) if method == b"==" => Some((name(l), "0".to_string(), l)),
            (_, Some(0), Some(l), _) if method == b"==" => Some(("0".to_string(), name(l), l)),
            (Some(l), _, _, Some(1)) if method == b"<" => Some((name(l), "1".to_string(), l)),
            (_, Some(1), Some(l), _) if method == b">" => Some(("1".to_string(), name(l), l)),
            _ => None,
        };
        if let Some((lhs, rhs, len)) = zero {
            if !non_polymorphic_collection(parent) {
                let msg = format!("Use `empty?` instead of `{lhs} {op} {rhs}`.");
                self.comparison(parent, len, msg, true);
            }
            return;
        }

        let nonzero = match (&recv_length, recv_int, &arg_length, arg_int) {
            (Some(l), _, _, Some(0)) if matches!(method, b">" | b"!=") => {
                Some((name(l), "0".to_string(), l))
            }
            (_, Some(0), Some(l), _) if matches!(method, b"<" | b"!=") => {
                Some(("0".to_string(), name(l), l))
            }
            _ => None,
        };
        // `check_nonzero_length_comparison` only runs from `on_send`.
        if let Some((lhs, rhs, len)) = nonzero.filter(|(_, _, l)| !l.is_safe_navigation())
            && !non_polymorphic_collection(parent)
        {
            let msg = format!("Use `!empty?` instead of `{lhs} {op} {rhs}`.");
            self.comparison(parent, len, msg, false);
        }
    }

    fn predicate(&mut self, parent: &CallNode<'_>, len: &CallNode<'_>) {
        let begin = len.message_loc().expect("selector").start() as usize;
        let end = super::util::send_range(parent).1;
        let msg = format!(
            "Use `empty?` instead of `{}`.",
            self.file.source.text(begin, end)
        );
        self.add(begin, end, msg, b"empty?".to_vec());
    }

    fn comparison(&mut self, parent: &CallNode<'_>, len: &CallNode<'_>, msg: String, zero: bool) {
        let (begin, end) = super::util::send_range(parent);
        // `zero_length_node` matches only a `send` parent of a zero
        // comparison; otherwise `other_length_node` finds the same call and
        // the replacement is negated.
        let mut replacement = vec![];
        if !(zero && !parent.is_safe_navigation()) {
            replacement.push(b'!');
        }
        let recv = len.receiver().expect("length receiver").location();
        let src = self.file.source;
        src.buffer_bytes(recv.start() as usize, recv.end() as usize, &mut replacement);
        if let Some(dot) = len.call_operator_loc() {
            src.buffer_bytes(dot.start() as usize, dot.end() as usize, &mut replacement);
        }
        replacement.extend_from_slice(b"empty?");
        self.add(begin, end, msg, replacement);
    }

    fn add(&mut self, begin: usize, end: usize, message: String, replacement: Vec<u8>) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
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

/// `non_polymorphic_collection?`: `File.stat(_)`, `File`/`Tempfile`/
/// `StringIO` `.new`/`.open(...)` or `File::Stat.new(...)` as the receiver
/// of the length call that is the parent's receiver, all plain `send`s.
fn non_polymorphic_collection(parent: &CallNode<'_>) -> bool {
    use super::util::is_global_const;
    if parent.is_safe_navigation() {
        return false;
    }
    let Some(len) = parent.receiver().as_ref().and_then(parser_send) else {
        return false;
    };
    let Some(inner) = len.receiver().as_ref().and_then(parser_send) else {
        return false;
    };
    let Some(cst) = inner.receiver() else {
        return false;
    };
    match inner.name().as_slice() {
        b"stat" if is_global_const(&cst, &[b"File"]) && parser_args(&inner).len() == 1 => true,
        b"new" | b"open" if is_global_const(&cst, &[b"File", b"Tempfile", b"StringIO"]) => true,
        b"new" => cst.as_constant_path_node().is_some_and(|p| {
            p.name().is_some_and(|n| n.as_slice() == b"Stat")
                && p.parent().is_some_and(|f| is_global_const(&f, &[b"File"]))
        }),
        _ => false,
    }
}
