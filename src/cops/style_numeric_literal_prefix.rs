//! `Style/NumericLiteralPrefix`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `int` node (`on_int`): it
//! takes the integer part of the node's source (`IntegerNode#integer_part`:
//! `source.sub(/^[+-]/, '').split(/[eE.]/, 2).first`), matches it against
//! the prefix regexps (`/^0X[0-9A-F]+$/` and the like) and flags the whole
//! node. The correction replaces the node's source after a leading sign
//! (`unsigned_range`) with one `sub` of the prefix. Parser-vs-Prism mapping:
//!
//! * Parser `int` = a Prism `IntegerNode`. A tight signed literal (`-0X1`,
//!   `+0O12`) is one `int` whose source includes the sign in Parser
//!   (`unary_num`), and one `IntegerNode` whose location includes it in
//!   Prism.
//! * Prism's `ImaginaryNode` (`3i`) wraps an `IntegerNode`, but Parser's
//!   `complex` has no `int` child, so the walker does not descend into it.
//!   Rationals are a childless `RationalNode` (Parser `rational`), floats a
//!   `FloatNode`; neither is an `int`. `__LINE__` is an `int` in Parser
//!   (Prism `SourceLineNode`) but its source matches no prefix.
//! * `ParserEngine: parser_whitequark` (target Ruby below 3.3 by default)
//!   lexes a unary `-`/`+` followed by a numeric literal as `tUNARY_NUM`
//!   even across whitespace, comments, newlines and `\` continuations, and
//!   folds it into the `int`: `- 1`, `-\n1` and `- 1.abs` hold `int`s whose
//!   source is `- 1` / `-\n1`. Prism (and `parser_prism`, its Parser
//!   translation) keeps a prefix `-@`/`+@` CallNode instead. So with the
//!   whitequark engine the `IntegerNode` that starts a prefix `-@`/`+@`
//!   call's receiver (an unsigned literal, outside an `ImaginaryNode`) is
//!   taken to start at the operator. The grammar's exception,
//!   `tUNARY_NUM simple_numeric tPOW arg` (`- 1 ** 2`, `-1 ** 2`,
//!   `+1 ** 2`), keeps the sign out of the `int`: an `IntegerNode` that is
//!   the receiver of `**` (directly, or through a prefix `+@`: Prism reads
//!   `+ 1 ** 2` as `(+ 1) ** 2`) is not folded, and a tight `+` is dropped
//!   from it (Prism keeps `+1` as the receiver of `**`; whitequark has
//!   `(send (send (int 1) :** ...) :+@)`).
//!
//! Upstream quirks reproduced on purpose:
//!
//! * `HEX_REGEX` only accepts uppercase digits, so `0Xab` is not flagged,
//!   and no regexp accepts `_`, so `0X1_F`, `0O1_2` or `01_000` are not
//!   flagged either.
//! * `integer_part` splits at `e`/`E`, which are hex digits: `0XAE` is
//!   checked as `0XA` (flagged), `0XE` as `0X` (not flagged).
//! * The regexps use `^`/`$`, which are line anchors in Ruby. A folded
//!   whitequark `int` such as `- 0X1` gives ` 0X1`, which matches nothing,
//!   but `-\n0X1` (or `-\\\n0X1`, or a comment without `e`/`E`/`.` before
//!   the newline) matches on its second line, is flagged from the sign,
//!   and the `sub` corrects that line. Matching and correcting here work
//!   line by line in the same way, and the replacement has `\r\n` turned
//!   into `\n`, as in upstream's buffer source.
//! * Any `EnforcedOctalStyle` other than `zero_only` behaves as
//!   `zero_with_o`.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, IntegerNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/NumericLiteralPrefix";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumericLiteralPrefix),
    notes: "0 diffs: spec corpus, 5 repos x {own, default} config, EnforcedOctalStyle: zero_only, \
            whitequark sign folding fixtures; autocorrect -a/-A on rails, mastodon, discourse and the specs",
};

const OCTAL_ZERO_ONLY_MSG: &str = "Use 0 for octal literals.";
const OCTAL_MSG: &str = "Use 0o for octal literals.";
const HEX_MSG: &str = "Use 0x for hexadecimal literals.";
const BINARY_MSG: &str = "Use 0b for binary literals.";
const DECIMAL_MSG: &str = "Do not use prefixes for decimal literals.";

pub struct NumericLiteralPrefix;

struct Cfg {
    octal_zero_only: bool,
    whitequark: bool,
}

impl super::NativeCop for NumericLiteralPrefix {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['EnforcedOctalStyle'] == 'zero_only'`
        let octal_zero_only = cop_config.str("EnforcedOctalStyle") == Some("zero_only");
        let whitequark = config.parser_engine() == "parser_whitequark";
        Ok(Box::new(Cfg {
            octal_zero_only,
            whitequark,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            octal_zero_only: self.octal_zero_only,
            whitequark: self.whitequark,
            raw: &file.source.raw,
            folds: HashMap::new(),
            pow_receivers: HashSet::new(),
            offenses: vec![],
        };
        let nodes = file.nodes();
        let kinds: &[Kind] = if self.whitequark {
            &[Kind::CallNode, Kind::IntegerNode, Kind::ImaginaryNode]
        } else {
            &[Kind::IntegerNode, Kind::ImaginaryNode]
        };
        // Parser's `complex` has no `int` child: nothing under an
        // `ImaginaryNode` is visited.
        let mut skip_until = None;
        for id in nodes.ids_of_any(kinds) {
            if let Some(s) = skip_until {
                if id < s {
                    continue;
                }
                skip_until = None;
            }
            let node = nodes.node(id);
            if let Some(call) = node.as_call_node() {
                w.note_call(&call);
            } else if let Some(int) = node.as_integer_node() {
                w.on_int(&int);
            } else {
                skip_until = Some(nodes.subtree(id).end);
            }
        }
        w.offenses
    }
}

#[derive(Clone, Copy)]
enum LiteralType {
    OctalZeroOnly,
    Octal,
    Hex,
    Binary,
    Decimal,
}

fn signed(source: &[u8]) -> bool {
    matches!(source.first(), Some(b'+' | b'-'))
}

/// `IntegerNode#integer_part`: `source.sub(/^[+-]/, '').split(/[eE.]/, 2).first`.
/// (A source that does not start with a sign is one line, so the `sub`
/// can only match at its start.)
fn integer_part(source: &[u8]) -> &[u8] {
    let s = if signed(source) { &source[1..] } else { source };
    let end = s
        .iter()
        .position(|&b| matches!(b, b'e' | b'E' | b'.'))
        .unwrap_or(s.len());
    &s[..end]
}

/// Whether `/^...$/` matches `text`, with `line` testing one line (Ruby's
/// `^`/`$` are line anchors).
fn any_line(text: &[u8], line: impl Fn(&[u8]) -> bool) -> bool {
    text.split(|&b| b == b'\n').any(line)
}

/// `rest` is one or more bytes, all satisfying `digit`.
fn all_digits(rest: &[u8], digit: impl Fn(u8) -> bool) -> bool {
    !rest.is_empty() && rest.iter().all(|&b| digit(b))
}

fn octal_digit(b: u8) -> bool {
    (b'0'..=b'7').contains(&b)
}

/// `/^0[Oo][0-7]+$/` on one line.
fn octal_zero_only_line(l: &[u8]) -> bool {
    l.len() >= 2 && l[0] == b'0' && matches!(l[1], b'O' | b'o') && all_digits(&l[2..], octal_digit)
}

/// `/^0O?[0-7]+$/` on one line.
fn octal_line(l: &[u8]) -> bool {
    l.first() == Some(&b'0') && {
        let rest = &l[1..];
        all_digits(rest.strip_prefix(b"O").unwrap_or(rest), octal_digit)
    }
}

/// `/^0<letter><digits>$/` on one line.
fn prefixed_line(l: &[u8], letter: impl Fn(u8) -> bool, digit: impl Fn(u8) -> bool) -> bool {
    l.len() >= 2 && l[0] == b'0' && letter(l[1]) && all_digits(&l[2..], digit)
}

fn hex_bin_dec_literal_type(literal: &[u8]) -> Option<LiteralType> {
    // HEX_REGEX = /^0X[0-9A-F]+$/
    if any_line(literal, |l| {
        prefixed_line(l, |b| b == b'X', |b| matches!(b, b'0'..=b'9' | b'A'..=b'F'))
    }) {
        Some(LiteralType::Hex)
    // BINARY_REGEX = /^0B[01]+$/
    } else if any_line(literal, |l| {
        prefixed_line(l, |b| b == b'B', |b| matches!(b, b'0' | b'1'))
    }) {
        Some(LiteralType::Binary)
    // DECIMAL_REGEX = /^0[dD][0-9]+$/
    } else if any_line(literal, |l| {
        prefixed_line(l, |b| matches!(b, b'd' | b'D'), |b| b.is_ascii_digit())
    }) {
        Some(LiteralType::Decimal)
    } else {
        None
    }
}

/// The `format_<type>` methods: `source.sub(/^PREFIX/, REPLACEMENT)`, i.e.
/// the first line start where the prefix matches.
fn format(ty: LiteralType, source: &[u8]) -> Vec<u8> {
    // The length of the prefix match at `l`, if any.
    let prefix_len = |l: &[u8]| -> Option<usize> {
        let at = |i: usize| l.get(i).copied();
        match ty {
            // /^0O?/
            LiteralType::Octal => {
                (at(0) == Some(b'0')).then(|| if at(1) == Some(b'O') { 2 } else { 1 })
            }
            // /^0[Oo]?/
            LiteralType::OctalZeroOnly => (at(0) == Some(b'0')).then(|| {
                if matches!(at(1), Some(b'O' | b'o')) {
                    2
                } else {
                    1
                }
            }),
            // /^0X/
            LiteralType::Hex => (at(0) == Some(b'0') && at(1) == Some(b'X')).then_some(2),
            // /^0B/
            LiteralType::Binary => (at(0) == Some(b'0') && at(1) == Some(b'B')).then_some(2),
            // /^0[dD]/
            LiteralType::Decimal => {
                (at(0) == Some(b'0') && matches!(at(1), Some(b'd' | b'D'))).then_some(2)
            }
        }
    };
    let replacement: &[u8] = match ty {
        LiteralType::Octal => b"0o",
        LiteralType::OctalZeroOnly => b"0",
        LiteralType::Hex => b"0x",
        LiteralType::Binary => b"0b",
        LiteralType::Decimal => b"",
    };
    let line_starts = std::iter::once(0).chain(
        source
            .iter()
            .enumerate()
            .filter(|&(_, &b)| b == b'\n')
            .map(|(i, _)| i + 1),
    );
    for start in line_starts {
        if let Some(len) = prefix_len(&source[start..]) {
            let mut out = source[..start].to_vec();
            out.extend_from_slice(replacement);
            out.extend_from_slice(&source[start + len..]);
            return out;
        }
    }
    source.to_vec()
}

/// `\r\n` to `\n`, as Parser's buffer normalizes line endings.
fn crlf_to_lf(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    for (i, &b) in text.iter().enumerate() {
        if !(b == b'\r' && text.get(i + 1) == Some(&b'\n')) {
            out.push(b);
        }
    }
    out
}

struct Walker<'s> {
    octal_zero_only: bool,
    whitequark: bool,
    raw: &'s [u8],
    /// Whitequark only: the start of an `IntegerNode` that begins a prefix
    /// `-@`/`+@` call's receiver, mapped to the operator's start.
    folds: HashMap<usize, usize>,
    /// Whitequark only: the starts of `IntegerNode`s that are the receiver
    /// of `**`.
    pow_receivers: HashSet<usize>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn literal_type(&self, literal: &[u8]) -> Option<LiteralType> {
        self.octal_literal_type(literal)
            .or_else(|| hex_bin_dec_literal_type(literal))
    }

    fn octal_literal_type(&self, literal: &[u8]) -> Option<LiteralType> {
        if any_line(literal, octal_zero_only_line) && self.octal_zero_only {
            Some(LiteralType::OctalZeroOnly)
        } else if any_line(literal, octal_line) && !self.octal_zero_only {
            Some(LiteralType::Octal)
        } else {
            None
        }
    }

    /// Records where whitequark's `int` differs from Prism's IntegerNode.
    fn note_call(&mut self, call: &CallNode<'_>) {
        let Some(recv) = call.receiver() else {
            return;
        };
        let name = call.name();
        let name = name.as_slice();
        let recv_start = recv.location().start() as usize;
        if name == b"**" {
            if recv.as_integer_node().is_some() {
                self.pow_receivers.insert(recv_start);
            } else if let Some(int) = recv
                .as_call_node()
                .filter(|c| c.name().as_slice() == b"+@")
                .and_then(|c| c.receiver())
                .filter(|r| r.as_integer_node().is_some())
            {
                // `+ 1 ** 2` is `(+ 1) ** 2` in Prism (a unary `-` binds
                // looser than `**`, a unary `+` tighter).
                self.pow_receivers.insert(int.location().start() as usize);
            }
            return;
        }
        if !matches!(name, b"-@" | b"+@") || call.call_operator_loc().is_some() {
            return;
        }
        let Some(msg) = call.message_loc() else {
            return;
        };
        if !matches!(msg.as_slice(), b"-" | b"+") || msg.start() as usize >= recv_start {
            return;
        }
        self.folds.insert(recv_start, msg.start() as usize);
    }

    /// Parser's `int` range for `node`.
    fn parser_range(&self, node: &IntegerNode<'_>) -> (usize, usize) {
        let loc = node.location();
        let (start, end) = (loc.start() as usize, loc.end() as usize);
        if !self.whitequark {
            return (start, end);
        }
        let source = loc.as_slice();
        if self.pow_receivers.contains(&start) {
            let begin = if source.first() == Some(&b'+') {
                start + 1
            } else {
                start
            };
            return (begin, end);
        }
        match self.folds.get(&start) {
            Some(&op) if !signed(source) => (op, end),
            _ => (start, end),
        }
    }

    fn on_int(&mut self, node: &IntegerNode<'_>) {
        let (begin, end) = self.parser_range(node);
        let source = &self.raw[begin..end];
        let Some(ty) = self.literal_type(integer_part(source)) else {
            return;
        };
        // unsigned_range
        let rbegin = if signed(source) { begin + 1 } else { begin };
        // Upstream's replacement is built from the buffer's source, where
        // `\r\n` is `\n` (only a folded whitequark `int` spans lines).
        let mut replacement = format(ty, &self.raw[rbegin..end]);
        if replacement.contains(&b'\r') {
            replacement = crlf_to_lf(&replacement);
        }
        let message = match ty {
            LiteralType::OctalZeroOnly => OCTAL_ZERO_ONLY_MSG,
            LiteralType::Octal => OCTAL_MSG,
            LiteralType::Hex => HEX_MSG,
            LiteralType::Binary => BINARY_MSG,
            LiteralType::Decimal => DECIMAL_MSG,
        };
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
                begin: rbegin,
                end,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}
