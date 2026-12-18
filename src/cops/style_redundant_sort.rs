//! `Style/RedundantSort`, matched directly on Prism's AST.
//!
//! Upstream's `on_send` fires on every `sort`/`sort_by` send or csend and
//! tries `redundant_sort?` on its parent and grandparent. Every Parser node
//! that pattern matches is reached that way (patterns 1-4 through its
//! receiver, patterns 5-6 through the send of its receiver block), and each
//! yields one offense, so here every Parser `send`/`csend` that matches is
//! checked once:
//!
//! * the accessor (`first`/`last` without arguments, or `[]`/`at`/`slice`
//!   with a single `(int 0)`/`(int -1)`): a Prism `CallNode` (its literal
//!   block is the Parser parent, not part of the send), or the receiver side
//!   of a `Call*WriteNode`/`Index*WriteNode` (`a.sort.first += 1` has the
//!   send as the `op_asgn` target);
//! * its receiver: `sort` without arguments, `sort_by` with exactly one
//!   Parser argument (a `&blk` counts; both calls plain sends when the
//!   accessor is `[]`/`at`/`slice`), or a `sort`/`sort_by` without arguments
//!   carrying a literal block (`block`, `numblock`, `itblock`).
//!
//! `with_logical_operator?` asks whether the accessor's Parser parent is an
//! `and`/`or`: a Prism `AndNode`/`OrNode` with the accessor call (without a
//! literal block) as a direct operand. Line checks (`code_after_accessor`,
//! the text before the accessor) read the buffer text; their tests (newline,
//! Ruby `strip`, a leading ASCII character) give the same answers on the raw
//! bytes.
//!
//! With the Parser gem (`parser_whitequark`, targets before 3.4) a sign
//! separated from an integer literal by blanks, newlines or comments (`- 1`)
//! is one `(int -1)`; the Prism translation keeps it a `-@` send.
//!
//! `x || a.sort.first` corrects to `x  a.min ||`, as upstream's
//! `replace_with_logical_operator` does.

use super::nodes::{Id, Kind, NodeIndex};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArgumentsNode, BlockArgumentNode, CallNode, Location, Node};

pub const COP_NAME: &str = "Style/RedundantSort";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantSort),
    notes: "zero diffs: spec corpus, real repos (own/default config, TargetRubyVersion 3.4), ParserEngine/TargetRubyVersion 2.7/3.3/3.4 sign-folding fixtures, ISO-8859-1/Shift_JIS LF/CRLF fixtures; difftest -a/-A real repos and -A spec corpus",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantSort;

struct Configured {
    /// `safe_autocorrect?`.
    safe: bool,
    /// `parser_whitequark`: the Parser gem folds `- 1` into `(int -1)`.
    whitequark: bool,
}

impl super::NativeCop for RedundantSort {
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
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, file.nodes(), self.whitequark);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>, whitequark: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        whitequark,
        operand: None,
        offenses: vec![],
    };
    // The old walk visited each operand of an `and`/`or` with `operand` set
    // to it, and cleared `operand` once the operand's subtree was done.
    // Those moments, as `(id, operand)`: set (or cleared) before node `id`
    // is reached. Innermost (earliest) on top.
    let mut events: Vec<(Id, Option<Operand>)> = vec![];
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::AndNode,
        Kind::OrNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
        Kind::IndexOperatorWriteNode,
        Kind::IndexOrWriteNode,
        Kind::IndexAndWriteNode,
    ]) {
        while let Some(&(at, operand)) = events.last()
            && at <= id
        {
            events.pop();
            v.operand = operand;
        }
        let node = nodes.node(id);
        if let Some(n) = node.as_call_node() {
            v.enter_call_node(&n);
        } else if let Some(op) = node
            .as_and_node()
            .map(|n| n.operator_loc())
            .or_else(|| node.as_or_node().map(|n| n.operator_loc()))
        {
            // Left, then right: the first child is the left operand.
            let op = (op.start() as usize, op.end() as usize);
            let operand = |id: Id| {
                let loc = nodes.node(id).location();
                Some((loc.start() as usize, loc.end() as usize, op))
            };
            let left = id + 1;
            let right = nodes.subtree(left).end;
            events.push((nodes.subtree(id).end, None));
            events.push((right, operand(right)));
            events.push((left, operand(left)));
        } else if let Some(n) = node.as_call_operator_write_node() {
            v.enter_call_operator_write_node(&n);
        } else if let Some(n) = node.as_call_or_write_node() {
            v.enter_call_or_write_node(&n);
        } else if let Some(n) = node.as_call_and_write_node() {
            v.enter_call_and_write_node(&n);
        } else if let Some(n) = node.as_index_operator_write_node() {
            v.enter_index_operator_write_node(&n);
        } else if let Some(n) = node.as_index_or_write_node() {
            v.enter_index_or_write_node(&n);
        } else if let Some(n) = node.as_index_and_write_node() {
            v.enter_index_and_write_node(&n);
        }
    }
    v.offenses
}

/// `(begin, end, operator)` of an `and`/`or` operand.
type Operand = (usize, usize, (usize, usize));

/// The accessor send, as upstream's `node`.
struct Accessor<'pr> {
    csend: bool,
    receiver: Node<'pr>,
    dot: Option<Location<'pr>>,
    /// `loc.selector`: the method name, or `[...]` for an index call.
    selector_begin: usize,
    name: &'pr [u8],
    /// Parser arguments (a block pass included).
    args: Vec<Node<'pr>>,
    /// End of the Parser `send` (without a literal block).
    end: usize,
    /// The `and`/`or` operator when the send is a direct operand of one.
    operator: Option<(usize, usize)>,
}

struct Checker<'s> {
    source: &'s SourceFile,
    whitequark: bool,
    /// `(begin, end, operator)` of the operand of the `and`/`or` being
    /// visited.
    operand: Option<Operand>,
    offenses: Vec<Offense>,
}

fn parser_args<'pr>(
    args: Option<ArgumentsNode<'pr>>,
    block_pass: Option<BlockArgumentNode<'pr>>,
) -> Vec<Node<'pr>> {
    let mut out: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block_pass {
        out.push(b.as_node());
    }
    out
}

/// `(int 0)` / `(int -1)`: the literal's value. The Parser gem (not the
/// Prism translation) also reads a `-`/`+` separated from an unsigned
/// integer literal by blanks, newlines or comments (`- 1`, a `-@` call in
/// Prism) as one signed literal.
fn int_arg(node: &Node<'_>, whitequark: bool) -> Option<i8> {
    if let Some(n) = node.as_integer_node() {
        return match magnitude(&n)? {
            (_, 0) => Some(0),
            (true, 1) => Some(-1),
            _ => None,
        };
    }
    if !whitequark {
        return None;
    }
    let call = node.as_call_node()?;
    let negate = match call.name().as_slice() {
        b"-@" => true,
        b"+@" => false,
        _ => return None,
    };
    if call.call_operator_loc().is_some()
        || call.arguments().is_some()
        || call.block().is_some()
        || call.opening_loc().is_some()
    {
        return None;
    }
    let msg = call.message_loc()?;
    if msg.as_slice() != b"-" && msg.as_slice() != b"+" {
        return None;
    }
    let recv = call.receiver()?;
    let int = recv.as_integer_node()?;
    // `- -1` stays a `-@` send on `(int -1)`.
    if !recv
        .location()
        .as_slice()
        .first()
        .is_some_and(u8::is_ascii_digit)
    {
        return None;
    }
    match magnitude(&int)? {
        (false, 0) => Some(0),
        (false, 1) if negate => Some(-1),
        _ => None,
    }
}

/// `(negative, magnitude)` of a literal that fits in a `u32`.
fn magnitude(n: &ruby_prism::IntegerNode<'_>) -> Option<(bool, u64)> {
    let value = n.value();
    let (neg, digits) = value.to_u32_digits();
    let magnitude: u64 = match digits.iter().rposition(|&d| d != 0) {
        None => 0,
        Some(0) => u64::from(digits[0]),
        Some(_) => return None,
    };
    Some((neg && magnitude != 0, magnitude))
}

/// Ruby's `String#strip` whitespace (null included).
fn is_strip_space(b: u8) -> bool {
    matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ')
}

fn strip(bytes: &[u8]) -> &[u8] {
    let Some(start) = bytes.iter().position(|&b| !is_strip_space(b)) else {
        return &[];
    };
    let end = bytes.iter().rposition(|&b| !is_strip_space(b)).unwrap() + 1;
    &bytes[start..end]
}

impl Checker<'_> {
    fn operand_operator(&mut self, begin: usize, end: usize) -> Option<(usize, usize)> {
        match self.operand.take() {
            Some((b, e, op)) if b == begin && e == end => Some(op),
            other => {
                self.operand = other;
                None
            }
        }
    }

    fn check(&mut self, acc: Accessor<'_>) {
        // The accessor.
        let arg_value = match acc.name {
            b"first" | b"last" if acc.args.is_empty() => None,
            b"[]" | b"at" | b"slice" if acc.args.len() == 1 => {
                match int_arg(&acc.args[0], self.whitequark) {
                    Some(v) => Some(v),
                    None => return,
                }
            }
            _ => return,
        };
        // The sort.
        let Some(sort) = acc.receiver.as_call_node() else {
            return;
        };
        let sort_name = sort.name().as_slice();
        if sort_name != b"sort" && sort_name != b"sort_by" {
            return;
        }
        let block_pass = sort.block().and_then(|b| b.as_block_argument_node());
        let literal_block = sort.block().is_some_and(|b| b.as_block_node().is_some());
        let sort_args = parser_args(sort.arguments(), block_pass);
        // A `sort` send, or a `sort`/`sort_by` with a literal block, takes
        // no arguments; a bare `sort_by` send takes exactly one.
        let matched = if literal_block || sort_name == b"sort" {
            sort_args.is_empty()
        } else {
            sort_args.len() == 1
                && (arg_value.is_none() || (!acc.csend && !sort.is_safe_navigation()))
        };
        if !matched {
            return;
        }
        let Some(sort_selector) = sort.message_loc() else {
            return;
        };
        let (sel_b, sel_e) = (sort_selector.start() as usize, sort_selector.end() as usize);
        let recv_loc = acc.receiver.location();
        let (recv_b, recv_e) = (recv_loc.start() as usize, recv_loc.end() as usize);
        let accessor_start = acc
            .dot
            .as_ref()
            .map_or(acc.selector_begin, |d| d.start() as usize);

        let before = &self.source.raw[recv_e..accessor_start];
        let before_newline = before.contains(&b'\n');
        let before_blank = strip(before).is_empty();
        if acc.operator.is_none() && before_newline && !before_blank {
            let raw = &self.source.raw;
            let line_end = raw[acc.end..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(raw.len(), |i| acc.end + i);
            let rest = strip(&raw[acc.end..line_end]);
            let joined = rest.is_empty()
                || matches!(rest[0], b'#' | b'.' | b')' | b']' | b'}')
                || rest.starts_with(b"&.");
            if !joined {
                return;
            }
        }

        let base = if acc.name == b"first" || arg_value == Some(0) {
            "min"
        } else {
            "max"
        };
        let suggestion = if sort_name == b"sort" {
            base.to_string()
        } else {
            format!("{base}_by")
        };
        let message = format!(
            "Use `{suggestion}` instead of `{}...{}`.",
            String::from_utf8_lossy(sort_name),
            self.source.text(acc.selector_begin, acc.end)
        );

        let mut c = Corrector::new(self.source.raw.len());
        let _ = c.replace(sel_b, sel_e, suggestion.into_bytes());
        if before_newline && before_blank {
            let _ = c.remove(recv_e, acc.end);
        } else {
            let _ = c.remove(accessor_start, acc.end);
            if let Some((ob, oe)) = acc.operator {
                let mut text = b" ".to_vec();
                self.source.buffer_bytes(ob, oe, &mut text);
                let _ = c.insert_after(recv_b, recv_e, text);
                let _ = c.remove(ob, oe);
            }
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: sel_b,
            end: acc.end,
            correctable: true,
            corrector: Some(c),
            ..Default::default()
        });
    }
}

impl Checker<'_> {
    fn enter_call_node(&mut self, node: &CallNode<'_>) {
        let loc = node.location();
        let operator = self.operand_operator(loc.start() as usize, loc.end() as usize);
        if let (Some(receiver), Some(message)) = (node.receiver(), node.message_loc()) {
            let block = node.block();
            let literal_block = block.as_ref().is_some_and(|b| b.as_block_node().is_some());
            let block_pass = block.and_then(|b| b.as_block_argument_node());
            let (_, end) = super::util::send_range(node);
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: message.start() as usize,
                name: node.name().as_slice(),
                args: parser_args(node.arguments(), block_pass),
                end,
                operator: if literal_block { None } else { operator },
            });
        }
    }

    fn enter_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'_>) {
        self.operand = None;
        if let (Some(receiver), Some(message)) = (node.receiver(), node.message_loc()) {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: message.start() as usize,
                name: node.read_name().as_slice(),
                args: vec![],
                end: message.end() as usize,
                operator: None,
            });
        }
    }

    fn enter_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.operand = None;
        if let (Some(receiver), Some(message)) = (node.receiver(), node.message_loc()) {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: message.start() as usize,
                name: node.read_name().as_slice(),
                args: vec![],
                end: message.end() as usize,
                operator: None,
            });
        }
    }

    fn enter_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'_>) {
        self.operand = None;
        if let (Some(receiver), Some(message)) = (node.receiver(), node.message_loc()) {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: message.start() as usize,
                name: node.read_name().as_slice(),
                args: vec![],
                end: message.end() as usize,
                operator: None,
            });
        }
    }

    fn enter_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'_>) {
        self.operand = None;
        if let Some(receiver) = node.receiver() {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: node.opening_loc().start() as usize,
                name: b"[]",
                args: parser_args(node.arguments(), node.block()),
                end: node.closing_loc().end() as usize,
                operator: None,
            });
        }
    }

    fn enter_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'_>) {
        self.operand = None;
        if let Some(receiver) = node.receiver() {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: node.opening_loc().start() as usize,
                name: b"[]",
                args: parser_args(node.arguments(), node.block()),
                end: node.closing_loc().end() as usize,
                operator: None,
            });
        }
    }

    fn enter_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'_>) {
        self.operand = None;
        if let Some(receiver) = node.receiver() {
            self.check(Accessor {
                csend: node.is_safe_navigation(),
                receiver,
                dot: node.call_operator_loc(),
                selector_begin: node.opening_loc().start() as usize,
                name: b"[]",
                args: parser_args(node.arguments(), node.block()),
                end: node.closing_loc().end() as usize,
                operator: None,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(String, String, Vec<(usize, usize, String)>)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let mut out: Vec<_> = check(&source, &NodeIndex::build(&parse.node()), false)
            .into_iter()
            .map(|o| {
                let edits = o
                    .corrector
                    .as_ref()
                    .unwrap()
                    .as_replacements()
                    .into_iter()
                    .map(|(b, e, t)| (b, e, String::from_utf8(t).unwrap()))
                    .collect();
                (src[o.begin..o.end].to_string(), o.message, edits)
            })
            .collect();
        out.sort();
        out
    }

    #[test]
    fn basic_shapes() {
        let r = run("[2, 1].sort.first\n");
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].0, "sort.first");
        assert_eq!(r[0].1, "Use `min` instead of `sort...first`.");
        let r = run("a.sort_by(&:x)[-1]\n");
        assert_eq!(r[0].1, "Use `max_by` instead of `sort_by...[-1]`.");
        assert_eq!(run("a.sort { |x| x }.at(0)\n")[0].0, "sort { |x| x }.at(0)");
        assert!(run("a.sort_by.first\na.sort(&b).first\na.sort[1]\n").is_empty());
        assert!(run("a&.sort_by(&:x)[0]\n").is_empty());
        assert_eq!(run("a&.sort_by(&:x).last\n").len(), 1);
        assert_eq!(run("a.sort.first += 1\na.sort[0] ||= 2\n").len(), 2);
    }

    #[test]
    fn logical_operator() {
        let r = run("x || a.sort.first\n");
        assert_eq!(
            r[0].2,
            vec![
                (2, 4, String::new()),
                (7, 11, "min".into()),
                (11, 11, " ||".into()),
                (11, 17, String::new())
            ]
        );
    }

    #[test]
    fn kept_apart() {
        assert!(run("a.sort # c\n  .first + 1\n").is_empty());
        assert_eq!(run("a.sort # c\n  .first\n").len(), 1);
        assert_eq!(run("a.sort\n  .first + 1\n").len(), 1);
    }
}
