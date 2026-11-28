//! `Security/IoMethods`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks, in `on_send` only (no `csend` alias),
//! every `send` named `read`, `binread`, `write`, `binwrite`, `foreach` or
//! `readlines` whose receiver's source text is exactly `IO` (so not `::IO`
//! or `Foo::IO`). It skips the send when its first argument is a `str`
//! whose `value.strip` starts with `|`, and otherwise reports the whole send
//! with ``File.<m>` is safer than `IO.<m>`.`, correcting by replacing the
//! receiver with `File`. There is no configuration.
//!
//! Parser shapes over Prism:
//!
//! * `send` nodes: non-safe-navigation `CallNode`s (`.` or `::`), plus the
//!   argument-less sends Parser builds for `IO.read op= v` (`Call*WriteNode`,
//!   ranging from the receiver to the selector). Multiple-assignment targets
//!   are `read=`-style sends, which never match.
//! * The offense range is the Parser `send`: without a literal block (Parser
//!   wraps it in a `block`), with a `&blk` (a Parser argument, so the first
//!   argument then is a `block_pass`, never a `str`).
//! * A `str` is a `StringNode` (including `?|` and single-line heredocs)
//!   that Parser does not split into a `dstr` of per-line `str`s (a literal
//!   spanning source lines, e.g. `"\n|x"`, is a `dstr` and so is reported);
//!   `__FILE__` is a `str` too, but a path never starts with `|`.
//! * `String#strip` drops leading NUL and ASCII whitespace. On a UTF-8
//!   value with an invalid byte it raises: `ArgumentError` when the first
//!   character it stops at is invalid (`lstrip_offset`), otherwise
//!   `Encoding::CompatibilityError` (`rstrip_offset` checks the coderange),
//!   both `invalid byte sequence in UTF-8`; that is recorded as a cop error
//!   at the send and no offense is added. A binary file's values are
//!   ASCII-8BIT and never raise. In a file Parser transcodes to UTF-8,
//!   escapes keep their bytes and literal characters become valid UTF-8: a
//!   literal whose source is ASCII is checked as in a UTF-8 file, one with
//!   non-ASCII source is taken as valid (an invalid `\x` escape next to a
//!   literal non-ASCII character in such a file is not reproduced).

use super::util::{offense, parser_sexp, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Security/IoMethods";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IoMethods),
    notes: "0 diffs: spec corpus, 10 corpus variants, -a/-A (corpus + spec minicorpus), fixtures for csend/::IO/Foo::IO/op-asgn/block-pass/heredocs/dstr/?|/CRLF/_1/it/directives, invalid UTF-8/ISO-8859-1/binary strings (cop errors match)",
};

pub struct IoMethods;

struct Cfg;

const METHODS: &[&[u8]] = &[
    b"read",
    b"binread",
    b"write",
    b"binwrite",
    b"foreach",
    b"readlines",
];

impl super::NativeCop for IoMethods {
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
        let enc = file.source.encoding();
        let mut w = Walker {
            file,
            binary: enc.is_binary(),
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// String values are ASCII-8BIT, so `strip` never raises.
    binary: bool,
    /// Parser transcodes the file to UTF-8.
    transcoded: bool,
    offenses: Vec<Offense>,
}

/// What `argument.value.strip.start_with?('|')` does.
enum Strip {
    Pipe,
    Other,
    /// The exception class `strip` raises.
    Raises(&'static str),
}

/// `String#strip` then `start_with?('|')` on a string value.
fn strip_pipe(value: &[u8], utf8: bool) -> Strip {
    let lead = value
        .iter()
        .position(|&b| !matches!(b, 0 | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' '))
        .unwrap_or(value.len());
    if utf8 && let Err(e) = std::str::from_utf8(&value[lead..]) {
        return Strip::Raises(if e.valid_up_to() == 0 {
            "ArgumentError"
        } else {
            "Encoding::CompatibilityError"
        });
    }
    if value.get(lead) == Some(&b'|') {
        Strip::Pipe
    } else {
        Strip::Other
    }
}

/// Whether a string opening (`"`, `%Q(`, `<<~X`...) unescapes like a
/// double-quoted string.
fn interpolating(opening: &[u8]) -> bool {
    match opening {
        [b'\'', ..] => false,
        [b'%', b'q' | b'w' | b'i', ..] => false,
        [b'<', b'<', rest @ ..] => {
            let rest = match rest {
                [b'~' | b'-', r @ ..] => r,
                r => r,
            };
            !rest.starts_with(b"'")
        }
        _ => true,
    }
}

/// A valid UTF-8 stand-in for one transcoded literal non-ASCII character
/// (in a literal without escapes).
const PLACEHOLDER: &[u8] = "\u{e9}".as_bytes();

/// Replaces each run of non-ASCII bytes with a valid UTF-8 placeholder.
fn placeholder_literals(value: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(value.len());
    let mut in_run = false;
    for &b in value {
        if b.is_ascii() {
            out.push(b);
            in_run = false;
        } else if !in_run {
            out.extend_from_slice(PLACEHOLDER);
            in_run = true;
        }
    }
    out
}

/// Parser's value of an interpolating literal in a transcoded file: its
/// transcoded (UTF-8) source, delimiters and all, unescaped by Prism, so
/// literal characters are valid UTF-8 and escaped bytes stay as they are.
/// `None` if the rebuilt literal does not parse back to one string.
fn transcoded_value(opening: &[u8], text: &[u8], closing: &[u8]) -> Option<Vec<u8>> {
    let mut src = Vec::with_capacity(opening.len() + text.len() + closing.len() + 1);
    src.extend_from_slice(opening);
    if opening.starts_with(b"<<") {
        src.push(b'\n');
    }
    src.extend_from_slice(text);
    src.extend_from_slice(closing);
    let result = ruby_prism::parse(&src);
    let stmts = result.node().as_program_node()?.statements();
    let mut body = stmts.body().iter();
    let first = body.next()?;
    if body.next().is_some() {
        return None;
    }
    Some(first.as_string_node()?.unescaped().to_vec())
}

impl Walker<'_, '_> {
    /// `on_send` for a send `name` on `receiver` spanning `range`.
    fn check(
        &mut self,
        name: &[u8],
        receiver: Option<Node<'_>>,
        first_arg: Option<Node<'_>>,
        range: (usize, usize),
    ) {
        if !METHODS.contains(&name) {
            return;
        }
        let Some(receiver) = receiver else { return };
        let rloc = receiver.location();
        if rloc.as_slice() != b"IO" {
            return;
        }
        if let Some(arg) = &first_arg
            && let Some(s) = arg.as_string_node()
            && !parser_sexp(&self.file.source.raw, arg).starts_with(b"(dstr")
        {
            // Parser's value is Prism's (in UTF-8) unless literal non-ASCII
            // characters were transcoded: those become valid UTF-8, while
            // bytes from escapes stay as they are.
            let content = s.content_loc().as_slice();
            let transcoded;
            let value = if self.transcoded && !content.is_ascii() {
                let opening = s.opening_loc().map(|l| l.as_slice()).unwrap_or(b"");
                if interpolating(opening) {
                    // Scan the transcoded (UTF-8) text, so that a multibyte
                    // character's ASCII-valued trail byte (Shift_JIS `ソ` is
                    // 0x83 0x5C) is never read as a backslash.
                    let loc = s.content_loc();
                    let text = self
                        .file
                        .source
                        .text(loc.start() as usize, loc.end() as usize);
                    let closing = s.closing_loc().map(|l| l.as_slice()).unwrap_or(b"");
                    transcoded = transcoded_value(opening, text.as_bytes(), closing)
                        .unwrap_or_else(|| placeholder_literals(s.unescaped()));
                    &transcoded[..]
                } else {
                    // Only `\\` and `\'` escapes: every byte is literal.
                    transcoded = placeholder_literals(s.unescaped());
                    &transcoded[..]
                }
            } else {
                s.unescaped()
            };
            match strip_pipe(value, !self.binary) {
                Strip::Pipe => return,
                Strip::Other => {}
                Strip::Raises(class) => {
                    let (line, column) = self.file.source.line_index().line_col(range.0);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(column as u64),
                        class: class.into(),
                        message: "invalid byte sequence in UTF-8".into(),
                    });
                    return;
                }
            }
        }
        let name = String::from_utf8_lossy(name);
        let edit = Edit {
            begin: rloc.start() as usize,
            end: rloc.end() as usize,
            replacement: b"File".to_vec(),
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("`File.{name}` is safer than `IO.{name}`."),
            range.0,
            range.1,
            Some(vec![edit]),
        ));
    }

    /// The send inside `recv.name op= value`.
    fn op_asgn(
        &mut self,
        name: &[u8],
        receiver: Option<Node<'_>>,
        call_op: Option<ruby_prism::Location<'_>>,
        message: Option<ruby_prism::Location<'_>>,
    ) {
        if call_op.is_some_and(|l| l.as_slice() == b"&.") {
            return;
        }
        let (Some(r), Some(m)) = (receiver.as_ref(), message) else {
            return;
        };
        let range = (r.location().start() as usize, m.end() as usize);
        self.check(name, receiver, None, range);
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation() {
            let first = node
                .arguments()
                .and_then(|a| a.arguments().iter().next())
                .or_else(|| {
                    node.block()
                        .filter(|b| b.as_block_argument_node().is_some())
                });
            self.check(
                node.name().as_slice(),
                node.receiver(),
                first,
                send_range(node),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.op_asgn(
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.op_asgn(
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.op_asgn(
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::{Strip, strip_pipe};

    #[test]
    fn strip_matches_ruby() {
        assert!(matches!(strip_pipe(b"\0\t |x", true), Strip::Pipe));
        assert!(matches!(strip_pipe(b"x|", true), Strip::Other));
        assert!(matches!(
            strip_pipe(b" \xff|", true),
            Strip::Raises("ArgumentError")
        ));
        assert!(matches!(
            strip_pipe(b" |\xff", true),
            Strip::Raises("Encoding::CompatibilityError")
        ));
        assert!(matches!(strip_pipe(b" |\xff", false), Strip::Pipe));
    }
}
