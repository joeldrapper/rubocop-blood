//! `Style/CombinableDefined`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works in `on_and`, called for every `and` node
//! (`&&` and `and`; a Prism `AndNode` each), nested ones included:
//!
//! * `terms`: every descendant whose parent is an `and` and that is not an
//!   `and` itself, in pre-order, at any depth (so also the operands of an
//!   `and` nested inside a term). All of them must be `defined?` nodes.
//! * `defined_calls`: each term's argument that is a `const`
//!   (`ConstantReadNode`/`ConstantPathNode`) or a `send`/`csend` (a
//!   `CallNode` without a literal block).
//! * `namespaces`: each such argument's `namespace` (a constant's scope:
//!   `cbase` for `::Foo`, none for `Foo`) or `receiver` (a call's).
//! * A call that is (Parser `==`, [`ParserEq`]) one of the namespaces gets an
//!   offense at the `and` node. Every offense of one `and` has the same
//!   range, so only the first call's is kept (with its correction).
//!
//! The correction removes the call's `defined?` term with the operator next
//! to it, found by scanning `buffer.source` for `&&`/`and` (forward from a
//! left operand's end, backward from a right operand's start), then any
//! spaces and tabs after the range. Quirks reproduced:
//!
//! * the scan matches `and` anywhere, so a comment between the term and its
//!   operator (`# handle`) or a word before it (`standard`) is where the
//!   removal starts or ends;
//! * whether a term is the right operand is Parser `==` with the parent's
//!   last child, so a left operand equal to the right one scans backward
//!   from its start; before the file's start Ruby's negative indices wrap to
//!   its end, and the negative range makes `corrector.remove` raise
//!   `IndexError` (as does an operator found at offset 0). The corrector
//!   block runs on every enabled offense, so this is a cop error in every
//!   run: we report it and add no offense for that `and`.

use super::util::{ParserEq, literal_block};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{AndNode, Node, Visit};

pub const COP_NAME: &str = "Style/CombinableDefined";
pub const COP: super::Cop = super::Cop {
    native: Some(&CombinableDefined),
    status: super::Status::Verified,
    notes: "zero diffs: spec corpus, 5 repos src/default, full rubocop spec suite, -a/-A on the repos and the mini corpus (cop has no options); adversarial inputs on the Parser (Ruby 2.7) and Prism (Ruby 3.4) paths, offenses, -a/-A output and cop errors (CRLF, Latin-1, Shift_JIS, binary, heredocs, `&.`, `::`, `self::`, block/numblock/itblock and block-pass arguments, nested parenthesized `and`s, disable directives); quirks reproduced: the operator scan matches `and` inside comments and words, a left operand equal to the right one is removed as a right operand (wrapping around the file, `IndexError` cop error)",
};

const MSG: &str = "Combine nested `defined?` calls.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct CombinableDefined;

impl super::NativeCop for CombinableDefined {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity` and `AutoCorrect` are the runner's.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let buffer = file.source.buffer_source();
        let mut v = Checker {
            file,
            buffer: buffer
                .as_ref()
                .map_or(&file.source.raw[..], |(b, _)| &b[..]),
            map: buffer.as_ref().map(|(_, m)| &m[..]),
            binary: enc.is_binary(),
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// One `defined?` term: the node and the last child of the `and` it is an
/// operand of.
struct Term<'pr> {
    defined: Node<'pr>,
    parent_last: Node<'pr>,
}

/// `terms(node)`: the non-`and` operands of `node` and of every `and`
/// below it, in pre-order.
struct Terms<'pr> {
    terms: Vec<Term<'pr>>,
}

impl<'pr> Visit<'pr> for Terms<'pr> {
    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        // Pre-order: each operand, then what is below it.
        for left in [true, false] {
            let child = if left { node.left() } else { node.right() };
            if child.as_and_node().is_none() {
                self.terms.push(Term {
                    defined: if left { node.left() } else { node.right() },
                    parent_last: node.right(),
                });
            }
            self.visit(&child);
        }
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    /// `buffer.source` (UTF-8, CRLF as LF).
    buffer: &'a [u8],
    /// Raw offset of each byte of `buffer` (and its end), when it is not
    /// `raw`.
    map: Option<&'a [u32]>,
    /// Ruby indexes the buffer by byte (ASCII-8BIT) rather than by character.
    binary: bool,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

/// Where the correction of an offense ended up.
enum Removal {
    /// Raw byte range to remove.
    Range(usize, usize),
    /// `IndexError` from `check_range_validity`, with its message.
    IndexError(String),
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_and_node(&mut self, node: &AndNode<'pr>) {
        self.on_and(node);
        ruby_prism::visit_and_node(self, node);
    }
}

impl Checker<'_, '_> {
    fn on_and(&mut self, node: &AndNode<'_>) {
        let mut t = Terms { terms: vec![] };
        t.visit_and_node(node);
        if !t
            .terms
            .iter()
            .all(|t| t.defined.as_defined_node().is_some())
        {
            return;
        }
        // `defined_calls`: (the call's Parser form, its term).
        let calls: Vec<(Node<'_>, &Term<'_>)> = t
            .terms
            .iter()
            .filter_map(|term| {
                let subject = term.defined.as_defined_node()?.value();
                let call = subject.as_constant_read_node().is_some()
                    || subject.as_constant_path_node().is_some()
                    || subject
                        .as_call_node()
                        .is_some_and(|c| literal_block(&c).is_none());
                call.then_some((subject, term))
            })
            .collect();
        // `namespaces`.
        let namespaces: Vec<Vec<u8>> = calls
            .iter()
            .filter_map(|(call, _)| {
                if let Some(c) = call.as_constant_path_node() {
                    Some(match c.parent() {
                        Some(p) => self.eq.sexp(&p),
                        None => b"(cbase)".to_vec(),
                    })
                } else if let Some(c) = call.as_call_node() {
                    c.receiver().map(|r| self.eq.sexp(&r))
                } else {
                    None
                }
            })
            .collect();
        let Some((_, term)) = calls
            .iter()
            .find(|(call, _)| namespaces.contains(&self.eq.sexp(call)))
        else {
            return;
        };
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            ..Default::default()
        };
        match self.removal(term) {
            Removal::Range(b, e) => {
                offense.correctable = true;
                offense.edits = vec![Edit {
                    begin: b,
                    end: e,
                    replacement: vec![],
                    replacement_json: None,
                }];
            }
            // The corrector block, which raises, only runs for an enabled
            // offense; the runner marks a disabled one itself.
            Removal::IndexError(message) => {
                if self.file.enabled_lines(COP_NAME, begin, end) {
                    let (line, column) = self.file.source.line_index().line_col(begin);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(column as u64),
                        class: "IndexError".into(),
                        message,
                    });
                    return;
                }
            }
        }
        self.offenses.push(offense);
    }

    /// Buffer offset of a raw offset.
    fn to_buffer(&self, raw: usize) -> usize {
        match self.map {
            None => raw,
            Some(m) => m.partition_point(|&r| (r as usize) < raw),
        }
    }

    fn to_raw(&self, buf: usize) -> usize {
        match self.map {
            None => buf,
            Some(m) => m[buf] as usize,
        }
    }

    /// Ruby's character offset of a buffer byte offset.
    fn chars(&self, buf: usize) -> usize {
        if self.binary {
            buf
        } else {
            self.buffer[..buf]
                .iter()
                .filter(|&&b| (b & 0xC0) != 0x80)
                .count()
        }
    }

    /// The start of the character before buffer offset `buf` (> 0).
    fn prev_char(&self, buf: usize) -> usize {
        let mut p = buf - 1;
        if !self.binary {
            while p > 0 && (self.buffer[p] & 0xC0) == 0x80 {
                p -= 1;
            }
        }
        p
    }

    /// `remove_term`: the range `lhs_range_to_remove` or
    /// `rhs_range_to_remove` gives, after `range_with_surrounding_space`.
    fn removal(&self, term: &Term<'_>) -> Removal {
        let src = self.buffer;
        let loc = term.defined.location();
        let tb = self.to_buffer(loc.start() as usize);
        let te = self.to_buffer(loc.end() as usize);
        let is_op = |s: &[u8]| s.starts_with(b"&&") || s.starts_with(b"and");
        let last = self.eq.sexp(&term.defined) == self.eq.sexp(&term.parent_last);
        let begin = if last {
            // `pos -= 1 until source[pos, 3].start_with?(*OPERATORS)`.
            let found = (0..=tb).rev().find(|&p| is_op(&src[p..]));
            match found {
                Some(p) if p > 0 => Ok(self.prev_char(p)),
                Some(_) => Err(-1),
                None => {
                    // Negative positions count from the end of the source.
                    let Some(p) = (0..src.len()).rev().find(|&p| is_op(&src[p..])) else {
                        // `nil.start_with?` (the and's operator is always
                        // there, so this cannot happen).
                        return Removal::Range(loc.start() as usize, loc.start() as usize);
                    };
                    let from_end = self.chars(src.len()) - self.chars(p);
                    Err(-(from_end as i64) - 1)
                }
            }
        } else {
            Ok(tb)
        };
        let mut end = if last {
            te
        } else {
            // `pos += 1 until source[..pos].end_with?(*OPERATORS)`.
            let mut pos = te;
            while pos < src.len()
                && !(src[..=pos].ends_with(b"&&") || src[..=pos].ends_with(b"and"))
            {
                pos += 1;
            }
            (pos + 1).min(src.len())
        };
        while matches!(src.get(end), Some(b' ' | b'\t')) {
            end += 1;
        }
        match begin {
            Ok(b) => Removal::Range(self.to_raw(b), self.to_raw(end)),
            Err(b) => Removal::IndexError(format!(
                "The range {}...{} is outside the bounds of the source",
                b,
                self.chars(end)
            )),
        }
    }
}
