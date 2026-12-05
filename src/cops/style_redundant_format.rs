//! `Style/RedundantFormat`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` (no `on_csend`),
//! for `format`/`sprintf`:
//!
//! * `format_without_additional_args?`: a receiverless or `Kernel`/`::Kernel`
//!   call with exactly one Parser argument (a `&blk` counts) that is a
//!   `str`, `dstr` or `const`. Unless that string still holds a format
//!   sequence (`Utils::FormatString` over the `str` value, or over the
//!   joined values of a `dstr`'s direct `str` children), the call is
//!   replaced with the argument's source, control characters escaped as
//!   `String#dump` writes them (so a literal newline in a multi-line
//!   literal becomes `\n`, inside single quotes too).
//! * `detect_unnecessary_fields`: any receiver; the first argument is a
//!   non-heredoc Parser `str` (a literal Parser does not split into a
//!   `dstr`: one physical line, `bundler_gem_comment::is_parser_str`) and
//!   there are more arguments, none a splat or a hash holding a `**`. Every
//!   sequence of the string must find a literal argument the way upstream's
//!   `all_fields_literal?` looks for it, mutating its argument list as it
//!   does (`shift`, `delete_at` for `*` widths, positional lookups into the
//!   already-shortened list, `%%` never counted, so it always blocks).
//!   Then upstream calls `Kernel#format` itself on the arguments' Ruby
//!   values and inlines the result, quoted with the first argument's
//!   delimiters (`'` becomes `"` and `%q` becomes `%Q` when the call holds
//!   any `dstr`/`dsym`), unescaped apart from control characters.
//!
//! The Ruby side is reproduced in [`rb`]: the values `argument_value` builds
//! (`String#to_r` of a rational's source, `Complex()` of a complex's, the
//! first child's source for a `dsym`, `true`/`false` as their source text,
//! a hash of `pair.key.value => argument_value`), `Integer()`/`Float()`
//! with `exception: false`, and `rb_str_format` (sprintf.c of Ruby 3.3) for
//! `%s`, `%d`/`%i`/`%u`, `%f` (exact for integers and rationals),
//! `%{name}`/`%<name>`, `N$` and `*` with its error cases. An
//! `ArgumentError` from `format` drops the offense, as upstream rescues it;
//! the other exceptions upstream lets escape (`KeyError` for a name the
//! hash lacks, `TypeError` for a string `*` width, `ZeroDivisionError` from
//! `"1/0r".to_r`, `ArgumentError` from `Complex("1ri")` outside the
//! rescue, ...) are reported as cop errors at the call.

use super::bundler_gem_comment::gem_declaration::{is_parser_str, utf8_symbol_value, utf8_value};
use super::style_format_string_token::format_string::{FormatSequence, FormatString};
use super::util::{is_const, is_global_const, offense, parser_args, send_range, signed_numeric};
use crate::offense::{Edit, Offense, Severity};
use rb::{Crash, FmtErr, Val};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantFormat";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantFormat),
    status: super::Status::Verified,
    notes: "Verified: copdiff spec dir + repos (also -c with the cop on at 2.7, 3.4 prism, 3.4 \
            whitequark), difftest repos/spec suite, -a/-A on repos and minicorpus, 0 diffs; \
            generic options (SafeAutoCorrect, AutoCorrect false/contextual, Safe, --safe) and \
            edge files (flags, widths, N$, *, %%, Rational/Complex/Float, heredocs, CRLF, \
            iso-8859-1, binary incl. \\u escapes and message encodings) match. A width of \
            2**31-1 builds a 2 GB string on both sides (same output here; upstream can die with \
            NoMemoryError on a smaller machine).",
};

pub struct RedundantFormat;

impl super::NativeCop for RedundantFormat {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Cfg {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg {
    safe: bool,
    whitequark: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let mut c = Checker {
            src: &file.source.raw,
            source: file.source,
            path: file.path.as_os_str().as_bytes(),
            whitequark: self.whitequark,
            offenses: vec![],
            errors: vec![],
        };
        c.visit(&file.parse.node());
        let idx = file.source.line_index();
        for (at, crash) in c.errors {
            let (line, column) = idx.line_col(at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: crash.class.into(),
                message: crash.message,
            });
        }
        let mut offenses = c.offenses;
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Parser node types the cop asks about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum K {
    Str,
    Dstr,
    Sym,
    Dsym,
    Int,
    Float,
    Rational,
    Complex,
    True,
    False,
    Nil,
    Hash,
    Begin,
    Xstr,
    Other,
}

struct Checker<'a> {
    src: &'a [u8],
    source: &'a crate::source::SourceFile,
    path: &'a [u8],
    whitequark: bool,
    offenses: Vec<Offense>,
    errors: Vec<(usize, Crash)>,
}

/// Whether a symbol literal spans lines, which Parser makes a `dsym`.
fn multiline_symbol(s: &ruby_prism::SymbolNode<'_>) -> bool {
    if s.opening_loc().is_none() {
        return false;
    }
    let c = s.content_loc().as_slice();
    c.iter()
        .enumerate()
        .any(|(i, &b)| b == b'\n' && i + 1 < c.len())
}

/// Whether Parser makes a `dstr` of this node.
fn is_dstr(node: &Node<'_>) -> bool {
    node.as_interpolated_string_node().is_some()
        || (node.as_string_node().is_some() && !is_parser_str(node))
}

fn is_dsym(node: &Node<'_>) -> bool {
    node.as_interpolated_symbol_node().is_some()
        || node.as_symbol_node().is_some_and(|s| multiline_symbol(&s))
}

/// `each_descendant(:dstr, :dsym).any?` over a subtree (the node included).
struct DstrFinder {
    found: bool,
}

impl<'pr> Visit<'pr> for DstrFinder {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if is_dstr(&node) || is_dsym(&node) {
            self.found = true;
        }
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        if is_dstr(&node) || is_dsym(&node) {
            self.found = true;
        }
    }
}

/// `find_hash_value_node(hash, name).first`: the value of the first
/// `(pair (sym name) _)` in pre-order.
struct PairFinder<'pr, 'n> {
    source: &'n crate::source::SourceFile,
    name: &'n [u8],
    found: Option<Node<'pr>>,
}

impl<'pr> Visit<'pr> for PairFinder<'pr, '_> {
    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if let Some(s) = node.key().as_symbol_node()
            && !multiline_symbol(&s)
            && utf8_symbol_value(self.source, &s) == self.name
        {
            self.found = Some(node.value());
            return;
        }
        ruby_prism::visit_assoc_node(self, node);
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

impl<'a> Checker<'a> {
    fn text(&self, node: &Node<'_>) -> String {
        let l = node.location();
        self.source
            .text(l.start() as usize, l.end() as usize)
            .into_owned()
    }

    /// `node.source` as a value: the buffer's bytes (a binary source's
    /// as they are).
    fn source_bytes(&self, node: &Node<'_>) -> Vec<u8> {
        let l = node.location();
        let mut out = vec![];
        self.source
            .buffer_bytes(l.start() as usize, l.end() as usize, &mut out);
        out
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let name = call.name().as_slice();
        if name != b"format" && name != b"sprintf" {
            return;
        }
        let method = String::from_utf8_lossy(name).into_owned();
        let args = parser_args(call.arguments(), call.block());
        let receiver_ok = call
            .receiver()
            .is_none_or(|r| is_global_const(&r, &[b"Kernel"]));
        if receiver_ok
            && args.len() == 1
            && (self.kind(&args[0]) == K::Str || is_dstr(&args[0]) || is_const(&args[0])
                // Parser makes `__ENCODING__` a `const` (`Encoding::UTF_8`).
                || args[0].as_source_encoding_node().is_some())
        {
            let value = &args[0];
            if !self.string_with_format_sequence(value) {
                // A binary source's text is `ASCII-8BIT`, which the UTF-8
                // regexp of `escape_control_chars` refuses once it is not
                // ASCII.
                if self.source.encoding().is_binary() && !value.location().as_slice().is_ascii() {
                    self.errors.push((
                        send_range(call).0,
                        Crash::new(
                            "Encoding::CompatibilityError",
                            "incompatible encoding regexp match (UTF-8 regexp with ASCII-8BIT string)",
                        ),
                    ));
                    return;
                }
                let replacement = escape_control_chars(&self.text(value));
                self.add(call, &method, replacement.into_bytes(), false);
                return;
            }
        }
        if let Err(c) = self.detect_unnecessary_fields(call, &method, &args) {
            self.errors.push((send_range(call).0, c));
        }
    }

    /// `add_offense` with `format(MSG, prefer: replacement, ...)`.
    /// `escaped_binary`: the replacement is a binary source's formatted
    /// string that `escape_control_chars` rewrote, so it is `ASCII-8BIT`
    /// with its true coderange, and `format` gives an `ASCII-8BIT` message
    /// flagged 7-bit. Otherwise the replacement is ASCII, UTF-8, or
    /// `ASCII-8BIT` that Ruby still flags 7-bit (a formatted string
    /// `gsub` left alone), and the message is UTF-8 holding its bytes:
    /// broken when they are not valid UTF-8 (measured on Ruby 3.3.6).
    fn add(
        &mut self,
        call: &CallNode<'_>,
        method: &str,
        replacement: Vec<u8>,
        escaped_binary: bool,
    ) {
        let (begin, end) = send_range(call);
        let mut message = b"Use `".to_vec();
        message.extend_from_slice(&replacement);
        message.extend_from_slice(format!("` directly instead of `{method}`.").as_bytes());
        let state = if escaped_binary {
            crate::rstring::State::FORMATTED_BINARY
        } else {
            crate::rstring::State {
                enc: crate::rstring::Enc::Utf8,
                cr: None,
            }
        };
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            String::new(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        );
        o.set_message_rstr(crate::rstring::RStr::new(message, state));
        self.offenses.push(o);
    }

    /// `string_with_format_sequence?`.
    fn string_with_format_sequence(&self, node: &Node<'_>) -> bool {
        let Some(string) = self.static_string_value(node) else {
            return false;
        };
        !FormatString::new(&string).format_sequences().is_empty()
    }

    /// `static_string_value`: a `str`'s value, or the joined values of a
    /// `dstr`'s direct `str` children.
    fn static_string_value(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return Some(self.path.to_vec());
        }
        if let Some(s) = node.as_string_node() {
            // A `str`, or a multi-line literal whose `str` children join to
            // its value.
            return Some(utf8_value(self.source, &s));
        }
        let d = node.as_interpolated_string_node()?;
        let mut out = vec![];
        for part in d.parts().iter() {
            if let Some(s) = part.as_string_node()
                && is_parser_str(&part)
            {
                out.extend(utf8_value(self.source, &s));
            }
        }
        Some(out)
    }

    fn kind(&self, node: &Node<'_>) -> K {
        match node {
            Node::StringNode { .. } => {
                if is_parser_str(node) {
                    K::Str
                } else {
                    K::Dstr
                }
            }
            Node::SourceFileNode { .. } => K::Str,
            Node::InterpolatedStringNode { .. } => K::Dstr,
            Node::XStringNode { .. } | Node::InterpolatedXStringNode { .. } => K::Xstr,
            Node::SymbolNode { .. } => {
                if is_dsym(node) {
                    K::Dsym
                } else {
                    K::Sym
                }
            }
            Node::InterpolatedSymbolNode { .. } => K::Dsym,
            Node::IntegerNode { .. } | Node::SourceLineNode { .. } => K::Int,
            Node::FloatNode { .. } => K::Float,
            Node::RationalNode { .. } => K::Rational,
            Node::ImaginaryNode { .. } => K::Complex,
            Node::TrueNode { .. } => K::True,
            Node::FalseNode { .. } => K::False,
            Node::NilNode { .. } => K::Nil,
            Node::HashNode { .. } | Node::KeywordHashNode { .. } => K::Hash,
            Node::ParenthesesNode { .. } => K::Begin,
            Node::CallNode { .. } => {
                let c = node.as_call_node().unwrap();
                if self.whitequark
                    && let Some(n) = signed_numeric(&c)
                {
                    return self.kind(&n);
                }
                K::Other
            }
            _ => K::Other,
        }
    }

    /// The children of a Parser `begin` (a `ParenthesesNode`).
    fn begin_children<'pr>(&self, node: &Node<'pr>) -> Vec<Node<'pr>> {
        let Some(p) = node.as_parentheses_node() else {
            return vec![];
        };
        match p.body() {
            None => vec![],
            Some(b) => match b.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![b],
            },
        }
    }

    fn detect_unnecessary_fields(
        &mut self,
        call: &CallNode<'_>,
        method: &str,
        args: &[Node<'_>],
    ) -> Result<(), Crash> {
        let Some(first) = args.first() else {
            return Ok(());
        };
        // `__FILE__` is a `str` too (its value the path); it has no
        // `loc.begin`, so `quote` raises if the call gets that far.
        let (s, string) = if first.as_source_file_node().is_some() {
            (None, self.path.to_vec())
        } else {
            let Some(s) = first.as_string_node() else {
                return Ok(());
            };
            if !is_parser_str(first)
                || s.opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            {
                return Ok(());
            }
            let string = utf8_value(self.source, &s);
            (Some(s), string)
        };
        let arguments = &args[1..];
        if arguments.is_empty() || splatted_arguments(args) {
            return Ok(());
        }
        self.register_all_fields_literal(call, method, s.as_ref(), &string, arguments)
    }

    fn register_all_fields_literal(
        &mut self,
        call: &CallNode<'_>,
        method: &str,
        first: Option<&ruby_prism::StringNode<'_>>,
        string: &[u8],
        arguments: &[Node<'_>],
    ) -> Result<(), Crash> {
        if !self.all_fields_literal(string, arguments.iter().map(dup).collect())? {
            return Ok(());
        }
        let mut values = vec![];
        for a in arguments {
            values.push(self.argument_value(a)?);
        }
        let binary = self.source.encoding().is_binary();
        let fmt_utf8 = first.is_some_and(|f| self.forced_utf8(&f.as_node())) && !string.is_ascii();
        let (formatted, utf8) = match rb::format_in(string, &values, binary, binary && fmt_utf8) {
            Ok(s) => s,
            Err(FmtErr::Arg | FmtErr::Unsupported) => return Ok(()),
            Err(FmtErr::Raise(c)) => return Err(c),
        };
        // A binary source's literals are `ASCII-8BIT`: the result is never
        // broken, and `escape_control_chars` matches its UTF-8 regexp
        // against the bytes as they are.
        let mut escaped_binary = false;
        let body = if !utf8 {
            let body = escape_control_chars_binary(&formatted);
            escaped_binary = body != formatted;
            body
        } else {
            let Ok(formatted) = String::from_utf8(formatted) else {
                return Err(Crash::new(
                    "ArgumentError",
                    "invalid byte sequence in UTF-8",
                ));
            };
            escape_control_chars(&formatted).into_bytes()
        };
        let Some(first) = first else {
            return Err(Crash::new(
                "NoMethodError",
                "undefined method `begin' for an instance of Parser::Source::Map",
            ));
        };
        let replacement = self.quote(&body, call, first);
        self.add(call, method, replacement, escaped_binary);
        Ok(())
    }

    fn all_fields_literal(
        &self,
        string: &[u8],
        mut arguments: Vec<Node<'_>>,
    ) -> Result<bool, Crash> {
        let fs = FormatString::new(string);
        let sequences = fs.format_sequences();
        if sequences.is_empty() {
            return Ok(false);
        }
        let mut count = 0;
        for sequence in sequences {
            if sequence.is_percent() {
                continue;
            }
            if self.unknown_variable_width(sequence, &arguments) {
                continue;
            }
            let hash = arguments.iter().find(|a| self.kind(a) == K::Hash).map(dup);
            let Some(argument) = self.find_argument(sequence, &mut arguments, hash) else {
                continue;
            };
            if !self.matching_argument(sequence, &argument)? {
                continue;
            }
            if (sequence.width.is_some() || sequence.precision.is_some()) && is_dstr(&argument) {
                continue;
            }
            count += 1;
        }
        Ok(sequences.len() == count)
    }

    fn unknown_variable_width(&self, sequence: &FormatSequence, arguments: &[Node<'_>]) -> bool {
        let Some(n) = sequence.variable_width_argument_number() else {
            return false;
        };
        match positional_argument(arguments, n) {
            None => true,
            Some(a) => !self.is_numeric(&a),
        }
    }

    fn find_argument<'pr>(
        &self,
        sequence: &FormatSequence,
        arguments: &mut Vec<Node<'pr>>,
        hash: Option<Node<'pr>>,
    ) -> Option<Node<'pr>> {
        if let Some(h) = hash
            && (sequence.is_annotated() || sequence.is_template())
        {
            let name = sequence.name.as_deref().unwrap_or_default();
            let mut f = PairFinder {
                source: self.source,
                name,
                found: None,
            };
            f.visit(&h);
            return f.found;
        }
        if let Some(n) = sequence.variable_width_argument_number() {
            // `arguments.delete_at(n - 1)`; `n` is 0 for `*0$` (the last).
            let i = n as i128 - 1;
            let len = arguments.len() as i128;
            let i = if i < 0 { i + len } else { i };
            if i >= 0 && i < len {
                arguments.remove(i as usize);
            }
            return shift(arguments);
        }
        if let Some(an) = &sequence.arg_number {
            return positional_argument(arguments, to_i(an));
        }
        shift(arguments)
    }

    fn matching_argument(
        &self,
        sequence: &FormatSequence,
        argument: &Node<'_>,
    ) -> Result<bool, Crash> {
        if sequence.is_template() {
            return Ok(self.acceptable(argument));
        }
        Ok(match sequence.type_byte() {
            Some(b's') => self.acceptable(argument),
            Some(b'd' | b'i' | b'u') => {
                self.is_numeric(argument) && rb::to_integer(&self.argument_value(argument)?).is_ok()
            }
            Some(b'f') => {
                self.is_numeric(argument) && rb::to_float(&self.argument_value(argument)?).is_ok()
            }
            _ => false,
        })
    }

    /// `ACCEPTABLE_LITERAL_TYPES`.
    fn acceptable(&self, node: &Node<'_>) -> bool {
        matches!(
            self.kind(node),
            K::Str
                | K::Dstr
                | K::Sym
                | K::Dsym
                | K::Int
                | K::Float
                | K::Rational
                | K::Complex
                | K::True
                | K::False
                | K::Nil
        )
    }

    fn is_numeric(&self, node: &Node<'_>) -> bool {
        matches!(
            self.kind(node),
            K::Int | K::Float | K::Rational | K::Complex | K::Str
        ) || self.rational_number(node)
            || self.complex_number(node)
    }

    /// `(send int op lit)` for `rational_number?`/`complex_number?`.
    fn int_op(&self, node: &Node<'_>, op: &[u8], lit: K) -> bool {
        let Some(c) = node.as_call_node() else {
            return false;
        };
        if c.is_safe_navigation() || c.name().as_slice() != op {
            return false;
        }
        if self.whitequark && signed_numeric(&c).is_some() {
            return false;
        }
        let Some(r) = c.receiver() else {
            return false;
        };
        let a = parser_args(c.arguments(), c.block());
        let block_ok = c
            .block()
            .is_none_or(|b| b.as_block_argument_node().is_some());
        self.kind(&r) == K::Int && block_ok && a.len() == 1 && self.kind(&a[0]) == lit
    }

    fn number_form(&self, node: &Node<'_>, op: &[u8], lit: K) -> bool {
        if self.kind(node) == lit || self.int_op(node, op, lit) {
            return true;
        }
        if self.kind(node) == K::Begin {
            let ch = self.begin_children(node);
            return ch.len() == 1 && (self.kind(&ch[0]) == lit || self.int_op(&ch[0], op, lit));
        }
        false
    }

    fn rational_number(&self, node: &Node<'_>) -> bool {
        self.number_form(node, b"/", K::Rational)
    }

    fn complex_number(&self, node: &Node<'_>) -> bool {
        self.number_form(node, b"+", K::Complex)
    }

    /// `argument_value`.
    fn argument_value(&self, node: &Node<'_>) -> Result<Val, Crash> {
        let node = if self.kind(node) == K::Begin {
            match self.begin_children(node).into_iter().next() {
                Some(c) => c,
                None => {
                    return Err(Crash::new(
                        "NoMethodError",
                        "undefined method `nil_type?' for nil",
                    ));
                }
            }
        } else {
            dup(node)
        };
        if self.kind(&node) == K::Nil {
            return Ok(Val::Nil);
        }
        let v = self.typed_argument_value(&node)?;
        if self.kind(&node) == K::Dsym {
            return Ok(v);
        }
        // A binary source's literals are `ASCII-8BIT`, but one with a `\u`
        // escape is UTF-8 (Parser forces it), which `format` keeps apart.
        Ok(match v {
            Val::Str(s) if self.forced_utf8(&node) && !s.is_ascii() => Val::UStr(s),
            Val::Sym(s) if self.forced_utf8(&node) && !s.is_ascii() => Val::USym(s),
            v => v,
        })
    }

    /// In a binary source under `parser_whitequark`: a string or symbol
    /// literal Parser makes UTF-8
    /// (a `\u` escape), or a `dstr` with such a part.
    fn forced_utf8(&self, node: &Node<'_>) -> bool {
        // Prism's translation leaves such literals `ASCII-8BIT`.
        if !self.whitequark || !self.source.encoding().is_binary() {
            return false;
        }
        if let Some(s) = node.as_string_node() {
            return s.is_forced_utf8_encoding();
        }
        if let Some(s) = node.as_symbol_node() {
            return s.is_forced_utf8_encoding();
        }
        if let Some(d) = node.as_interpolated_string_node() {
            return d.parts().iter().any(|p| self.forced_utf8(&p));
        }
        false
    }

    fn typed_argument_value(&self, node: &Node<'_>) -> Result<Val, Crash> {
        let k = self.kind(node);
        if k == K::Dsym {
            return Ok(Val::Str(self.dsym_first_child_source(node)));
        }
        if k == K::Hash {
            return self.hash_value(node);
        }
        if self.rational_number(node) {
            let (n, d) = rb::str_to_r(self.text(node).as_bytes())?;
            return Ok(Val::Rational(n, d));
        }
        if self.complex_number(node) {
            return rb::kernel_complex(self.text(node).as_bytes());
        }
        self.value_or_source(node)
    }

    /// `argument.respond_to?(:value) ? argument.value : argument.source`
    /// for what is left.
    fn value_or_source(&self, node: &Node<'_>) -> Result<Val, Crash> {
        Ok(match self.kind(node) {
            K::Str => Val::Str(self.str_value(node)),
            K::Dstr => Val::Str(self.dstr_value(node)),
            K::Sym => Val::Sym(utf8_symbol_value(
                self.source,
                &node.as_symbol_node().unwrap(),
            )),
            K::Int => Val::Int(self.int_value(node)),
            K::Float => Val::Float(self.float_value(node)),
            // `node_parts[0]`, a node: not reproduced.
            K::Xstr => Val::Opaque,
            K::Rational => {
                let (n, d) = rb::str_to_r(self.text(node).as_bytes())?;
                Val::Rational(n, d)
            }
            K::Complex => rb::kernel_complex(self.text(node).as_bytes())?,
            _ => Val::Str(self.source_bytes(node)),
        })
    }

    fn str_value(&self, node: &Node<'_>) -> Vec<u8> {
        if node.as_source_file_node().is_some() {
            return self.path.to_vec();
        }
        utf8_value(self.source, &node.as_string_node().unwrap())
    }

    /// `DstrNode#value`: the children's values, the source of the others.
    fn dstr_value(&self, node: &Node<'_>) -> Vec<u8> {
        if let Some(s) = node.as_string_node() {
            return utf8_value(self.source, &s);
        }
        let mut out = vec![];
        if let Some(d) = node.as_interpolated_string_node() {
            for part in d.parts().iter() {
                if let Some(s) = part.as_string_node() {
                    out.extend(utf8_value(self.source, &s));
                } else if part.as_interpolated_string_node().is_some() {
                    out.extend(self.dstr_value(&part));
                } else {
                    out.extend(self.source_bytes(&part));
                }
            }
        }
        out
    }

    fn int_value(&self, node: &Node<'_>) -> rb::I {
        if let Some(i) = node.as_integer_node() {
            let v = i.value();
            let (neg, digits) = v.to_u32_digits();
            return rb::I::new(neg, rb::U::from_digits(digits));
        }
        if let Some(c) = node.as_call_node()
            && let Some(n) = signed_numeric(&c)
        {
            let mut v = self.int_value(&n);
            if c.name().as_slice() == b"-@" {
                v = v.negate();
            }
            return v;
        }
        // `__LINE__`.
        let line = super::util::line0(self.source, node.location().start() as usize) + 1;
        rb::I::new(false, rb::U::from_u64(line as u64))
    }

    fn float_value(&self, node: &Node<'_>) -> f64 {
        if let Some(f) = node.as_float_node() {
            return f.value();
        }
        if let Some(c) = node.as_call_node()
            && let Some(n) = signed_numeric(&c)
        {
            let v = self.float_value(&n);
            return if c.name().as_slice() == b"-@" { -v } else { v };
        }
        0.0
    }

    /// `dsym_node.children.first.source`: Parser's first child is the first
    /// line of the first part.
    fn dsym_first_child_source(&self, node: &Node<'_>) -> Vec<u8> {
        let (begin, end) = if let Some(s) = node.as_symbol_node() {
            let c = s.content_loc();
            (c.start() as usize, c.end() as usize)
        } else {
            let d = node.as_interpolated_symbol_node().unwrap();
            let Some(first) = d.parts().iter().next() else {
                return vec![];
            };
            let l = first.location();
            if first.as_string_node().is_none() {
                return self.source_bytes(&first);
            }
            (l.start() as usize, l.end() as usize)
        };
        let mut e = end;
        if let Some(p) = self.src[begin..end].iter().position(|&b| b == b'\n')
            && begin + p + 1 < end
        {
            e = begin + p + 1;
        }
        let mut out = vec![];
        self.source.buffer_bytes(begin, e, &mut out);
        out
    }

    /// `hash_value`: `{pair.key.value => argument_value(pair.value)}`.
    fn hash_value(&self, node: &Node<'_>) -> Result<Val, Crash> {
        let elements: Vec<Node<'_>> = if let Some(h) = node.as_hash_node() {
            h.elements().iter().collect()
        } else {
            node.as_keyword_hash_node()
                .unwrap()
                .elements()
                .iter()
                .collect()
        };
        let mut pairs: Vec<(Val, Val)> = vec![];
        for e in elements {
            let Some(pair) = e.as_assoc_node() else {
                continue;
            };
            let key = pair.key();
            let key = match self.kind(&key) {
                K::Str | K::Dstr | K::Sym | K::Int | K::Float | K::Rational | K::Complex => {
                    self.value_or_source(&key)?
                }
                K::Xstr => Val::Opaque,
                _ => {
                    return Err(Crash::new(
                        "NoMethodError",
                        "undefined method `value' for an instance of RuboCop::AST::Node",
                    ));
                }
            };
            let value = pair.value();
            let value = match value.as_implicit_node() {
                Some(i) => Val::Str(self.source_bytes(&i.value())),
                None => self.argument_value(&value)?,
            };
            if let Some(slot) = pairs.iter_mut().find(|(k, _)| rb::hash_key_eq(k, &key)) {
                slot.1 = value;
            } else {
                pairs.push((key, value));
            }
        }
        Ok(Val::Hash(pairs))
    }

    /// `quote`.
    fn quote(
        &self,
        body: &[u8],
        call: &CallNode<'_>,
        first: &ruby_prism::StringNode<'_>,
    ) -> Vec<u8> {
        let text = |l: Option<ruby_prism::Location<'_>>| {
            l.map_or(String::new(), |l| {
                self.source
                    .text(l.start() as usize, l.end() as usize)
                    .into_owned()
            })
        };
        let mut start = text(first.opening_loc());
        let mut end = text(first.closing_loc());
        let mut finder = DstrFinder { found: false };
        if let Some(r) = call.receiver() {
            finder.visit(&r);
        }
        for a in parser_args(call.arguments(), call.block()) {
            finder.visit(&a);
        }
        if finder.found {
            if start == "'" {
                start = "\"".into();
                end = "\"".into();
            } else if let Some(rest) = start.strip_prefix("%q")
                && let Some(c) = rest.chars().next()
                && c != '\n'
            {
                start = format!("%Q{c}");
            }
        }
        let mut out = start.into_bytes();
        out.extend_from_slice(body);
        out.extend_from_slice(end.as_bytes());
        out
    }
}

/// `splatted_arguments?`: a `splat`, or a `hash` holding a `kwsplat`
/// (anonymous `*`/`**` are Parser's `forwarded_*`, not splats).
fn splatted_arguments(args: &[Node<'_>]) -> bool {
    args.iter().any(|a| {
        if let Some(s) = a.as_splat_node() {
            return s.expression().is_some();
        }
        let elements: Vec<Node<'_>> = if let Some(h) = a.as_hash_node() {
            h.elements().iter().collect()
        } else if let Some(h) = a.as_keyword_hash_node() {
            h.elements().iter().collect()
        } else {
            return false;
        };
        elements
            .iter()
            .any(|e| e.as_assoc_splat_node().is_some_and(|s| s.value().is_some()))
    })
}

/// A copy of a Prism node handle. Prism's node types are plain pointers
/// into the parse result (no `Drop`), but don't implement `Clone`.
fn dup<'pr>(n: &Node<'pr>) -> Node<'pr> {
    // SAFETY: `Node` holds raw pointers and a `PhantomData` tied to the
    // parse result's lifetime, and has no `Drop` impl; a bitwise copy is
    // just another handle to the same node.
    unsafe { std::ptr::read(n) }
}

fn shift<'pr>(arguments: &mut Vec<Node<'pr>>) -> Option<Node<'pr>> {
    if arguments.is_empty() {
        None
    } else {
        Some(arguments.remove(0))
    }
}

/// `positional_argument`: `arguments[number - 1] if number - 1 < size`
/// (`0$` reads `arguments[-1]`).
fn positional_argument<'pr>(arguments: &[Node<'pr>], number: u64) -> Option<Node<'pr>> {
    let index = number as i128 - 1;
    if index >= arguments.len() as i128 {
        return None;
    }
    if index < 0 {
        return arguments.last().map(dup);
    }
    arguments.get(index as usize).map(dup)
}

/// `String#to_i` of a digit string (saturating: only compared with sizes).
fn to_i(digits: &[u8]) -> u64 {
    digits.iter().fold(0u64, |acc, &b| {
        acc.saturating_mul(10).saturating_add((b - b'0') as u64)
    })
}

/// `string.gsub(/\p{Cc}/) { |s| s.dump[1..-2] }`.
/// `escape_control_chars` of an `ASCII-8BIT` string: the bytes that form
/// a control character in UTF-8 (`\p{Cc}`) are dumped byte by byte, the
/// rest (invalid sequences included) kept.
fn escape_control_chars_binary(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(s.len());
    for chunk in s.utf8_chunks() {
        for ch in chunk.valid().chars() {
            let c = ch as u32;
            if (0x80..=0x9f).contains(&c) {
                // `"\u0085".b.dump`: each byte of its UTF-8 form.
                out.extend(format!("\\xC2\\x{c:02X}").bytes());
            } else {
                out.extend(escape_control_chars(ch.encode_utf8(&mut [0; 4])).bytes());
            }
        }
        out.extend_from_slice(chunk.invalid());
    }
    out
}

fn escape_control_chars(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        let c = ch as u32;
        if c < 0x20 || (0x7f..=0x9f).contains(&c) {
            match c {
                0x07 => out.push_str("\\a"),
                0x08 => out.push_str("\\b"),
                0x09 => out.push_str("\\t"),
                0x0a => out.push_str("\\n"),
                0x0b => out.push_str("\\v"),
                0x0c => out.push_str("\\f"),
                0x0d => out.push_str("\\r"),
                0x1b => out.push_str("\\e"),
                c if c < 0x80 => out.push_str(&format!("\\x{c:02X}")),
                c => out.push_str(&format!("\\u{c:04X}")),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// The Ruby values `argument_value` builds and `Kernel#format` (Ruby 3.3's
/// `rb_str_format`) over them, for the conversions the cop lets through.
pub mod rb {
    use std::cmp::Ordering;

    /// An exception upstream does not rescue.
    #[derive(Debug, Clone, PartialEq)]
    pub struct Crash {
        pub class: &'static str,
        pub message: String,
    }

    impl Crash {
        pub fn new(class: &'static str, message: impl Into<String>) -> Crash {
            Crash {
                class,
                message: message.into(),
            }
        }
    }

    #[derive(Debug, Clone, PartialEq)]
    pub enum FmtErr {
        /// `ArgumentError` (rescued by the cop).
        Arg,
        /// Any other exception.
        Raise(Crash),
        /// Something this port does not evaluate.
        Unsupported,
    }

    fn raise<T>(class: &'static str, message: impl Into<String>) -> Result<T, FmtErr> {
        Err(FmtErr::Raise(Crash::new(class, message)))
    }

    /// A non-negative integer, base 2^32, least significant first.
    #[derive(Clone, Debug, PartialEq, Eq, Default)]
    pub struct U(Vec<u32>);

    impl U {
        pub fn zero() -> U {
            U(vec![])
        }

        pub fn from_u64(v: u64) -> U {
            U::from_digits(&[v as u32, (v >> 32) as u32])
        }

        pub fn from_digits(d: &[u32]) -> U {
            let mut u = U(d.to_vec());
            u.trim();
            u
        }

        fn trim(&mut self) {
            while self.0.last() == Some(&0) {
                self.0.pop();
            }
        }

        pub fn is_zero(&self) -> bool {
            self.0.is_empty()
        }

        pub fn mul_add(&mut self, m: u32, a: u32) {
            let mut carry = a as u64;
            for d in self.0.iter_mut() {
                let v = *d as u64 * m as u64 + carry;
                *d = v as u32;
                carry = v >> 32;
            }
            if carry > 0 {
                self.0.push(carry as u32);
            }
            self.trim();
        }

        pub fn cmp(&self, o: &U) -> Ordering {
            self.0
                .len()
                .cmp(&o.0.len())
                .then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
        }

        pub fn add(&self, o: &U) -> U {
            let n = self.0.len().max(o.0.len());
            let mut out = Vec::with_capacity(n + 1);
            let mut carry = 0u64;
            for i in 0..n {
                let v =
                    *self.0.get(i).unwrap_or(&0) as u64 + *o.0.get(i).unwrap_or(&0) as u64 + carry;
                out.push(v as u32);
                carry = v >> 32;
            }
            out.push(carry as u32);
            U::from_digits(&out)
        }

        /// `self - o`, `self >= o`.
        pub fn sub(&self, o: &U) -> U {
            let mut out = Vec::with_capacity(self.0.len());
            let mut borrow = 0i64;
            for i in 0..self.0.len() {
                let mut v = self.0[i] as i64 - *o.0.get(i).unwrap_or(&0) as i64 - borrow;
                if v < 0 {
                    v += 1 << 32;
                    borrow = 1;
                } else {
                    borrow = 0;
                }
                out.push(v as u32);
            }
            U::from_digits(&out)
        }

        pub fn mul(&self, o: &U) -> U {
            let mut out = vec![0u64; self.0.len() + o.0.len() + 1];
            for (i, &a) in self.0.iter().enumerate() {
                let mut carry = 0u64;
                for (j, &b) in o.0.iter().enumerate() {
                    let v = out[i + j] + a as u64 * b as u64 + carry;
                    out[i + j] = v & 0xffff_ffff;
                    carry = v >> 32;
                }
                let mut k = i + o.0.len();
                while carry > 0 {
                    let v = out[k] + carry;
                    out[k] = v & 0xffff_ffff;
                    carry = v >> 32;
                    k += 1;
                }
            }
            let d: Vec<u32> = out.into_iter().map(|v| v as u32).collect();
            U::from_digits(&d)
        }

        fn bits(&self) -> usize {
            match self.0.last() {
                None => 0,
                Some(&top) => (self.0.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
            }
        }

        fn bit(&self, i: usize) -> bool {
            self.0.get(i / 32).is_some_and(|&d| d >> (i % 32) & 1 == 1)
        }

        pub fn shl(&self, n: usize) -> U {
            let (words, bits) = (n / 32, n % 32);
            let mut out = vec![0u32; words];
            let mut carry = 0u32;
            for &d in &self.0 {
                if bits == 0 {
                    out.push(d);
                } else {
                    out.push((d << bits) | carry);
                    carry = d >> (32 - bits);
                }
            }
            out.push(carry);
            U::from_digits(&out)
        }

        /// `(self / d, self % d)`; `d` is not zero.
        pub fn divmod(&self, d: &U) -> (U, U) {
            let mut q = vec![0u32; self.0.len()];
            let mut r = U::zero();
            for i in (0..self.bits()).rev() {
                r = r.shl(1);
                if self.bit(i) {
                    if r.0.is_empty() {
                        r.0.push(1);
                    } else {
                        r.0[0] |= 1;
                    }
                }
                if r.cmp(d) != Ordering::Less {
                    r = r.sub(d);
                    q[i / 32] |= 1 << (i % 32);
                }
            }
            (U::from_digits(&q), r)
        }

        pub fn gcd(a: &U, b: &U) -> U {
            let (mut a, mut b) = (a.clone(), b.clone());
            while !b.is_zero() {
                let r = a.divmod(&b).1;
                a = b;
                b = r;
            }
            a
        }

        pub fn pow10(n: u64) -> U {
            let mut u = U::from_u64(1);
            for _ in 0..n {
                u.mul_add(10, 0);
            }
            u
        }

        pub fn to_u64(&self) -> Option<u64> {
            match self.0.len() {
                0 => Some(0),
                1 => Some(self.0[0] as u64),
                2 => Some(self.0[0] as u64 | (self.0[1] as u64) << 32),
                _ => None,
            }
        }

        pub fn to_dec(&self) -> String {
            if self.is_zero() {
                return "0".into();
            }
            let mut mag = self.0.clone();
            let mut chunks = vec![];
            while !mag.is_empty() {
                let mut rem = 0u64;
                for d in mag.iter_mut().rev() {
                    let cur = (rem << 32) | *d as u64;
                    *d = (cur / 1_000_000_000) as u32;
                    rem = cur % 1_000_000_000;
                }
                while mag.last() == Some(&0) {
                    mag.pop();
                }
                chunks.push(rem);
            }
            let mut s = chunks.last().unwrap().to_string();
            for c in chunks.iter().rev().skip(1) {
                s.push_str(&format!("{c:09}"));
            }
            s
        }

        pub fn to_f64(&self) -> f64 {
            self.to_dec().parse().unwrap_or(f64::INFINITY)
        }
    }

    /// A Ruby Integer.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct I {
        pub neg: bool,
        pub mag: U,
    }

    impl I {
        pub fn new(neg: bool, mag: U) -> I {
            I {
                neg: neg && !mag.is_zero(),
                mag,
            }
        }

        pub fn negate(self) -> I {
            I::new(!self.neg, self.mag)
        }

        pub fn to_dec(&self) -> String {
            let s = self.mag.to_dec();
            if self.neg { format!("-{s}") } else { s }
        }

        /// `Float#to_i` of a finite float.
        pub fn from_f64_trunc(f: f64) -> I {
            let t = f.trunc();
            if t == 0.0 {
                return I::new(false, U::zero());
            }
            let bits = t.abs().to_bits();
            let exp = ((bits >> 52) & 0x7ff) as i64;
            let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
            let e = exp - 1075;
            let mag = if e >= 0 {
                U::from_u64(mant).shl(e as usize)
            } else {
                U::from_u64(mant >> (-e).min(63))
            };
            I::new(t < 0.0, mag)
        }

        pub fn to_f64(&self) -> f64 {
            let m = self.mag.to_f64();
            if self.neg { -m } else { m }
        }

        /// The value as an `int` (`NUM2INT`).
        fn to_c_int(&self) -> Option<i64> {
            let m = self.mag.to_u64()?;
            let v = if self.neg { -(m as i128) } else { m as i128 };
            (i32::MIN as i128..=i32::MAX as i128)
                .contains(&v)
                .then_some(v as i64)
        }
    }

    /// A part of a `Complex` (`Complex()` of a literal's source).
    #[derive(Clone, Debug, PartialEq)]
    pub enum Num {
        Int(I),
        Float(f64),
    }

    #[derive(Clone, Debug, PartialEq)]
    pub enum Val {
        Nil,
        /// `true`/`false` (the cop passes their source text, a String;
        /// these are for the unit tests of `format`).
        #[cfg_attr(not(test), allow(dead_code))]
        True,
        #[cfg_attr(not(test), allow(dead_code))]
        False,
        Str(Vec<u8>),
        Sym(Vec<u8>),
        /// A UTF-8 string or symbol of a binary source (one with a `\u`
        /// escape), not ASCII; the others are in the source's encoding.
        UStr(Vec<u8>),
        USym(Vec<u8>),
        Int(I),
        Float(f64),
        /// Numerator and positive denominator, reduced.
        Rational(I, U),
        Complex(Num, Num),
        Hash(Vec<(Val, Val)>),
        /// A value this port does not model.
        Opaque,
    }

    /// `Hash` key equality (`eql?`) for literal keys.
    pub fn hash_key_eq(a: &Val, b: &Val) -> bool {
        match (a, b) {
            (Val::Float(x), Val::Float(y)) => {
                x.to_bits() == y.to_bits() || (*x == 0.0 && *y == 0.0)
            }
            (Val::Opaque, _) | (_, Val::Opaque) => false,
            _ => a == b,
        }
    }

    fn rb_space(b: u8) -> bool {
        matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
    }

    fn digit_value(b: u8) -> Option<u32> {
        match b {
            b'0'..=b'9' => Some((b - b'0') as u32),
            b'a'..=b'z' => Some((b - b'a') as u32 + 10),
            b'A'..=b'Z' => Some((b - b'A') as u32 + 10),
            _ => None,
        }
    }

    /// `Integer(str)` (`rb_str_to_inum(str, 0, TRUE)`), `None` where it
    /// raises.
    pub fn parse_integer(s: &[u8]) -> Option<I> {
        if s.contains(&0) {
            return None;
        }
        let n = s.len();
        let mut i = 0;
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        let mut neg = false;
        if i < n && (s[i] == b'+' || s[i] == b'-') {
            neg = s[i] == b'-';
            i += 1;
        }
        let mut base = 10;
        if i + 1 < n && s[i] == b'0' {
            match s[i + 1] {
                b'x' | b'X' => {
                    base = 16;
                    i += 2;
                }
                b'b' | b'B' => {
                    base = 2;
                    i += 2;
                }
                b'o' | b'O' => {
                    base = 8;
                    i += 2;
                }
                b'd' | b'D' => {
                    base = 10;
                    i += 2;
                }
                _ => base = 8,
            }
        }
        // Squeeze preceding zeros (and single underscores between them).
        if i < n && s[i] == b'0' && n - i != 1 {
            let mut us = 0;
            let mut j = i + 1;
            while j < n {
                let c = s[j];
                if c == b'_' {
                    us += 1;
                    if us >= 2 {
                        break;
                    }
                } else {
                    us = 0;
                    if c != b'0' {
                        break;
                    }
                }
                j += 1;
            }
            if j >= n || rb_space(s[j]) {
                j -= 1;
            }
            i = j;
        }
        match s.get(i).and_then(|&b| digit_value(b)) {
            Some(d) if d < base => {}
            _ => return None,
        }
        let mut mag = U::zero();
        let mut nondigit = false;
        while i < n {
            let c = s[i];
            if c == b'_' {
                if nondigit {
                    return None;
                }
                nondigit = true;
                i += 1;
                continue;
            }
            match digit_value(c) {
                Some(d) if d < base => {
                    mag.mul_add(base, d);
                    nondigit = false;
                }
                _ => break,
            }
            i += 1;
        }
        if nondigit {
            return None;
        }
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        (i == n).then(|| I::new(neg, mag))
    }

    /// Digits with single underscores between them, from `i`; returns the
    /// digits and the end.
    fn digits_us(s: &[u8], mut i: usize, hex: bool) -> Option<(Vec<u8>, usize)> {
        let is_d = |b: u8| {
            if hex {
                b.is_ascii_hexdigit()
            } else {
                b.is_ascii_digit()
            }
        };
        if !s.get(i).is_some_and(|&b| is_d(b)) {
            return None;
        }
        let mut out = vec![];
        while i < s.len() {
            if is_d(s[i]) {
                out.push(s[i]);
                i += 1;
            } else if s[i] == b'_' && s.get(i + 1).is_some_and(|&b| is_d(b)) {
                i += 1;
            } else {
                break;
            }
        }
        Some((out, i))
    }

    /// `ldexp(x, n)`: exact, except for one round-half-even step where the
    /// result is subnormal (musl's `scalbn`).
    fn ldexp(mut x: f64, mut n: i64) -> f64 {
        let p2 = |e: i64| f64::from_bits(((0x3ff + e) as u64) << 52);
        if n > 1023 {
            x *= p2(1023);
            n -= 1023;
            if n > 1023 {
                x *= p2(1023);
                n -= 1023;
                n = n.min(1023);
            }
        } else if n < -1022 {
            // Stay normal (the extra 2**53) so that only the last step rounds.
            x *= p2(-1022) * p2(53);
            n += 1022 - 53;
            if n < -1022 {
                x *= p2(-1022) * p2(53);
                n += 1022 - 53;
                n = n.max(-1022);
            }
        }
        x * p2(n)
    }

    /// `Float(str)` (`rb_cstr_to_dbl(str, TRUE)`), `None` where it raises.
    pub fn parse_float(s: &[u8]) -> Option<f64> {
        if s.contains(&0) {
            return None;
        }
        let n = s.len();
        let mut i = 0;
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        let mut neg = false;
        if i < n && (s[i] == b'+' || s[i] == b'-') {
            neg = s[i] == b'-';
            i += 1;
        }
        let value;
        if i + 1 < n && s[i] == b'0' && (s[i + 1] == b'x' || s[i + 1] == b'X') {
            i += 2;
            let (int, e) = digits_us(s, i, true)?;
            i = e;
            // `ruby_strtod`'s hex branch: the digits are summed into a
            // double one at a time (each addition rounding), then scaled by
            // `ldexp`, which rounds once more where the result is subnormal.
            let mut adj = 0f64;
            let mut aadj = 1f64;
            let mut nd0: i64 = -4;
            let lead = int.iter().position(|&b| b != b'0').unwrap_or(int.len());
            for &b in &int[lead..] {
                adj += aadj * digit_value(b)? as f64;
                nd0 += 4;
                aadj /= 16.0;
            }
            let has_frac = i < n && s[i] == b'.';
            if has_frac {
                let (f, e) = digits_us(s, i + 1, true)?;
                i = e;
                let mut f = &f[..];
                if nd0 < 0 {
                    let z = f.iter().position(|&b| b != b'0').unwrap_or(f.len());
                    nd0 -= 4 * z as i64;
                    f = &f[z..];
                }
                for &b in f {
                    adj += aadj * digit_value(b)? as f64;
                    aadj /= 16.0;
                    if aadj == 0.0 {
                        break;
                    }
                }
            }
            if i < n && (s[i] == b'p' || s[i] == b'P') {
                i += 1;
                let mut dsign = 1;
                if i < n && (s[i] == b'+' || s[i] == b'-') {
                    dsign = if s[i] == b'-' { -1 } else { 1 };
                    i += 1;
                }
                let (d, e) = digits_us(s, i, false)?;
                i = e;
                // The exponent stops growing once it is out of range.
                let mut nd: i64 = 0;
                for &c in &d {
                    nd = nd * 10 + (c - b'0') as i64;
                    if nd + dsign * nd0 > 2095 {
                        break;
                    }
                }
                nd0 += nd * dsign;
            } else if has_frac {
                return None;
            }
            value = ldexp(adj, nd0);
        } else {
            let mut text = String::new();
            if i < n && s[i] == b'.' {
                text.push('0');
            } else {
                let (d, e) = digits_us(s, i, false)?;
                text.push_str(std::str::from_utf8(&d).ok()?);
                i = e;
            }
            if i < n && s[i] == b'.' {
                let (d, e) = digits_us(s, i + 1, false)?;
                text.push('.');
                text.push_str(std::str::from_utf8(&d).ok()?);
                i = e;
            }
            if i < n && (s[i] == b'e' || s[i] == b'E') {
                i += 1;
                text.push('e');
                if i < n && (s[i] == b'+' || s[i] == b'-') {
                    text.push(s[i] as char);
                    i += 1;
                }
                let (d, e) = digits_us(s, i, false)?;
                text.push_str(std::str::from_utf8(&d).ok()?);
                i = e;
            }
            value = text.parse::<f64>().ok()?;
        }
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        (i == n).then_some(if neg { -value } else { value })
    }

    /// `read_num` of `String#to_r`: digits, `.digits`, an exponent; the
    /// value as `num * 10**exp`.
    fn read_num(s: &[u8], i: &mut usize) -> Option<(U, i64)> {
        let n = s.len();
        let mut num = U::zero();
        let mut exp: i64 = 0;
        let mut ok = false;
        if *i < n && s[*i] != b'.' {
            let (d, e) = digits_us(s, *i, false)?;
            for b in d {
                num.mul_add(10, (b - b'0') as u32);
            }
            *i = e;
            ok = true;
        }
        if *i < n && s[*i] == b'.' {
            *i += 1;
            let Some((d, e)) = digits_us(s, *i, false) else {
                return Some((num, exp));
            };
            for &b in &d {
                num.mul_add(10, (b - b'0') as u32);
            }
            exp -= d.len() as i64;
            *i = e;
            ok = true;
        }
        if ok && *i + 1 < n && (s[*i] == b'e' || s[*i] == b'E') {
            *i += 1;
            let mut eneg = false;
            if *i < n && (s[*i] == b'+' || s[*i] == b'-') {
                eneg = s[*i] == b'-';
                *i += 1;
            }
            let Some((d, e)) = digits_us(s, *i, false) else {
                return Some((num, exp));
            };
            *i = e;
            let v = std::str::from_utf8(&d)
                .ok()?
                .parse::<i64>()
                .unwrap_or(100_000);
            exp += if eneg { -v } else { v };
        }
        ok.then_some((num, exp))
    }

    /// `String#to_r`.
    pub fn str_to_r(s: &[u8]) -> Result<(I, U), super::Crash> {
        let n = s.len();
        let mut i = 0;
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        let mut neg = false;
        if i < n && (s[i] == b'+' || s[i] == b'-') {
            neg = s[i] == b'-';
            i += 1;
        }
        let Some((mut num, mut nexp)) = read_num(s, &mut i) else {
            return Ok((I::new(false, U::zero()), U::from_u64(1)));
        };
        let mut den = U::from_u64(1);
        if i < n && s[i] == b'/' {
            i += 1;
            if let Some((d, dexp)) = read_num(s, &mut i) {
                if d.is_zero() {
                    return Err(super::Crash::new("ZeroDivisionError", "divided by 0"));
                }
                den = d;
                nexp -= dexp;
            }
        }
        if nexp > 0 {
            num = num.mul(&U::pow10(nexp.min(100_000) as u64));
        } else if nexp < 0 {
            den = den.mul(&U::pow10((-nexp).min(100_000) as u64));
        }
        let g = U::gcd(&num, &den);
        if !g.is_zero() && g != U::from_u64(1) {
            num = num.divmod(&g).0;
            den = den.divmod(&g).0;
        }
        if num.is_zero() {
            den = U::from_u64(1);
        }
        Ok((I::new(neg, num), den))
    }

    /// `Kernel#Complex(str)` for the sources of complex literals and
    /// `int + complex` sends.
    pub fn kernel_complex(s: &[u8]) -> Result<Val, super::Crash> {
        let err = || {
            super::Crash::new(
                "ArgumentError",
                format!(
                    "invalid value for convert(): {}",
                    String::from_utf8_lossy(&inspect_str(s))
                ),
            )
        };
        let n = s.len();
        let mut i = 0;
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        let unit = |b: u8| matches!(b, b'i' | b'I' | b'j' | b'J');
        let read = |i: &mut usize| -> Option<Num> {
            let mut neg = false;
            if *i < n && (s[*i] == b'+' || s[*i] == b'-') {
                neg = s[*i] == b'-';
                *i += 1;
            }
            let (d, e) = digits_us(s, *i, false)?;
            let mut text = String::from_utf8(d).ok()?;
            *i = e;
            let mut float = false;
            if *i < n && s[*i] == b'.' {
                let (f, e) = digits_us(s, *i + 1, false)?;
                text.push('.');
                text.push_str(std::str::from_utf8(&f).ok()?);
                *i = e;
                float = true;
            }
            if *i < n && (s[*i] == b'e' || s[*i] == b'E') {
                let mut j = *i + 1;
                let mut t = String::from("e");
                if j < n && (s[j] == b'+' || s[j] == b'-') {
                    t.push(s[j] as char);
                    j += 1;
                }
                if let Some((d, e)) = digits_us(s, j, false) {
                    t.push_str(std::str::from_utf8(&d).ok()?);
                    text.push_str(&t);
                    *i = e;
                    float = true;
                }
            }
            Some(if float {
                let v: f64 = text.parse().ok()?;
                Num::Float(if neg { -v } else { v })
            } else {
                let mut m = U::zero();
                for b in text.bytes() {
                    m.mul_add(10, (b - b'0') as u32);
                }
                Num::Int(I::new(neg, m))
            })
        };
        let zero = || Num::Int(I::new(false, U::zero()));
        let first = read(&mut i).ok_or_else(err)?;
        let (re, im) = if i < n && unit(s[i]) {
            i += 1;
            (zero(), first)
        } else if i < n && (s[i] == b'+' || s[i] == b'-') {
            let im = read(&mut i).ok_or_else(err)?;
            if !(i < n && unit(s[i])) {
                return Err(err());
            }
            i += 1;
            (first, im)
        } else {
            (first, zero())
        };
        while i < n && rb_space(s[i]) {
            i += 1;
        }
        if i != n {
            return Err(err());
        }
        Ok(Val::Complex(re, im))
    }

    fn num_to_s(n: &Num) -> String {
        match n {
            Num::Int(i) => i.to_dec(),
            Num::Float(f) => float_to_s(*f),
        }
    }

    fn complex_to_s(re: &Num, im: &Num) -> String {
        let (neg, abs, finite) = match im {
            Num::Int(i) => (i.neg, Num::Int(I::new(false, i.mag.clone())), true),
            Num::Float(f) => (f.is_sign_negative(), Num::Float(f.abs()), f.is_finite()),
        };
        format!(
            "{}{}{}{}i",
            num_to_s(re),
            if neg { '-' } else { '+' },
            num_to_s(&abs),
            if finite { "" } else { "*" }
        )
    }

    /// The digits and decimal point position of `BSD__dtoa(d, 0, ...)`
    /// (Gay's shortest round-trip mode, exact arithmetic) for a positive
    /// finite `d`. Where two shortest candidates are equally close it takes
    /// the even last digit, but where the next digit up lands exactly on the
    /// (inclusive) upper bound it keeps the lower one unconditionally.
    fn shortest_digits(d: f64) -> (Vec<u8>, i64) {
        let bits = d.to_bits();
        let biased = ((bits >> 52) & 0x7ff) as i64;
        let frac = bits & 0x000f_ffff_ffff_ffff;
        let (mant, e) = if biased == 0 {
            (frac, -1074)
        } else {
            (frac | 1 << 52, biased - 1075)
        };
        let even = mant & 1 == 0;
        // A normalized power of two has a closer neighbour below.
        let spec = frac == 0 && biased > 1;
        // value = b * 2**sh; the half gaps above and below are mhi and mlo.
        let (mut b, mut mhi, mut mlo, sh) = if spec {
            (
                U::from_u64(mant << 2),
                U::from_u64(2),
                U::from_u64(1),
                e - 2,
            )
        } else {
            (
                U::from_u64(mant << 1),
                U::from_u64(1),
                U::from_u64(1),
                e - 1,
            )
        };
        let mut s = U::from_u64(1);
        if sh >= 0 {
            b = b.shl(sh as usize);
            mhi = mhi.shl(sh as usize);
            mlo = mlo.shl(sh as usize);
        } else {
            s = s.shl((-sh) as usize);
        }
        let mut k = d.log10().floor() as i64;
        if k >= 0 {
            s = s.mul(&U::pow10(k as u64));
        } else {
            let t = U::pow10((-k) as u64);
            b = b.mul(&t);
            mhi = mhi.mul(&t);
            mlo = mlo.mul(&t);
        }
        // Fix the estimate so that 1 <= b / s < 10.
        loop {
            let mut s10 = s.clone();
            s10.mul_add(10, 0);
            if b.cmp(&s10) != Ordering::Less {
                s = s10;
                k += 1;
            } else if b.cmp(&s) == Ordering::Less {
                b.mul_add(10, 0);
                mhi.mul_add(10, 0);
                mlo.mul_add(10, 0);
                k -= 1;
            } else {
                break;
            }
        }
        let mut out: Vec<u8> = vec![];
        let mut round_9_up = false;
        loop {
            let mut dig = b'0';
            while b.cmp(&s) != Ordering::Less {
                b = b.sub(&s);
                dig += 1;
            }
            let j = b.cmp(&mlo);
            let j1 = if mhi.cmp(&s) == Ordering::Greater {
                Ordering::Greater
            } else {
                b.cmp(&s.sub(&mhi))
            };
            if j1 == Ordering::Equal && even {
                if dig == b'9' {
                    round_9_up = true;
                    break;
                }
                if j == Ordering::Greater {
                    dig += 1;
                }
                out.push(dig);
                break;
            }
            if j == Ordering::Less || (j == Ordering::Equal && even) {
                if !b.is_zero() && j1 == Ordering::Greater {
                    let c = b.shl(1).cmp(&s);
                    if c == Ordering::Greater || (c == Ordering::Equal && dig & 1 == 1) {
                        if dig == b'9' {
                            round_9_up = true;
                            break;
                        }
                        dig += 1;
                    }
                }
                out.push(dig);
                break;
            }
            if j1 == Ordering::Greater {
                if dig == b'9' {
                    round_9_up = true;
                    break;
                }
                out.push(dig + 1);
                break;
            }
            out.push(dig);
            b.mul_add(10, 0);
            mhi.mul_add(10, 0);
            mlo.mul_add(10, 0);
        }
        if round_9_up {
            // `roundoff`: drop the trailing nines and bump the digit before.
            while out.last() == Some(&b'9') {
                out.pop();
            }
            match out.last_mut() {
                Some(c) => *c += 1,
                None => {
                    k += 1;
                    out.push(b'1');
                }
            }
        }
        while out.len() > 1 && out.last() == Some(&b'0') {
            out.pop();
        }
        (out, k + 1)
    }

    /// `Float#to_s`.
    pub fn float_to_s(f: f64) -> String {
        if f.is_nan() {
            return "NaN".into();
        }
        if f.is_infinite() {
            return if f > 0.0 {
                "Infinity".into()
            } else {
                "-Infinity".into()
            };
        }
        if f == 0.0 {
            return if f.is_sign_negative() {
                "-0.0".into()
            } else {
                "0.0".into()
            };
        }
        let (digits, decpt) = shortest_digits(f.abs());
        let digits = String::from_utf8(digits).unwrap();
        let nd = digits.len() as i64;
        let mut out = String::new();
        if f < 0.0 {
            out.push('-');
        }
        // Ruby's flo_to_s: fixed notation when decpt <= DBL_DIG + 1 and the
        // digits run past the point, or when decpt <= DBL_DIG (pad with zeros).
        if decpt > 0 && (decpt <= 15 || (decpt == 16 && nd > decpt)) {
            if nd <= decpt {
                out.push_str(&digits);
                out.push_str(&"0".repeat((decpt - nd) as usize));
                out.push_str(".0");
            } else {
                out.push_str(&digits[..decpt as usize]);
                out.push('.');
                out.push_str(&digits[decpt as usize..]);
            }
        } else if decpt <= 0 && decpt > -4 {
            out.push_str("0.");
            out.push_str(&"0".repeat((-decpt) as usize));
            out.push_str(&digits);
        } else {
            out.push_str(&digits[..1]);
            out.push('.');
            out.push_str(if nd > 1 { &digits[1..] } else { "0" });
            let x = decpt - 1;
            out.push_str(&format!("e{}{:02}", if x < 0 { '-' } else { '+' }, x.abs()));
        }
        out
    }

    fn inspect_str(s: &[u8]) -> Vec<u8> {
        let mut out = vec![b'"'];
        let text = String::from_utf8_lossy(s);
        let chars: Vec<char> = text.chars().collect();
        for (k, &ch) in chars.iter().enumerate() {
            match ch {
                '"' => out.extend(b"\\\""),
                '\\' => out.extend(b"\\\\"),
                '\n' => out.extend(b"\\n"),
                '\t' => out.extend(b"\\t"),
                '\r' => out.extend(b"\\r"),
                '\x0c' => out.extend(b"\\f"),
                '\x0b' => out.extend(b"\\v"),
                '\x08' => out.extend(b"\\b"),
                '\x07' => out.extend(b"\\a"),
                '\x1b' => out.extend(b"\\e"),
                '#' if matches!(chars.get(k + 1), Some('{' | '$' | '@')) => out.extend(b"\\#"),
                c if (c as u32) < 0x20 || (0x7f..=0x9f).contains(&(c as u32)) => {
                    out.extend(format!("\\u{:04X}", c as u32).bytes())
                }
                c => out.extend(c.to_string().bytes()),
            }
        }
        out.push(b'"');
        out
    }

    fn plain_symbol(s: &[u8]) -> bool {
        let id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80;
        let Some((&first, rest)) = s.split_first() else {
            return false;
        };
        if first.is_ascii_digit() || !id(first) {
            return [
                &b"+"[..],
                b"-",
                b"*",
                b"/",
                b"%",
                b"**",
                b"==",
                b"===",
                b"<=>",
                b"<",
                b"<=",
                b">",
                b">=",
                b"!",
                b"!=",
                b"=~",
                b"!~",
                b"<<",
                b">>",
                b"&",
                b"|",
                b"^",
                b"~",
                b"+@",
                b"-@",
                b"[]",
                b"[]=",
                b"`",
            ]
            .contains(&s);
        }
        let body = match rest.last() {
            Some(b'?' | b'!' | b'=') => &rest[..rest.len() - 1],
            _ => rest,
        };
        body.iter().all(|&b| id(b))
    }

    /// `#inspect`.
    pub fn inspect(v: &Val) -> Result<Vec<u8>, FmtErr> {
        Ok(match v {
            Val::Nil => b"nil".to_vec(),
            Val::Str(s) | Val::UStr(s) => inspect_str(s),
            Val::Sym(s) | Val::USym(s) => {
                let mut out = vec![b':'];
                if plain_symbol(s) {
                    out.extend(s);
                } else {
                    out.extend(inspect_str(s));
                }
                out
            }
            Val::Rational(n, d) => format!("({}/{})", n.to_dec(), d.to_dec()).into_bytes(),
            Val::Complex(re, im) => format!("({})", complex_to_s(re, im)).into_bytes(),
            Val::Hash(pairs) => {
                let mut out = vec![b'{'];
                for (k, (key, value)) in pairs.iter().enumerate() {
                    if k > 0 {
                        out.extend(b", ");
                    }
                    out.extend(inspect(key)?);
                    out.extend(b"=>");
                    out.extend(inspect(value)?);
                }
                out.push(b'}');
                out
            }
            _ => to_s(v)?,
        })
    }

    /// `rb_obj_as_string`.
    pub fn to_s(v: &Val) -> Result<Vec<u8>, FmtErr> {
        Ok(match v {
            Val::Nil => vec![],
            Val::True => b"true".to_vec(),
            Val::False => b"false".to_vec(),
            Val::Str(s) | Val::Sym(s) | Val::UStr(s) | Val::USym(s) => s.clone(),
            Val::Int(i) => i.to_dec().into_bytes(),
            Val::Float(f) => float_to_s(*f).into_bytes(),
            Val::Rational(n, d) => format!("{}/{}", n.to_dec(), d.to_dec()).into_bytes(),
            Val::Complex(re, im) => complex_to_s(re, im).into_bytes(),
            Val::Hash(_) => inspect(v)?,
            Val::Opaque => return Err(FmtErr::Unsupported),
        })
    }

    fn class_name(v: &Val) -> &'static str {
        match v {
            Val::Nil => "nil",
            Val::True => "true",
            Val::False => "false",
            Val::Str(_) | Val::UStr(_) => "String",
            Val::Sym(_) | Val::USym(_) => "Symbol",
            Val::Int(_) => "Integer",
            Val::Float(_) => "Float",
            Val::Rational(..) => "Rational",
            Val::Complex(..) => "Complex",
            Val::Hash(_) => "Hash",
            Val::Opaque => "Object",
        }
    }

    fn is_exact_zero(n: &Num) -> bool {
        matches!(n, Num::Int(i) if i.mag.is_zero())
    }

    fn float_to_int(f: f64) -> Result<I, FmtErr> {
        if f.is_finite() {
            Ok(I::from_f64_trunc(f))
        } else {
            raise("FloatDomainError", float_to_s(f))
        }
    }

    fn rational_trunc(n: &I, d: &U) -> I {
        I::new(n.neg, n.mag.divmod(d).0)
    }

    /// `rb_Integer` as `%d` and `Integer(v, exception: false)` see it.
    pub fn to_integer(v: &Val) -> Result<I, FmtErr> {
        match v {
            Val::Int(i) => Ok(i.clone()),
            Val::Float(f) => float_to_int(*f),
            Val::Str(s) | Val::UStr(s) => parse_integer(s).ok_or(FmtErr::Arg),
            Val::Rational(n, d) => Ok(rational_trunc(n, d)),
            Val::Complex(re, im) => {
                if !is_exact_zero(im) {
                    return raise(
                        "RangeError",
                        format!("can't convert {} into Integer", complex_to_s(re, im)),
                    );
                }
                match re {
                    Num::Int(i) => Ok(i.clone()),
                    Num::Float(f) => float_to_int(*f),
                }
            }
            Val::Opaque => Err(FmtErr::Unsupported),
            _ => raise(
                "TypeError",
                format!("can't convert {} into Integer", class_name(v)),
            ),
        }
    }

    /// `rb_Float` (`Float(v, exception: false)` for the gate).
    pub fn to_float(v: &Val) -> Result<f64, FmtErr> {
        match v {
            Val::Float(f) => Ok(*f),
            Val::Int(i) => Ok(i.to_f64()),
            Val::Str(s) | Val::UStr(s) => parse_float(s).ok_or(FmtErr::Arg),
            Val::Rational(n, d) => Ok(n.to_f64() / d.to_f64()),
            Val::Complex(re, im) => {
                if !is_exact_zero(im) {
                    return raise(
                        "RangeError",
                        format!("can't convert {} into Float", complex_to_s(re, im)),
                    );
                }
                Ok(match re {
                    Num::Int(i) => i.to_f64(),
                    Num::Float(f) => *f,
                })
            }
            Val::Opaque => Err(FmtErr::Unsupported),
            _ => raise(
                "TypeError",
                format!("can't convert {} into Float", class_name(v)),
            ),
        }
    }

    /// `NUM2INT`.
    fn num2int(v: &Val) -> Result<i64, FmtErr> {
        let int = match v {
            Val::Int(i) => i.clone(),
            Val::Float(f) => {
                if !f.is_finite() || f.abs() >= 2147483648.0 {
                    return raise(
                        "RangeError",
                        format!("float {} out of range of integer", float_to_s(*f)),
                    );
                }
                I::from_f64_trunc(*f)
            }
            Val::Rational(n, d) => rational_trunc(n, d),
            Val::Complex(..) => to_integer(v)?,
            Val::Nil => return raise("TypeError", "no implicit conversion from nil to integer"),
            Val::Opaque => return Err(FmtErr::Unsupported),
            _ => {
                return raise(
                    "TypeError",
                    format!("no implicit conversion of {} into Integer", class_name(v)),
                );
            }
        };
        match int.to_c_int() {
            Some(n) => Ok(n),
            None => raise(
                "RangeError",
                format!("integer {} too big to convert to 'int'", int.to_dec()),
            ),
        }
    }

    const FSHARP: u32 = 1;
    const FMINUS: u32 = 2;
    const FPLUS: u32 = 4;
    const FZERO: u32 = 8;
    const FSPACE: u32 = 16;
    const FWIDTH: u32 = 32;
    const FPREC: u32 = 64;
    const FPREC0: u32 = 128;

    struct State<'v> {
        args: &'v [Val],
        posarg: i64,
        nextarg: usize,
        hash: Option<&'v [(Val, Val)]>,
    }

    impl<'v> State<'v> {
        fn argc(&self) -> usize {
            self.args.len() + 1
        }

        fn nth(&self, n: usize) -> Result<&'v Val, FmtErr> {
            if n >= self.argc() {
                return Err(FmtErr::Arg);
            }
            Ok(&self.args[n - 1])
        }

        fn next_arg(&mut self) -> Result<&'v Val, FmtErr> {
            if self.posarg == -1 || self.posarg == -2 {
                return Err(FmtErr::Arg);
            }
            self.posarg = self.nextarg as i64;
            self.nextarg += 1;
            self.nth(self.posarg as usize)
        }

        fn pos_arg(&mut self, n: i64) -> Result<&'v Val, FmtErr> {
            if self.posarg > 0 || self.posarg == -2 || n < 1 {
                return Err(FmtErr::Arg);
            }
            self.posarg = -1;
            self.nth(n as usize)
        }
    }

    /// `get_num`: digits from `p` into an `int`.
    fn get_num(f: &[u8], p: &mut usize, val: &mut i64) -> Result<(), FmtErr> {
        let mut n = *val;
        while *p < f.len() && f[*p].is_ascii_digit() {
            n = n * 10 + (f[*p] - b'0') as i64;
            if n > i32::MAX as i64 {
                return Err(FmtErr::Arg);
            }
            *p += 1;
        }
        if *p >= f.len() {
            return Err(FmtErr::Arg);
        }
        *val = n;
        Ok(())
    }

    /// `GETASTER`: `p` is at the `*`; leaves it at the `$` or the `*`.
    fn get_aster(f: &[u8], p: &mut usize, st: &mut State<'_>) -> Result<i64, FmtErr> {
        let t = *p;
        *p += 1;
        let mut n = 0;
        get_num(f, p, &mut n)?;
        let tmp = if f[*p] == b'$' {
            st.pos_arg(n)?
        } else {
            let v = st.next_arg()?;
            *p = t;
            v
        };
        num2int(tmp)
    }

    fn fill(out: &mut Vec<u8>, c: u8, n: i64) -> Result<(), FmtErr> {
        if n > 0 {
            out.extend(std::iter::repeat_n(c, n as usize));
        }
        Ok(())
    }

    thread_local! {
        /// The strings are `ASCII-8BIT`: a character is a byte.
        static BINARY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    thread_local! {
        /// With [`BINARY`]: the result's encoding so far (UTF-8 or
        /// `ASCII-8BIT`) and whether Ruby has it flagged 7-bit, which it
        /// keeps for a binary format string (ASCII or not) and binary
        /// arguments whatever their bytes.
        static RESULT: std::cell::Cell<(bool, bool)> = const { std::cell::Cell::new((false, true)) };
    }

    fn binary() -> bool {
        BINARY.with(|b| b.get())
    }

    /// [`format`] with the strings in `ASCII-8BIT` (a binary source) when
    /// `binary`, in UTF-8 otherwise; `fmt_utf8`: the format string of a
    /// binary source is UTF-8 (a `\u` escape) and not ASCII. Also returns
    /// whether the result is UTF-8.
    pub fn format_in(
        f: &[u8],
        args: &[Val],
        binary: bool,
        fmt_utf8: bool,
    ) -> Result<(Vec<u8>, bool), FmtErr> {
        let old = BINARY.with(|b| b.replace(binary));
        let old_result = RESULT.with(|r| r.replace((fmt_utf8, !fmt_utf8)));
        let r = format(f, args);
        let (utf8, _) = RESULT.with(|r| r.replace(old_result));
        BINARY.with(|b| b.set(old));
        r.map(|s| (s, !binary || utf8))
    }

    /// `rb_enc_check(result, str)` for a `%s` of a binary source: the
    /// result takes a non-ASCII string's encoding while it is flagged
    /// 7-bit, and two non-ASCII strings of different encodings raise.
    /// Returns whether the result is UTF-8 from here (characters, not
    /// bytes, for the width and precision).
    fn enc_check(v: &Val, s: &[u8]) -> Result<bool, FmtErr> {
        if !binary() {
            return Ok(true);
        }
        let (mut utf8, mut seven) = RESULT.with(|r| r.get());
        if s.is_ascii() {
            return Ok(utf8);
        }
        let s_utf8 = matches!(v, Val::UStr(_) | Val::USym(_));
        if seven {
            utf8 = s_utf8;
            seven = !s_utf8;
        } else if utf8 != s_utf8 {
            let name = |u: bool| if u { "UTF-8" } else { "ASCII-8BIT" };
            return raise(
                "Encoding::CompatibilityError",
                format!(
                    "incompatible character encodings: {} and {}",
                    name(utf8),
                    name(s_utf8)
                ),
            );
        }
        RESULT.with(|r| r.set((utf8, seven)));
        Ok(utf8)
    }

    /// `Kernel#format(fmt, *args)`.
    pub fn format(f: &[u8], args: &[Val]) -> Result<Vec<u8>, FmtErr> {
        let mut st = State {
            args,
            posarg: 0,
            nextarg: 1,
            hash: None,
        };
        let end = f.len();
        let at = |p: usize| if p < end { f[p] } else { 0 };
        let mut out = vec![];
        let mut p = 0;
        while p < end {
            let mut t = p;
            while t < end && f[t] != b'%' {
                t += 1;
            }
            if t + 1 == end {
                return Err(FmtErr::Arg);
            }
            out.extend_from_slice(&f[p..t]);
            if t >= end {
                break;
            }
            p = t + 1;
            let mut width: i64 = -1;
            let mut prec: i64 = -1;
            let mut flags: u32 = 0;
            let mut nextvalue: Option<&Val> = None;
            let mut sym: Option<&[u8]> = None;
            macro_rules! check_for_flags {
                () => {
                    if flags & (FWIDTH | FPREC0) != 0 {
                        return Err(FmtErr::Arg);
                    }
                };
            }
            macro_rules! check_for_width {
                () => {
                    if flags & (FWIDTH | FPREC0) != 0 {
                        return Err(FmtErr::Arg);
                    }
                };
            }
            loop {
                let c = at(p);
                match c {
                    b' ' | b'#' | b'+' | b'-' | b'0' => {
                        check_for_flags!();
                        flags |= match c {
                            b' ' => FSPACE,
                            b'#' => FSHARP,
                            b'+' => FPLUS,
                            b'-' => FMINUS,
                            _ => FZERO,
                        };
                        p += 1;
                    }
                    b'1'..=b'9' => {
                        let mut n = 0;
                        get_num(f, &mut p, &mut n)?;
                        if f[p] == b'$' {
                            if nextvalue.is_some() {
                                return Err(FmtErr::Arg);
                            }
                            nextvalue = Some(st.pos_arg(n)?);
                            p += 1;
                            continue;
                        }
                        check_for_width!();
                        width = n;
                        flags |= FWIDTH;
                    }
                    b'<' | b'{' => {
                        let start = p;
                        let term = if c == b'<' { b'>' } else { b'}' };
                        while p < end && f[p] != term {
                            p += if binary() {
                                1
                            } else {
                                utf8_len(f[p]).min(end - p)
                            };
                        }
                        if p >= end {
                            return Err(FmtErr::Arg);
                        }
                        if sym.is_some() {
                            return Err(FmtErr::Arg);
                        }
                        if st.posarg > 0 || st.posarg == -1 {
                            return Err(FmtErr::Arg);
                        }
                        st.posarg = -2;
                        if st.hash.is_none() {
                            if st.argc() != 2 {
                                return Err(FmtErr::Arg);
                            }
                            match &args[0] {
                                Val::Hash(h) => st.hash = Some(h),
                                Val::Opaque => return Err(FmtErr::Unsupported),
                                _ => return Err(FmtErr::Arg),
                            }
                        }
                        let name = &f[start + 1..p];
                        sym = Some(name);
                        let found = st
                            .hash
                            .unwrap()
                            .iter()
                            .find(|(k, _)| matches!(k, Val::Sym(s) if s == name));
                        match found {
                            Some((_, v)) => nextvalue = Some(v),
                            None => {
                                return raise(
                                    "KeyError",
                                    format!(
                                        "key{} not found",
                                        String::from_utf8_lossy(&f[start..=p])
                                    ),
                                );
                            }
                        }
                        if term == b'}' {
                            let v = nextvalue.unwrap();
                            format_s(&mut out, v, flags, width, prec)?;
                            break;
                        }
                        p += 1;
                    }
                    b'*' => {
                        check_for_width!();
                        flags |= FWIDTH;
                        width = get_aster(f, &mut p, &mut st)?;
                        if width < 0 {
                            flags |= FMINUS;
                            width = -width;
                            if width > i32::MAX as i64 {
                                return Err(FmtErr::Arg);
                            }
                        }
                        p += 1;
                    }
                    b'.' => {
                        if flags & FPREC0 != 0 {
                            return Err(FmtErr::Arg);
                        }
                        flags |= FPREC | FPREC0;
                        prec = 0;
                        p += 1;
                        if at(p) == b'*' {
                            prec = get_aster(f, &mut p, &mut st)?;
                            if prec < 0 {
                                flags &= !FPREC;
                            }
                            p += 1;
                            continue;
                        }
                        get_num(f, &mut p, &mut prec)?;
                    }
                    b'\n' | 0 | b'%' => {
                        if c != b'%' {
                            p -= 1;
                        }
                        if flags != 0 {
                            return Err(FmtErr::Arg);
                        }
                        out.push(b'%');
                        break;
                    }
                    b's' => {
                        let v = match nextvalue {
                            Some(v) => v,
                            None => st.next_arg()?,
                        };
                        format_s(&mut out, v, flags, width, prec)?;
                        break;
                    }
                    b'd' | b'i' | b'u' => {
                        let v = match nextvalue {
                            Some(v) => v,
                            None => st.next_arg()?,
                        };
                        format_d(&mut out, v, flags, width, prec)?;
                        break;
                    }
                    b'f' => {
                        let v = match nextvalue {
                            Some(v) => v,
                            None => st.next_arg()?,
                        };
                        format_f(&mut out, v, flags, width, prec)?;
                        break;
                    }
                    b'c' | b'p' | b'o' | b'x' | b'X' | b'b' | b'B' | b'e' | b'E' | b'g' | b'G'
                    | b'a' | b'A' => return Err(FmtErr::Unsupported),
                    _ => return Err(FmtErr::Arg),
                }
            }
            p += 1;
        }
        Ok(out)
    }

    fn utf8_len(b: u8) -> usize {
        match b {
            0xf0..=0xf7 => 4,
            0xe0..=0xef => 3,
            0xc0..=0xdf => 2,
            _ => 1,
        }
    }

    fn char_starts(s: &[u8]) -> Vec<usize> {
        (0..s.len()).filter(|&i| s[i] & 0xc0 != 0x80).collect()
    }

    fn format_s(
        out: &mut Vec<u8>,
        v: &Val,
        flags: u32,
        width: i64,
        prec: i64,
    ) -> Result<(), FmtErr> {
        let s = to_s(v)?;
        let utf8 = enc_check(v, &s)?;
        let mut len = s.len();
        if flags & (FPREC | FWIDTH) != 0 {
            let starts = if !utf8 {
                (0..s.len()).collect()
            } else {
                char_starts(&s)
            };
            let mut slen = starts.len() as i64;
            if flags & FPREC != 0 && prec < slen {
                len = starts[prec as usize];
                slen = prec;
            }
            if flags & FWIDTH != 0 && width > slen {
                let pad = width - slen;
                if flags & FMINUS == 0 {
                    fill(out, b' ', pad)?;
                }
                out.extend_from_slice(&s[..len]);
                if flags & FMINUS != 0 {
                    fill(out, b' ', pad)?;
                }
                return Ok(());
            }
        }
        out.extend_from_slice(&s[..len]);
        Ok(())
    }

    fn format_d(
        out: &mut Vec<u8>,
        v: &Val,
        flags: u32,
        mut width: i64,
        mut prec: i64,
    ) -> Result<(), FmtErr> {
        let val = to_integer(v)?;
        let digits = val.mag.to_dec().into_bytes();
        let mut sc = None;
        if val.neg {
            sc = Some(b'-');
            width -= 1;
        } else if flags & FPLUS != 0 {
            sc = Some(b'+');
            width -= 1;
        } else if flags & FSPACE != 0 {
            sc = Some(b' ');
            width -= 1;
        }
        let mut len = digits.len() as i64;
        if flags & (FZERO | FMINUS | FPREC) == FZERO {
            prec = width;
            width = 0;
        } else {
            if prec < len {
                if prec == 0 && len == 1 && digits[0] == b'0' {
                    len = 0;
                }
                prec = len;
            }
            width -= prec;
        }
        if flags & FMINUS == 0 {
            fill(out, b' ', width)?;
            width = 0;
        }
        if let Some(c) = sc {
            out.push(c);
        }
        if prec > len && flags & (FMINUS | FPREC) != FMINUS {
            fill(out, b'0', prec - len)?;
        }
        out.extend_from_slice(&digits[..len as usize]);
        fill(out, b' ', width)?;
        Ok(())
    }

    fn format_f(
        out: &mut Vec<u8>,
        v: &Val,
        flags: u32,
        width: i64,
        mut prec: i64,
    ) -> Result<(), FmtErr> {
        let (num, den) = match v {
            Val::Int(i) => (i.clone(), U::from_u64(1)),
            Val::Rational(n, d) => (n.clone(), d.clone()),
            _ => return format_float(out, to_float(v)?, flags, width, prec),
        };
        if flags & FPREC == 0 {
            prec = 6;
        }
        let mut sign: i32 = if flags & FPLUS != 0 { 1 } else { 0 };
        if num.neg {
            sign = -1;
        }
        let mut zero = 0i64;
        let val = if den != U::from_u64(1) {
            rational_digits(&num.mag, &den, prec.max(0) as u64)
        } else {
            if prec >= 0 {
                zero = prec;
            }
            num.mag.to_dec().into_bytes()
        };
        let vlen = val.len() as i64;
        let mut len = vlen + zero;
        if prec >= len {
            len = prec + 1;
        }
        if sign != 0 || flags & FSPACE != 0 {
            len += 1;
        }
        if prec > 0 {
            len += 1;
        }
        let fillw = if width > len { width - len } else { 0 };
        if fillw > 0 && flags & (FMINUS | FZERO) == 0 {
            fill(out, b' ', fillw)?;
        }
        if sign != 0 || flags & FSPACE != 0 {
            out.push(if sign > 0 {
                b'+'
            } else if sign < 0 {
                b'-'
            } else {
                b' '
            });
        }
        if fillw > 0 && flags & (FMINUS | FZERO) == FZERO {
            fill(out, b'0', fillw)?;
        }
        let len = vlen + zero;
        if len > prec {
            out.extend_from_slice(&val[..(len - prec).min(vlen) as usize]);
        } else {
            out.push(b'0');
        }
        if prec > 0 {
            out.push(b'.');
        }
        if zero > 0 {
            fill(out, b'0', zero)?;
        } else if prec > len {
            fill(out, b'0', prec - len)?;
            out.extend_from_slice(&val);
        } else if prec > 0 {
            out.extend_from_slice(&val[(len - prec) as usize..]);
        }
        if fillw > 0 && flags & FMINUS != 0 {
            fill(out, b' ', fillw)?;
        }
        Ok(())
    }

    /// The decimal digits of `(mag * 10**prec + den / 2) / den` (what
    /// `sprintf.c` computes for a Rational), by long division so that a
    /// large precision stays linear in the number of digits.
    fn rational_digits(mag: &U, den: &U, prec: u64) -> Vec<u8> {
        let (ip, mut r) = mag.divmod(den);
        let mut out = if ip.is_zero() {
            vec![]
        } else {
            ip.to_dec().into_bytes()
        };
        let half = den.divmod(&U::from_u64(2)).0;
        if let (Some(d), Some(r0)) = (den.to_u64(), r.to_u64()) {
            let d = d as u128;
            let mut r = r0 as u128;
            out.reserve(prec as usize);
            for _ in 0..prec {
                r *= 10;
                out.push(b'0' + (r / d) as u8);
                r %= d;
            }
            r += half.to_u64().unwrap_or(0) as u128;
            if r >= d {
                carry(&mut out);
            }
        } else {
            let ten = U::from_u64(10);
            for _ in 0..prec {
                let (q, rem) = r.mul(&ten).divmod(den);
                out.push(b'0' + q.to_u64().unwrap_or(0) as u8);
                r = rem;
            }
            if r.add(&half).cmp(den) != Ordering::Less {
                carry(&mut out);
            }
        }
        let nz = out.iter().position(|&b| b != b'0').unwrap_or(out.len());
        out.drain(..nz);
        if out.is_empty() {
            out.push(b'0');
        }
        out
    }

    /// Adds one to a string of decimal digits.
    fn carry(out: &mut Vec<u8>) {
        for b in out.iter_mut().rev() {
            if *b == b'9' {
                *b = b'0';
            } else {
                *b += 1;
                return;
            }
        }
        out.insert(0, b'1');
    }

    /// `%f` of a Float, as `BSD_vfprintf` writes it.
    /// `BSD__dtoa(d, 3, ndigits)` of Ruby's `util.c` as `%f` prints it:
    /// correctly rounded, except where Gay's floating-point quick path
    /// (`ilim <= Quick_max`) cannot decide the last digit (the rest is
    /// within `eps` of a half). Ruby's version then rounds half to even on
    /// the digits it has instead of falling back to exact arithmetic, so
    /// `format('%.2f', 2.675)` is `"2.68"` and `format('%.1f', 0.45)` is
    /// `"0.4"`.
    fn fixed(d: f64, prec: usize) -> String {
        if d == 0.0 {
            return if prec == 0 {
                "0".into()
            } else {
                format!("0.{}", "0".repeat(prec))
            };
        }
        match dtoa_quick(d, prec as i64) {
            Some((digits, decpt)) => {
                let mut int = String::new();
                let mut frac = String::new();
                for (i, c) in digits.iter().enumerate() {
                    let pos = i as i64;
                    if pos < decpt {
                        int.push(*c as char);
                    } else {
                        let at = pos - decpt;
                        while (frac.len() as i64) < at {
                            frac.push('0');
                        }
                        frac.push(*c as char);
                    }
                }
                while (int.len() as i64) < decpt {
                    int.push('0');
                }
                if int.is_empty() {
                    int.push('0');
                }
                while frac.len() < prec {
                    frac.push('0');
                }
                if prec == 0 {
                    int
                } else {
                    format!("{int}.{frac}")
                }
            }
            // A double's decimal expansion ends within 1074 fractional
            // digits, so past that (and past Rust's precision limit) it is
            // exact and only zeros follow.
            None if prec > 1100 => {
                let mut s = format!("{:.1100}", d);
                s.extend(std::iter::repeat_n('0', prec - 1100));
                s
            }
            None => format!("{:.*}", prec, d),
        }
    }

    const TENS: [f64; 23] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
        1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
    ];
    const BIGTENS: [f64; 5] = [1e16, 1e32, 1e64, 1e128, 1e256];

    /// Gay's quick path for mode 3 (`leftright == 0`), as Ruby has it: the
    /// digits (trailing zeros stripped) and the decimal point position, or
    /// `None` where the exact path runs (which Rust's correctly rounded
    /// formatting reproduces).
    // Gay's constants, kept exactly (`log10(2)` among them).
    #[allow(clippy::approx_constant)]
    fn dtoa_quick(d: f64, ndigits: i64) -> Option<(Vec<u8>, i64)> {
        let bits = d.to_bits();
        let biased = ((bits >> 52) & 0x7ff) as i64;
        let (d2, i) = if biased != 0 {
            (
                f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | (1023u64 << 52)),
                biased - 1023,
            )
        } else {
            let m = bits & 0x000f_ffff_ffff_ffff;
            let len = 64 - m.leading_zeros() as i64;
            let x = ((m << (64 - len)) >> 32) as u32;
            (x as f64 / 2f64.powi(31), len - 1074 - 1)
        };
        let ds = (d2 - 1.5) * 0.289529654602168 + 0.1760912590558 + i as f64 * 0.301029995663981;
        let mut k = ds as i64;
        if ds < 0.0 && ds != k as f64 {
            k -= 1;
        }
        let mut k_check = true;
        if (0..=22).contains(&k) {
            if d < TENS[k as usize] {
                k -= 1;
            }
            k_check = false;
        }
        let mut ilim = ndigits + k + 1;
        let ilim1 = ilim - 1;
        if !(0..=14).contains(&ilim) {
            return None;
        }
        let mut u = d;
        let mut ieps = 2i64;
        if k > 0 {
            let mut ds = TENS[(k & 0xf) as usize];
            let mut j = k >> 4;
            if j & 0x10 != 0 {
                j &= 0x10 - 1;
                u /= BIGTENS[4];
                ieps += 1;
            }
            let mut idx = 0;
            while j != 0 {
                if j & 1 != 0 {
                    ieps += 1;
                    ds *= BIGTENS[idx];
                }
                j >>= 1;
                idx += 1;
            }
            u /= ds;
        } else if k < 0 {
            let j1 = -k;
            u *= TENS[(j1 & 0xf) as usize];
            let mut j = j1 >> 4;
            let mut idx = 0;
            while j != 0 {
                if j & 1 != 0 {
                    ieps += 1;
                    u *= BIGTENS[idx];
                }
                j >>= 1;
                idx += 1;
            }
        }
        if k_check && u < 1.0 && ilim > 0 {
            if ilim1 <= 0 {
                return None;
            }
            ilim = ilim1;
            k -= 1;
            u *= 10.0;
            ieps += 1;
        }
        let mut eps = ieps as f64 * u + 7.0;
        eps = f64::from_bits(eps.to_bits() - (52u64 << 52));
        if ilim == 0 {
            // Decided or not, the exact path agrees with Rust here.
            return None;
        }
        eps *= TENS[(ilim - 1) as usize];
        let mut s: Vec<u8> = vec![];
        let mut idx = 1;
        loop {
            let l = u as i64;
            u -= l as f64;
            if u == 0.0 {
                ilim = idx;
            }
            s.push(b'0' + l as u8);
            if idx == ilim {
                if u > 0.5 + eps {
                    break;
                } else if u < 0.5 - eps {
                    while s.last() == Some(&b'0') {
                        s.pop();
                    }
                    return Some((s, k + 1));
                }
                if (s.last().unwrap() - b'0') & 1 == 1 {
                    break;
                }
                while s.last() == Some(&b'0') {
                    s.pop();
                }
                return Some((s, k + 1));
            }
            idx += 1;
            u *= 10.0;
        }
        // bump_up
        loop {
            let last = s.pop().unwrap();
            if last == b'9' {
                if s.is_empty() {
                    k += 1;
                    s.push(b'1');
                    break;
                }
            } else {
                s.push(last + 1);
                break;
            }
        }
        Some((s, k + 1))
    }

    fn format_float(
        out: &mut Vec<u8>,
        f: f64,
        flags: u32,
        width: i64,
        prec: i64,
    ) -> Result<(), FmtErr> {
        let width = if flags & FWIDTH != 0 { width } else { 0 };
        if !f.is_finite() {
            let expr: &[u8] = if f.is_nan() { b"NaN" } else { b"Inf" };
            let sign = if !f.is_nan() && f < 0.0 {
                Some(b'-')
            } else if flags & FPLUS != 0 {
                Some(b'+')
            } else if flags & FSPACE != 0 {
                Some(b' ')
            } else {
                None
            };
            let mut body = vec![];
            body.extend(sign);
            body.extend_from_slice(expr);
            let pad = width - body.len() as i64;
            if flags & FMINUS != 0 {
                out.extend(&body);
                fill(out, b' ', pad)?;
            } else {
                fill(out, b' ', pad)?;
                out.extend(&body);
            }
            return Ok(());
        }
        let prec = if flags & FPREC != 0 { prec } else { 6 };
        let mut digits = fixed(f.abs(), prec as usize).into_bytes();
        if prec == 0 && flags & FSHARP != 0 {
            digits.push(b'.');
        }
        let sign = if f.is_sign_negative() {
            Some(b'-')
        } else if flags & FPLUS != 0 {
            Some(b'+')
        } else if flags & FSPACE != 0 {
            Some(b' ')
        } else {
            None
        };
        let len = digits.len() as i64 + sign.is_some() as i64;
        let pad = width - len;
        if flags & FMINUS != 0 {
            out.extend(sign);
            out.extend(&digits);
            fill(out, b' ', pad)?;
        } else if flags & FZERO != 0 {
            out.extend(sign);
            fill(out, b'0', pad)?;
            out.extend(&digits);
        } else {
            fill(out, b' ', pad)?;
            out.extend(sign);
            out.extend(&digits);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::rb::*;

    /// One value of the fuzz notation (see `fuzz`).
    fn val(s: &str) -> Val {
        let (tag, rest) = s.split_once(':').unwrap_or((s, ""));
        match tag {
            "n" => Val::Nil,
            "t" => Val::True,
            "F" => Val::False,
            "s" => Val::Str(unescape(rest)),
            "y" => Val::Sym(unescape(rest)),
            "i" => Val::Int(parse_integer(rest.as_bytes()).unwrap()),
            "f" => Val::Float(parse_float(rest.as_bytes()).unwrap()),
            "r" => {
                let (n, d) = str_to_r(rest.as_bytes()).unwrap();
                Val::Rational(n, d)
            }
            "c" => kernel_complex(rest.as_bytes()).unwrap(),
            "h" => Val::Hash(
                rest.split(';')
                    .filter(|p| !p.is_empty())
                    .map(|p| {
                        let (k, v) = p.split_once('=').unwrap();
                        (Val::Sym(k.as_bytes().to_vec()), val(v))
                    })
                    .collect(),
            ),
            _ => panic!("{s}"),
        }
    }

    fn unescape(s: &str) -> Vec<u8> {
        s.replace("\\n", "\n").replace("\\t", "\t").into_bytes()
    }

    fn show(r: Result<Vec<u8>, FmtErr>) -> String {
        match r {
            Ok(s) => format!("OK {}", String::from_utf8_lossy(&s).replace('\n', "\\n")),
            Err(FmtErr::Arg) => "ERR ArgumentError".into(),
            Err(FmtErr::Raise(c)) => format!("ERR {}", c.class),
            Err(FmtErr::Unsupported) => "UNSUPPORTED".into(),
        }
    }

    /// `RF_FUZZ=<file>`: one case per line, tab-separated: `fmt` then
    /// values (`fmt` lines), or `I`/`F`/`R`/`C` and a string for
    /// `Integer()`/`Float()`/`String#to_r`/`Complex()`. Writes `<file>.rust`.
    #[test]
    fn fuzz_dump() {
        let Ok(path) = std::env::var("RF_FUZZ") else {
            return;
        };
        let input = std::fs::read_to_string(&path).unwrap();
        let mut out = String::new();
        for line in input.lines() {
            let mut cols = line.split('\t');
            let kind = cols.next().unwrap();
            let rest: Vec<&str> = cols.collect();
            let r = match kind {
                "I" => match parse_integer(&unescape(rest[0])) {
                    Some(i) => format!("OK {}", i.to_dec()),
                    None => "ERR".into(),
                },
                "F" => match parse_float(&unescape(rest[0])) {
                    Some(f) => format!("OK {}", float_to_s(f)),
                    None => "ERR".into(),
                },
                "R" => match str_to_r(rest[0].as_bytes()) {
                    Ok((n, d)) => format!("OK {}/{}", n.to_dec(), d.to_dec()),
                    Err(c) => format!("ERR {}", c.class),
                },
                "C" => match kernel_complex(rest[0].as_bytes()) {
                    Ok(v) => show(to_s(&v)),
                    Err(c) => format!("ERR {}", c.class),
                },
                "fmt" => {
                    let vals: Vec<Val> = rest[1..].iter().map(|s| val(s)).collect();
                    show(format(&unescape(rest[0]), &vals))
                }
                _ => panic!("{line}"),
            };
            out.push_str(&r);
            out.push('\n');
        }
        std::fs::write(format!("{path}.rust"), out).unwrap();
    }

    #[test]
    fn formats() {
        let f = |fmt: &str, args: &[Val]| show(format(fmt.as_bytes(), args));
        let i = |n: &str| val(&format!("i:{n}"));
        assert_eq!(
            f(
                "%05d|%-5d|%+d|% d|%.3d|%.d",
                &[i("5"), i("5"), i("5"), i("5"), i("10"), i("0")]
            ),
            "OK 00005|5    |+5| 5|010|"
        );
        assert_eq!(
            f("%.2f|%10.2f|%f", &[i("5"), i("5"), val("r:3/8r")]),
            "OK 5.00|      5.00|0.375000"
        );
        assert_eq!(f("$%0*.*f", &[i("5"), i("2"), val("f:0.5")]), "OK $00.50");
        assert_eq!(f("%1$-*2$s", &[i("14"), i("5")]), "OK 14   ");
        assert_eq!(f("%s", &[val("c:1i")]), "OK 0+1i");
        assert_eq!(f("%s", &[val("f:1e20")]), "OK 1.0e+20");
    }
}
