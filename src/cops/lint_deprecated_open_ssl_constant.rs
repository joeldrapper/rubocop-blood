//! `Lint/DeprecatedOpenSSLConstant`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`) named
//! `new` or `digest` whose receiver is `(const (const (const {nil? cbase}
//! :OpenSSL) {:Cipher :Digest}) _)`, unless the receiver's name is `Digest`
//! or an argument is a variable, a call or a constant. Parser-vs-Prism
//! mapping:
//!
//! * `send` = a CallNode without `&.` (range: `util::send_range`), plus the
//!   `recv.new` Parser builds inside `recv.new op= v` (`Call*WriteNode`,
//!   range up to the selector, no arguments).
//! * Arguments are Parser's (`&blk` included). `variable?` = local (also
//!   `it`/`_1`), instance, class and global variable reads; `call_type?` =
//!   a CallNode without a literal block (`foo {}` is a `block`); `const` =
//!   `ConstantReadNode`/`ConstantPathNode`.
//! * `str_type?` comes from `util::ParserEq` (a literal spanning lines is a
//!   `dstr`); `__FILE__` is a `str` of the path. A `str` value is Parser's
//!   UTF-8 string: in a source that is neither UTF-8 nor binary, an
//!   literal's characters are transcoded and its escaped bytes kept;
//!   invalid UTF-8 makes upstream's `tr` raise `ArgumentError`.
//!   In a binary source, texts and values keep their bytes
//!   (`rstring::spell`ed; corrections and the message write them as they
//!   are) and case mapping is ASCII only.
//!   Every other argument contributes its source text.
//! * Texts compared or copied (`OpenSSL::Cipher`, the constant name, the
//!   arguments) are `Range#source` (`SourceFile::text`); so `::OpenSSL::Cipher`
//!   takes the digest branch, as upstream. Under parser_whitequark a
//!   constant name starting with a non-ASCII character is a `send` (its
//!   lexer's constants start with `[A-Z]`), so such an algorithm constant
//!   does not match there. `.{3}` scanning counts
//!   characters; `downcase`/`upcase` are Rust's Unicode case mappings.
//! * Upstream's exceptions are reproduced as cop errors (plus the `tr` one):
//!   `OpenSSL::Cipher::Cipher.new` without arguments (`source` for nil) and a
//!   cipher name shorter than three characters outside `NO_ARG_ALGORITHM`
//!   (`upcase` for nil).
//! * The correction removes the algorithm constant's `::` and name, then
//!   replaces from after the dot to the end of the send.

use super::nodes::Kind;
use super::util::{
    ParserEq, is_const, is_global_const, offense, parser_args, send_range, signed_numeric,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, ConstantPathNode, Location, Node};

pub const COP_NAME: &str = "Lint/DeprecatedOpenSSLConstant";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DeprecatedOpenSSLConstant),
    notes: "0 diffs: spec corpus, 10 real-repo runs, adversarial edge cases (2.7/3.4), \
            autocorrect a/A on rails/mastodon/discourse and A on the spec corpus; upstream \
            NoMethodErrors reproduced as cop errors; Rust Unicode case mapping",
};

const NO_ARG_ALGORITHM: [&str; 4] = ["BF", "DES", "IDEA", "RC4"];

pub struct DeprecatedOpenSSLConstant;

pub struct Cfg;

impl super::NativeCop for DeprecatedOpenSSLConstant {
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
        let encoding = file.source.encoding();
        let enc = if encoding.is_binary() {
            Enc::Binary
        } else if encoding.name == "UTF-8" {
            Enc::Utf8
        } else {
            Enc::Transcoded
        };
        let mut w = Walker {
            file,
            enc,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: None,
                fold_signed_numeric: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: false,
                numblock: true,
            },
            offenses: vec![],
            fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                w.enter_call_node(&n);
            } else if let Some(n) = node.as_call_operator_write_node() {
                w.enter_call_operator_write_node(&n);
            } else if let Some(n) = node.as_call_or_write_node() {
                w.enter_call_or_write_node(&n);
            } else if let Some(n) = node.as_call_and_write_node() {
                w.enter_call_and_write_node(&n);
            }
        }
        w.offenses
    }
}

/// A Parser `send` the cop looks at.
struct Send<'pr> {
    receiver: Node<'pr>,
    dot: Location<'pr>,
    selector: Location<'pr>,
    range: (usize, usize),
    args: Vec<Node<'pr>>,
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    enc: Enc,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
    /// The engine is parser_whitequark: it lexes `- 1` as one literal
    /// (Prism's translation keeps the `-@` send) and `Foo::Éx` as a send.
    fold_signed_numeric: bool,
}

fn is_variable(n: &Node<'_>) -> bool {
    n.as_local_variable_read_node().is_some()
        || n.as_it_local_variable_read_node().is_some()
        || n.as_instance_variable_read_node().is_some()
        || n.as_class_variable_read_node().is_some()
        || n.as_global_variable_read_node().is_some()
}

/// `call_type?`: a send (not one with a literal block). Under
/// parser_whitequark `- 1` is an integer literal, not a `-@` send.
fn is_call(n: &Node<'_>, fold_signed_numeric: bool) -> bool {
    n.as_call_node().is_some_and(|c| {
        c.block().is_none_or(|b| b.as_block_node().is_none())
            && !(fold_signed_numeric && signed_numeric(&c).is_some())
    })
}

/// `(const {nil? cbase} :OpenSSL)`.
fn is_openssl(n: &Node<'_>) -> bool {
    is_global_const(n, &[b"OpenSSL"])
}

/// The `$(const (const (const {nil? cbase} :OpenSSL) {:Cipher :Digest}) _)`
/// receiver, if it is one.
fn algorithm_const<'pr>(recv: &Node<'pr>) -> Option<ConstantPathNode<'pr>> {
    let c = recv.as_constant_path_node()?;
    let parent = c.parent()?.as_constant_path_node()?;
    let name = parent.name()?;
    if !matches!(name.as_slice(), b"Cipher" | b"Digest") {
        return None;
    }
    is_openssl(&parent.parent()?).then_some(c)
}

fn span(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Ruby's `str.split('-')`: trailing empty fields dropped.
fn split_dash(s: &str) -> Vec<String> {
    let mut v: Vec<String> = s.split('-').map(str::to_string).collect();
    while v.last().is_some_and(|x| x.is_empty()) {
        v.pop();
    }
    v
}

enum Failure {
    NilSource,
    NilUpcase,
    InvalidByte,
}

/// How Parser's `str` values are encoded (see `ValueEncoding` in
/// `style_string_literals.rs`).
#[derive(Clone, Copy)]
enum Enc {
    Utf8,
    Binary,
    /// Neither: Parser sees the source transcoded to UTF-8.
    Transcoded,
}

impl Walker<'_, '_> {
    /// `Range#source`; spelled bytes in a binary source.
    fn text(&self, (b, e): (usize, usize)) -> String {
        match self.enc {
            Enc::Binary => self.file.source.quote(b, e).text,
            _ => self.file.source.text(b, e).into_owned(),
        }
    }

    fn node_text(&self, n: &Node<'_>) -> String {
        self.text(span(&n.location()))
    }

    /// The value of a Parser `str` node, if the argument is one, as
    /// upstream's UTF-8 string (`Err` when its bytes are not valid UTF-8,
    /// which makes `tr` raise).
    fn str_value(&self, n: &Node<'_>) -> Option<Result<String, Failure>> {
        if n.as_source_file_node().is_some() {
            return Some(Ok(self.file.path.to_string_lossy().into_owned()));
        }
        let s = n.as_string_node()?;
        if !self.eq.sexp(n).starts_with(b"(str ") {
            return None; // a `dstr` in Parser
        }
        let u = s.unescaped();
        let c = s.content_loc();
        let raw = c.as_slice();
        let mut value = if u.is_ascii() {
            String::from_utf8_lossy(u).into_owned()
        } else {
            match self.enc {
                Enc::Binary => crate::rstring::spell(u),
                Enc::Utf8 => match std::str::from_utf8(u) {
                    Ok(v) => v.to_string(),
                    Err(_) => return Some(Err(Failure::InvalidByte)),
                },
                // Parser lexes the source transcoded to UTF-8: literal
                // characters are transcoded, bytes from escapes are not.
                Enc::Transcoded if !raw.contains(&b'\\') && raw.ends_with(u) => {
                    let end = c.end() as usize;
                    self.file.source.text(end - u.len(), end).into_owned()
                }
                Enc::Transcoded => match self.transcoded(u, &c) {
                    Some(v) => v,
                    None => return Some(Err(Failure::InvalidByte)),
                },
            }
        };
        // Parser reads the buffer with CRLF normalized: a heredoc's line end.
        let heredoc = s
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            && raw.ends_with(b"\r\n");
        if heredoc && value.ends_with("\r\n") {
            value.truncate(value.len() - 2);
            value.push('\n');
        }
        Some(Ok(value))
    }

    /// A non-ASCII value of a literal in a transcoded source: each run of
    /// non-ASCII source bytes (a literal character; escapes are ASCII text)
    /// is found, in order, in the value and replaced by its transcoded text;
    /// the bytes between them come from ASCII text or escapes and stay.
    /// `None` when the result is not valid UTF-8.
    fn transcoded(&self, u: &[u8], c: &Location<'_>) -> Option<String> {
        let raw = c.as_slice();
        let base = c.start() as usize;
        let mut out = vec![];
        let (mut i, mut at) = (0, 0);
        while i < raw.len() {
            if raw[i].is_ascii() {
                i += 1;
                continue;
            }
            let run_end = raw[i..]
                .iter()
                .position(u8::is_ascii)
                .map_or(raw.len(), |n| i + n);
            let run = &raw[i..run_end];
            let found = u[at..].windows(run.len()).position(|w| w == run)?;
            out.extend_from_slice(&u[at..at + found]);
            out.extend_from_slice(self.file.source.text(base + i, base + run_end).as_bytes());
            at += found + run.len();
            i = run_end;
        }
        out.extend_from_slice(&u[at..]);
        String::from_utf8(out).ok()
    }

    /// `String#downcase`/`#upcase`: ASCII only on an ASCII-8BIT source.
    fn lower(&self, s: &str) -> String {
        match self.enc {
            Enc::Binary => s.to_ascii_lowercase(),
            _ => s.to_lowercase(),
        }
    }

    fn upper(&self, s: &str) -> String {
        match self.enc {
            Enc::Binary => s.to_ascii_uppercase(),
            _ => s.to_uppercase(),
        }
    }

    fn check<'pr>(&mut self, send: Send<'pr>) {
        if send.args.iter().any(|a| {
            is_variable(a)
                    || is_call(a, self.fold_signed_numeric)
                    || is_const(a)
                    // Parser reads `__ENCODING__` as `Encoding::UTF_8`.
                    || a.as_source_encoding_node().is_some()
        }) {
            return;
        }
        let Some(alg) = algorithm_const(&send.receiver) else {
            return;
        };
        if alg.name().is_some_and(|n| n.as_slice() == b"Digest") {
            return;
        }
        // parser_whitequark lexes `::Éx` (a name starting with a non-ASCII
        // character) as a method call, so the receiver is no `const` there.
        if self.fold_signed_numeric && alg.name().is_some_and(|n| !n.as_slice()[0].is_ascii()) {
            return;
        }
        let parent = alg.parent().expect("matched");
        let openssl_class = self.node_text(&parent);
        let replacement = match self.replacement_args(&send, &alg, &openssl_class) {
            Ok(r) => r,
            Err(f) => {
                let (line, column) = self.file.source.line_index().line_col(send.range.0);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: match f {
                        Failure::InvalidByte => "ArgumentError",
                        _ => "NoMethodError",
                    }
                    .into(),
                    message: match f {
                        Failure::NilSource => "undefined method `source' for nil",
                        Failure::NilUpcase => "undefined method `upcase' for nil",
                        Failure::InvalidByte => "invalid byte sequence in UTF-8",
                    }
                    .into(),
                });
                return;
            }
        };
        let method = self.text(span(&send.selector));
        let message = format!(
            "Use `{openssl_class}.{method}({replacement})` instead of `{}`.",
            self.text(send.range)
        );
        let binary = matches!(self.enc, Enc::Binary);
        let edit = |(begin, end): (usize, usize), text: String| Edit {
            begin,
            end,
            replacement: if binary {
                crate::rstring::unspell(&text).into_owned()
            } else {
                text.into_bytes()
            },
            replacement_json: None,
        };
        // `format` with a binary source's non-ASCII text.
        let message_state =
            (binary && !message.is_ascii()).then_some(crate::rstring::State::FORMATTED_BINARY);
        let edits = vec![
            edit(span(&alg.delimiter_loc()), String::new()),
            edit(span(&alg.name_loc()), String::new()),
            edit(
                (send.dot.end() as usize, send.range.1),
                format!("{method}({replacement})"),
            ),
        ];
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Warning,
                message,
                send.range.0,
                send.range.1,
                Some(edits),
            )
            .with_message_state(message_state),
        );
    }

    fn replacement_args<'pr>(
        &self,
        send: &Send<'pr>,
        alg: &ConstantPathNode<'pr>,
        openssl_class: &str,
    ) -> Result<String, Failure> {
        if self.text(span(&alg.location())) == "OpenSSL::Cipher::Cipher" {
            return send
                .args
                .first()
                .map(|a| self.node_text(a))
                .ok_or(Failure::NilSource);
        }
        let cipher = openssl_class == "OpenSSL::Cipher";
        let name = self.text(span(&alg.name_loc()));
        let algorithm_name = if cipher && !NO_ARG_ALGORITHM.contains(&name.as_str()) {
            let chars: Vec<char> = name.chars().collect();
            chars
                .chunks_exact(3)
                .map(|c| c.iter().collect::<String>())
                .collect::<Vec<_>>()
                .join("-")
        } else {
            name
        };
        if !cipher {
            let mut parts = vec![format!("'{algorithm_name}'")];
            parts.extend(send.args.iter().map(|a| self.node_text(a)));
            return Ok(parts.join(", "));
        }
        // build_cipher_arguments
        let algorithm_parts = split_dash(&self.lower(&algorithm_name));
        let size_and_mode: Vec<String> = send
            .args
            .iter()
            .map(|a| {
                let arg = self.str_value(a).unwrap_or_else(|| Ok(self.node_text(a)))?;
                let arg: String = arg.chars().filter(|&c| c != ':' && c != '\'').collect();
                Ok(split_dash(&arg))
            })
            .collect::<Result<Vec<_>, Failure>>()?
            .into_iter()
            .flatten()
            .map(|s| self.lower(&s))
            .collect();
        let first = algorithm_parts.first().ok_or(Failure::NilUpcase)?;
        if NO_ARG_ALGORITHM.contains(&self.upper(first).as_str()) && send.args.is_empty() {
            return Ok(format!("'{first}'"));
        }
        let mode = size_and_mode.is_empty().then(|| "cbc".to_string());
        let mut all = algorithm_parts;
        all.extend(size_and_mode);
        all.extend(mode);
        all.truncate(3);
        Ok(format!("'{}'", all.join("-")))
    }
}

impl Walker<'_, '_> {
    fn enter_call_node(&mut self, node: &CallNode<'_>) {
        if !node.is_safe_navigation()
            && matches!(node.name().as_slice(), b"new" | b"digest")
            && let (Some(receiver), Some(dot), Some(selector)) = (
                node.receiver(),
                node.call_operator_loc(),
                node.message_loc(),
            )
        {
            self.check(Send {
                receiver,
                dot,
                selector,
                range: send_range(node),
                args: parser_args(node.arguments(), node.block()),
            });
        }
    }

    fn enter_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'_>) {
        self.op_assign(
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn enter_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'_>) {
        self.op_assign(
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }

    fn enter_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'_>) {
        self.op_assign(
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.receiver(),
            node.call_operator_loc(),
            node.message_loc(),
        );
    }
}

impl<'pr> Walker<'_, '_> {
    /// The `recv.m` send of `recv.m op= v`.
    fn op_assign(
        &mut self,
        safe_nav: bool,
        name: &[u8],
        receiver: Option<Node<'pr>>,
        dot: Option<Location<'pr>>,
        selector: Option<Location<'pr>>,
    ) {
        if safe_nav || !matches!(name, b"new" | b"digest") {
            return;
        }
        if let (Some(receiver), Some(dot), Some(selector)) = (receiver, dot, selector) {
            let range = (
                receiver.location().start() as usize,
                selector.end() as usize,
            );
            self.check(Send {
                receiver,
                dot,
                selector,
                range,
                args: vec![],
            });
        }
    }
}
