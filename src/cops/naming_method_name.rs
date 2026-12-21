//! `Naming/MethodName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks method names against the
//! `EnforcedStyle` format (`ConfigurableNaming`), after `AllowedPatterns`
//! (which allow) and `ForbiddenIdentifiers`/`ForbiddenPatterns` (which give
//! "`name` is forbidden, use another method name instead."):
//!
//! * `def`/`defs` (operator methods skipped first), at `loc.name`; a `defs`
//!   may also pass as a class emitter method (`configurable_formatting.rs`,
//!   including its `NoMethodError`).
//! * `alias new old` with a `sym` new name, at the symbol.
//! * `send` (not `csend`) of `define_method`/`define_singleton_method` with
//!   a `sym`/`str` first argument; of `new` on `Struct`/`::Struct` (every
//!   `sym`/`str` argument but a leading `str` class name) and `define` on
//!   `Data`/`::Data`; of `alias_method` with exactly two Parser arguments
//!   and a `sym`/`str` first one; of receiverless `attr`/`attr_reader`/
//!   `attr_writer`/`attr_accessor` (each `sym`/`str` argument). Struct,
//!   Data and alias_method names are reported at the literal; the others
//!   at `range_position(send)`, from one character past the selector to the
//!   end of the `send` (so `(:fooBar)` covers `:fooBar)`). Operator names
//!   are skipped only after the forbidden check.
//!
//! Upstream quirks reproduced: a forbidden `attr_*` name is reported at the
//! call's *last* argument with that argument's name (`` for a non-literal
//! one, e.g. a block-pass); every bad `attr_*` name of one call shares one
//! range, so only one offense is kept.
//!
//! Parser shapes over Prism: a `str` is a `StringNode` whose content does
//! not span lines (Parser makes a multi-line string or heredoc a `dstr`),
//! or `__FILE__` (a `str` holding the file path); a `sym` is a `SymbolNode`
//! that is not a multi-line or empty quoted symbol (`dsym`). Parser's
//! arguments include a block-pass. A name with an escaped newline matches
//! the style format line by line (`^`/`$` are line anchors).
//!
//! Case follows Ruby 3.3's Unicode 15.0 (`crate::unicode`), not Rust's.
//!
//! Encodings: in a binary (`# encoding: binary`) file names are binary
//! strings (also with `\u` escapes from Parser's Ruby 3.3 grammar on; below
//! `TargetRubyVersion` 3.3 such a literal is UTF-8), so only ASCII letters
//! are lower or upper case; in a file in another non-UTF-8 encoding Parser transcodes the
//! source to UTF-8 first (source characters become UTF-8, escapes keep their
//! bytes). A name that is then not valid UTF-8 (`define_method "\xff"`)
//! makes upstream raise: `ArgumentError` from the first regexp match or
//! `String#delete`, or `EncodingError` from `to_sym` in
//! `handle_method_name` when no `AllowedPatterns`, `ForbiddenIdentifiers`
//! or `ForbiddenPatterns` come first. A binary name holding a non-ASCII
//! byte makes a fixed-encoding (UTF-8) `AllowedPatterns` or
//! `ForbiddenPatterns` regexp (one with a non-ASCII character, or a `\u`
//! or `\x` escape above U+007F or a `\p` outside a `(?#...)` or
//! extended-mode comment: `util::fixed_utf8`) raise
//! `Encoding::CompatibilityError` when `any?` reaches it.

use super::mixins::allowed_identifiers::Identifiers;
use super::mixins::configurable_formatting::class_emitter_method;
use super::mixins::configurable_naming::NamingStyle;
use super::mixins::forbidden_pattern::ForbiddenPatterns;
use super::nodes::{Id, Kind, NodeIndex};
use super::util::{self, is_global_const, offense, send_range};
use crate::config::value::{Regexp, inspect_str};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::rstring::State;
use crate::source::{Quote, SourceFile};
use ruby_prism::{CallNode, Node};
use std::collections::HashSet;
use std::sync::Arc;

pub const COP_NAME: &str = "Naming/MethodName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MethodName),
    notes: "zero diffs: spec corpus (157/157), 5 repos src/default (896), difftest repos and rubocop spec \
            suite (157/157); EnforcedStyle camelCase, AllowedPatterns+ForbiddenIdentifiers+ForbiddenPatterns \
            (incl. non-ASCII entries), camelCase+patterns, empty ForbiddenIdentifiers+IgnoredPatterns on \
            spec corpus+rails+discourse+mastodon; adversarial files (def/defs/endless, operators, alias/\
            alias_method, define_method/define_singleton_method, attr_*, Struct.new/Data.define members, \
            &., numblock/it, heredocs, __FILE__, __END__, directives, CRLF+BOM, Latin-1, Shift_JIS, binary \
            with high bytes, invalid escapes) x 13 configs at TargetRubyVersion 2.7/3.3/3.4, json and emacs \
            output, exit codes and errors; binary forbidden names carry raw bytes (formatter crashes match); \
            -a/-A on edge files (no autocorrect)",
};

/// `OPERATOR_METHODS` (the cop's and rubocop-ast's are the same set).
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

pub struct MethodName;

pub struct Cfg {
    style: NamingStyle,
    allowed_patterns: Vec<Arc<Regexp>>,
    forbidden_identifiers: Identifiers,
    forbidden_patterns: ForbiddenPatterns,
    /// `ForbiddenPatterns` as regexps, in order (for [`fixed_utf8`]).
    forbidden_regexps: Vec<Arc<Regexp>>,
    /// Whether `handle_method_name` runs a string operation on the name
    /// before `name.to_sym`: a regexp of `AllowedPatterns` or
    /// `ForbiddenPatterns`, or `ForbiddenIdentifiers`' `delete` (each only
    /// when its list is not empty).
    string_op_first: bool,
    /// `TargetRubyVersion` is below 3.3 (see [`Walker::literal`]).
    binary_utf8_escapes: bool,
}

/// `ForbiddenPatterns`' entries as regexps (`ForbiddenPatterns::from_config`
/// has already rejected anything else).
fn forbidden_regexps(cop_config: &CopConfig) -> Vec<Arc<Regexp>> {
    let Some(Value::Array(values)) = cop_config.get("ForbiddenPatterns") else {
        return Vec::new();
    };
    values
        .iter()
        .filter_map(|v| match v {
            Value::Str(s) => Some(Arc::new(Regexp::new(s.clone(), 0))),
            Value::Regexp(r) => Some(r.clone()),
            _ => None,
        })
        .collect()
}

/// Whether Ruby gives the regexp a fixed (UTF-8) encoding, so matching it
/// against a binary string holding a non-ASCII byte raises
/// `Encoding::CompatibilityError`. Decided from the source as Ruby does,
/// skipping comments (`(?#...)`, and `# ...` in extended mode), rather than
/// from the loader's `FIXEDENCODING` bit, which doesn't skip them.
fn fixed_utf8(re: &Regexp) -> bool {
    re.options & Regexp::NOENCODING == 0
        && util::fixed_utf8(&re.source, re.options & Regexp::EXTENDED != 0)
}

/// `regexps.any? { _1.match?(name) }` on a name whose text is `text`:
/// `Err` when it reaches a fixed-encoding regexp first and the name is a
/// binary string with a non-ASCII byte (`binary`).
fn any_match(regexps: &[Arc<Regexp>], text: &str, binary: bool) -> Result<bool, ()> {
    for re in regexps {
        if binary && fixed_utf8(re) {
            return Err(());
        }
        if re.is_match(text) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the cop config's `key` is a non-empty array.
fn non_empty(cop_config: &CopConfig, key: &str) -> bool {
    matches!(cop_config.get(key), Some(Value::Array(a)) if !a.is_empty())
}

impl super::NativeCop for MethodName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allowed_patterns = super::util::allowed_patterns(cop_config)?;
        let string_op_first = !allowed_patterns.is_empty()
            || non_empty(cop_config, "ForbiddenIdentifiers")
            || non_empty(cop_config, "ForbiddenPatterns");
        Ok(Box::new(Cfg {
            style: NamingStyle::from_config(cop_config)?,
            allowed_patterns,
            forbidden_identifiers: Identifiers::from_config(cop_config, "ForbiddenIdentifiers")?,
            forbidden_patterns: ForbiddenPatterns::from_config(cop_config)?,
            forbidden_regexps: forbidden_regexps(cop_config),
            string_op_first,
            binary_utf8_escapes: config.target_ruby_version() < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enc = file.source.encoding();
        let enc = if enc.is_binary() {
            Enc::Binary
        } else if enc.name.eq_ignore_ascii_case("UTF-8") {
            Enc::Utf8
        } else {
            Enc::Transcoded
        };
        let nodes = file.nodes();
        let mut w = Walker {
            cfg: self,
            source: file.source,
            enc,
            src: &file.source.raw,
            path: file.path.to_string_lossy().into_owned(),
            nodes,
            cur: 0,
            offenses: Vec::new(),
            seen: HashSet::new(),
            errors: Vec::new(),
        };
        for id in nodes.ids_of_any(&[Kind::DefNode, Kind::AliasMethodNode, Kind::CallNode]) {
            w.cur = id;
            let n = nodes.node(id);
            if let Some(d) = n.as_def_node() {
                w.on_def(&d);
            } else if let Some(node) = n.as_alias_method_node() {
                if let Some(lit) = node
                    .new_name()
                    .as_symbol_node()
                    .and_then(|_| w.literal(&node.new_name()))
                {
                    let at = node.location().start() as usize;
                    let _ = w.handle_method_name(Target::Lit(&lit), at);
                }
            } else if let Some(c) = n.as_call_node() {
                w.on_send(&c);
            }
        }
        if !w.errors.is_empty() {
            let idx = file.source.line_index();
            for (begin, class) in w.errors {
                let (class, message) = match class {
                    ErrClass::NoMethod => (
                        "NoMethodError",
                        "undefined method `defs_type?' for nil".to_string(),
                    ),
                    ErrClass::Argument => ("ArgumentError", ARGUMENT_ERROR.to_string()),
                    ErrClass::Encoding(m) => ("EncodingError", m),
                    ErrClass::Compat => ("Encoding::CompatibilityError", COMPAT_ERROR.to_string()),
                };
                let (line, column) = idx.line_col(begin);
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: class.into(),
                    message,
                });
            }
        }
        w.offenses
    }
}

/// How Parser's buffer holds the file's source, which decides the encoding
/// of the names upstream gets.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Enc {
    /// UTF-8: names are the source's bytes (and escapes' bytes).
    Utf8,
    /// `ASCII-8BIT`: names are binary strings (even with `\u` escapes), so
    /// `[[:lower:]]` and the like only match ASCII characters.
    Binary,
    /// Another encoding: Parser transcodes the source to UTF-8 before
    /// lexing, so source characters are UTF-8 in names while escapes keep
    /// their bytes; Prism's values keep the source encoding.
    Transcoded,
}

const ARGUMENT_ERROR: &str = "invalid byte sequence in UTF-8";
const COMPAT_ERROR: &str =
    "incompatible encoding regexp match (UTF-8 regexp with ASCII-8BIT string)";

/// An exception upstream raises.
enum ErrClass {
    /// `NoMethodError` from `class_emitter_method?`.
    NoMethod,
    /// `ArgumentError` from a regexp match or `String#delete`.
    Argument,
    /// `EncodingError` from `String#to_sym`, with its message.
    Encoding(String),
    /// `Encoding::CompatibilityError` from a fixed-encoding config regexp
    /// matched against a binary name holding a non-ASCII byte.
    Compat,
}

/// A name as upstream sees it.
struct Name {
    /// The text the formats and config patterns are matched against: for a
    /// binary name, every non-ASCII byte is U+FFFD (a character no class of
    /// the formats matches, as a binary string's byte matches none).
    text: String,
    /// The name as a message shows it: upstream writes a binary name's bytes
    /// as they are.
    display: Quote,
    /// The name is a UTF-8 string that is not valid: upstream's first
    /// string operation on it raises.
    invalid: Option<Vec<u8>>,
    /// The name is a binary string holding a non-ASCII byte.
    binary: bool,
}

/// A Parser `sym` or `str` literal: its value, whether it is a `str`, and
/// its range.
struct Lit {
    value: String,
    /// [`Name::display`].
    display: Quote,
    /// The value's bytes when it is not valid UTF-8 (see [`Name::invalid`]).
    invalid: Option<Vec<u8>>,
    /// [`Name::binary`].
    binary: bool,
    str: bool,
    begin: usize,
    end: usize,
}

/// The node `handle_method_name` gets.
enum Target<'c, 'pr> {
    /// A `define_method`/`define_singleton_method` send (whose first
    /// argument is the literal).
    Send(&'c CallNode<'pr>, &'c Lit),
    /// A `sym`/`str` literal.
    Lit(&'c Lit),
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    source: &'a SourceFile,
    enc: Enc,
    src: &'a [u8],
    /// `__FILE__`'s value.
    path: String,
    nodes: &'a NodeIndex<'pr>,
    /// The node whose callback runs.
    cur: Id,
    offenses: Vec<Offense>,
    /// Ranges already reported (`Base#add_offense` drops repeats).
    seen: HashSet<(usize, usize)>,
    /// The exceptions upstream's callbacks raise: the start of the node
    /// whose callback raised, the class and the message.
    errors: Vec<(usize, ErrClass)>,
}

impl<'pr> Walker<'_, 'pr> {
    fn add(&mut self, message: String, begin: usize, end: usize) {
        self.add_stated(message, None, begin, end);
    }

    fn add_stated(&mut self, message: String, state: Option<State>, begin: usize, end: usize) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(
            offense(COP_NAME, Severity::Convention, message, begin, end, None)
                .with_message_state(state),
        );
    }

    fn add_forbidden(&mut self, name: &Quote, begin: usize, end: usize) {
        self.add_stated(
            format!(
                "`{}` is forbidden, use another method name instead.",
                name.text
            ),
            name.state(State::FORMATTED_BINARY),
            begin,
            end,
        );
    }

    fn add_style(&mut self, begin: usize, end: usize) {
        let msg = format!("Use {} for method names.", self.cfg.style.name());
        self.add(msg, begin, end);
    }

    /// `matches_allowed_pattern?(name)`; `Err` when it raises (see
    /// [`any_match`]).
    fn allowed_pattern(&self, name: &str, binary: bool) -> Result<bool, ()> {
        any_match(&self.cfg.allowed_patterns, name, binary)
    }

    /// `forbidden_name?(name)`; `Err` when it raises.
    fn forbidden(&self, name: &str, binary: bool) -> Result<bool, ()> {
        if self.cfg.forbidden_identifiers.include(name) {
            return Ok(true);
        }
        if binary {
            return any_match(&self.cfg.forbidden_regexps, name, binary);
        }
        Ok(self.cfg.forbidden_patterns.matches(name))
    }

    /// `name.match?(FORMATS.fetch(style))`: the format is anchored with
    /// `^`/`$`, so any line of the name may match.
    ///
    /// The shared matcher tests case with Rust's predicates (a newer
    /// Unicode than Ruby 3.3's 15.0), so every non-ASCII character is first
    /// replaced by an ASCII one of its Ruby class (`a` for `[[:lower:]]`,
    /// `A` for `[[:upper:]]`, U+FFFD, which neither matches, otherwise).
    fn format_match(&self, name: &str) -> bool {
        let ruby_classes: String;
        let name = if name.is_ascii() {
            name
        } else {
            ruby_classes = name
                .chars()
                .map(|c| {
                    if c.is_ascii() {
                        c
                    } else if crate::unicode::is_lower(c) {
                        'a'
                    } else if crate::unicode::is_upper(c) {
                        'A'
                    } else {
                        '\u{FFFD}'
                    }
                })
                .collect();
            &ruby_classes
        };
        name.split('\n').any(|line| self.cfg.style.matches(line))
    }

    /// A name's bytes as Parser has them (UTF-8 text in a UTF-8 or
    /// transcoded file, bytes in a binary one) as upstream sees it.
    fn name(&self, bytes: &[u8]) -> Name {
        self.name_as(bytes, self.enc == Enc::Binary)
    }

    /// [`Self::name`] of a binary (`binary`) or UTF-8 string.
    fn name_as(&self, bytes: &[u8], binary: bool) -> Name {
        if binary {
            let text = bytes
                .iter()
                .map(|&b| if b.is_ascii() { b as char } else { '\u{FFFD}' })
                .collect();
            return Name {
                text,
                display: Quote::of_bytes(bytes, true),
                invalid: None,
                binary: !bytes.is_ascii(),
            };
        }
        match std::str::from_utf8(bytes) {
            Ok(s) => Name {
                text: s.to_string(),
                display: Quote::of_bytes(bytes, false),
                invalid: None,
                binary: false,
            },
            Err(_) => Name {
                text: String::from_utf8_lossy(bytes).into_owned(),
                display: Quote::of_bytes(bytes, false),
                invalid: Some(bytes.to_vec()),
                binary: false,
            },
        }
    }

    /// A method name (Prism's, in the source encoding) as Parser has it.
    fn method_name(&self, bytes: &[u8]) -> Name {
        if self.enc == Enc::Transcoded && !bytes.is_ascii() {
            let text = self.source.decode_bytes(bytes).into_owned();
            return self.name(text.as_bytes());
        }
        self.name(bytes)
    }

    /// A literal's value in a transcoded file, when its source holds a
    /// non-ASCII character: Prism's value keeps the source encoding (and
    /// cannot tell a source character from an escape's bytes), so the
    /// literal's source, transcoded to UTF-8 as Parser's buffer is, is
    /// parsed again on its own.
    fn transcoded_value(&self, node: &Node<'_>, unescaped: &[u8]) -> Vec<u8> {
        let loc = node.location();
        let slice = |l: ruby_prism::Location<'_>| &self.src[l.start() as usize..l.end() as usize];
        let mut snippet: Vec<u8> = Vec::new();
        if let Some(s) = node.as_string_node()
            && let Some(opening) = s.opening_loc()
            && opening.as_slice().starts_with(b"<<")
        {
            snippet.extend_from_slice(opening.as_slice());
            snippet.push(b'\n');
            snippet.extend_from_slice(slice(s.content_loc()));
            if let Some(closing) = s.closing_loc() {
                snippet.extend_from_slice(closing.as_slice());
            }
            snippet.push(b'\n');
        } else {
            if node
                .as_symbol_node()
                .is_some_and(|s| s.opening_loc().is_none())
            {
                snippet.push(b':');
            }
            snippet.extend_from_slice(slice(loc));
        }
        if snippet.is_ascii() {
            return unescaped.to_vec();
        }
        let text = self.source.decode_bytes(&snippet).into_owned();
        let result = ruby_prism::parse(text.as_bytes());
        let value = result
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next())
            .and_then(|n| {
                if let Some(s) = n.as_string_node() {
                    Some(s.unescaped().to_vec())
                } else {
                    n.as_symbol_node().map(|s| s.unescaped().to_vec())
                }
            });
        value.unwrap_or_else(|| {
            self.source
                .decode_bytes(unescaped)
                .into_owned()
                .into_bytes()
        })
    }

    /// A Parser `sym`/`str` node's value and range.
    fn literal(&self, node: &Node<'_>) -> Option<Lit> {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let (unescaped, forced_utf8, str) = if let Some(s) = node.as_symbol_node() {
            if parser_dsym(self.src, &s) {
                return None;
            }
            // Prism carries a `\u` escape's forced UTF-8 over to a bare
            // `alias` name after it; such a name holds no escape.
            let forced = s.is_forced_utf8_encoding() && s.opening_loc().is_some();
            (s.unescaped().to_vec(), forced, false)
        } else if let Some(s) = node.as_string_node() {
            if parser_dstr(self.src, &s) {
                return None;
            }
            (s.unescaped().to_vec(), s.is_forced_utf8_encoding(), true)
        } else if node.as_source_file_node().is_some() {
            let name = self.name(self.path.as_bytes());
            return Some(Lit {
                value: name.text,
                display: name.display,
                invalid: name.invalid,
                binary: name.binary,
                str: true,
                begin,
                end,
            });
        } else {
            return None;
        };
        let name = match self.enc {
            Enc::Transcoded => self.name(&self.transcoded_value(node, &unescaped)),
            // Parser before its Ruby 3.3 grammar makes a literal with a
            // `\u` escape UTF-8 in a binary file, as Ruby does.
            Enc::Binary if forced_utf8 && self.cfg.binary_utf8_escapes => {
                self.name_as(&unescaped, false)
            }
            _ => self.name(&unescaped),
        };
        Some(Lit {
            value: name.text,
            display: name.display,
            invalid: name.invalid,
            binary: name.binary,
            str,
            begin,
            end,
        })
    }

    /// The old walk's ancestor stack for the def at `self.cur` (every node
    /// `visit_branch_node_enter` saw, plus the `StatementsNode`s and
    /// `RescueNode`s the visitor reaches through typed fields), root first,
    /// as far as `class_emitter_method` reads it. It reads down from the
    /// def only through statements, programs and defs, and stops at the
    /// first other node, so the stack starts there, with the def's receiver
    /// standing in for that node: it is neither of those kinds either (a
    /// def as receiver needs parentheses). Without a receiver the def alone
    /// is enough: it is not a `defs`.
    fn emitter_stack(&self, def: &ruby_prism::DefNode<'pr>) -> Vec<Node<'pr>> {
        let nodes = self.nodes;
        let mut stack = vec![def.as_node()];
        let Some(stand_in) = def.receiver() else {
            return stack;
        };
        let mut stand_in = Some(stand_in);
        for a in nodes.ancestors(self.cur) {
            if !(nodes.entered(a)
                || matches!(nodes.kind(a), Kind::StatementsNode | Kind::RescueNode))
            {
                continue;
            }
            let n = nodes.node(a);
            if let Some(s) = n.as_statements_node() {
                stack.push(s.as_node());
            } else if let Some(p) = n.as_program_node() {
                stack.push(p.as_node());
            } else if let Some(d) = n.as_def_node() {
                stack.push(d.as_node());
            } else {
                stack.extend(stand_in.take());
                break;
            }
        }
        stack.reverse();
        stack
    }

    /// `on_def` / `on_defs`.
    fn on_def(&mut self, node: &ruby_prism::DefNode<'pr>) {
        let name_bytes = node.name().as_slice();
        if OPERATOR_METHODS.contains(&name_bytes) {
            return;
        }
        let Name {
            text: name,
            display,
            binary,
            ..
        } = self.method_name(name_bytes);
        let at = node.location().start() as usize;
        let Ok(allowed) = self.allowed_pattern(&name, binary) else {
            self.errors.push((at, ErrClass::Compat));
            return;
        };
        if allowed {
            return;
        }
        let loc = node.name_loc();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let Ok(forbidden) = self.forbidden(&name, binary) else {
            self.errors.push((at, ErrClass::Compat));
            return;
        };
        if forbidden {
            self.add_forbidden(&display, begin, end);
            return;
        }
        if self.format_match(&name) {
            return;
        }
        match class_emitter_method(&self.emitter_stack(node), name_bytes) {
            Err(()) => self.errors.push((at, ErrClass::NoMethod)),
            Ok(true) => {}
            Ok(false) => self.add_style(begin, end),
        }
    }

    /// `on_send` (not `csend`).
    fn on_send(&mut self, call: &CallNode<'pr>) {
        if call.is_safe_navigation() {
            return;
        }
        let method = call.name().as_slice();
        if !matches!(
            method,
            b"define_method"
                | b"define_singleton_method"
                | b"new"
                | b"define"
                | b"alias_method"
                | b"attr"
                | b"attr_reader"
                | b"attr_writer"
                | b"attr_accessor"
        ) {
            return;
        }
        let args = parser_args(call);
        let recv = call.receiver();
        let at = call.location().start() as usize;
        match method {
            b"define_method" | b"define_singleton_method" => {
                if let Some(lit) = args.first().and_then(|a| self.literal(a)) {
                    let _ = self.handle_method_name(Target::Send(call, &lit), at);
                }
            }
            b"new"
                if recv
                    .as_ref()
                    .is_some_and(|r| is_global_const(r, &[b"Struct"])) =>
            {
                let lits: Vec<Option<Lit>> = args.iter().map(|a| self.literal(a)).collect();
                let skip = usize::from(
                    lits.first()
                        .is_some_and(|l| l.as_ref().is_some_and(|l| l.str)),
                );
                for lit in lits.iter().skip(skip).flatten() {
                    if self.handle_method_name(Target::Lit(lit), at).is_err() {
                        break;
                    }
                }
            }
            b"define"
                if recv
                    .as_ref()
                    .is_some_and(|r| is_global_const(r, &[b"Data"])) =>
            {
                let lits: Vec<Lit> = args.iter().filter_map(|a| self.literal(a)).collect();
                for lit in &lits {
                    if self.handle_method_name(Target::Lit(lit), at).is_err() {
                        break;
                    }
                }
            }
            b"alias_method" => {
                if args.len() == 2
                    && let Some(lit) = self.literal(&args[0])
                {
                    let _ = self.handle_method_name(Target::Lit(&lit), at);
                }
            }
            b"attr" | b"attr_reader" | b"attr_writer" | b"attr_accessor"
                if recv.is_none() && !args.is_empty() =>
            {
                self.handle_attr_accessor(call, &args, at);
            }
            _ => {}
        }
    }

    fn handle_attr_accessor(&mut self, call: &CallNode<'pr>, args: &[Node<'pr>], at: usize) {
        for arg in args {
            let Some(lit) = self.literal(arg) else {
                continue;
            };
            if lit.invalid.is_some() {
                // A regexp match or `String#delete` comes first.
                self.errors.push((at, ErrClass::Argument));
                return;
            }
            let Ok(allowed) = self.allowed_pattern(&lit.value, lit.binary) else {
                self.errors.push((at, ErrClass::Compat));
                return;
            };
            if allowed {
                continue;
            }
            let Ok(forbidden) = self.forbidden(&lit.value, lit.binary) else {
                self.errors.push((at, ErrClass::Compat));
                return;
            };
            if forbidden {
                // `register_forbidden_name(send)`: the last argument.
                let last = &args[args.len() - 1];
                let name = self.literal(last).map(|l| l.display).unwrap_or_default();
                let loc = last.location();
                self.add_forbidden(&name, loc.start() as usize, loc.end() as usize);
            } else if !self.format_match(&lit.value) {
                let (begin, end) = self.range_position(call);
                self.add_style(begin, end);
            }
        }
    }

    /// `handle_method_name`, in the callback of the node starting at `at`;
    /// `Err` when it raises.
    fn handle_method_name(&mut self, target: Target<'_, 'pr>, at: usize) -> Result<(), ()> {
        let lit = match target {
            Target::Send(_, l) | Target::Lit(l) => l,
        };
        if let Some(bytes) = &lit.invalid {
            // The config's string operations come first, then `to_sym`.
            let class = if self.cfg.string_op_first {
                ErrClass::Argument
            } else {
                ErrClass::Encoding(format!(
                    "invalid symbol in encoding UTF-8 :{}",
                    inspect_bytes(bytes)
                ))
            };
            self.errors.push((at, class));
            return Err(());
        }
        let Ok(allowed) = self.allowed_pattern(&lit.value, lit.binary) else {
            self.errors.push((at, ErrClass::Compat));
            return Err(());
        };
        if allowed {
            return Ok(());
        }
        let Ok(forbidden) = self.forbidden(&lit.value, lit.binary) else {
            self.errors.push((at, ErrClass::Compat));
            return Err(());
        };
        if forbidden {
            // Both the literal and a `define_method`'s first argument.
            self.add_forbidden(&lit.display, lit.begin, lit.end);
            return Ok(());
        }
        if OPERATOR_METHODS.contains(&lit.value.as_bytes()) || self.format_match(&lit.value) {
            return Ok(());
        }
        let (begin, end) = match target {
            Target::Send(call, _) => self.range_position(call),
            Target::Lit(l) => (l.begin, l.end),
        };
        self.add_style(begin, end);
        Ok(())
    }

    /// `range_position(send)`: one character past the selector to the end
    /// of the `send`.
    fn range_position(&self, call: &CallNode<'_>) -> (usize, usize) {
        let (_, end) = send_range(call);
        let mut begin = call
            .message_loc()
            .map_or(call.location().start() as usize, |m| m.end() as usize);
        if begin < self.src.len() {
            begin += utf8_len(self.src[begin]);
        }
        (begin.min(end), end)
    }
}

/// `String#inspect` of a UTF-8 string that is not valid: its valid parts as
/// [`inspect_str`] shows them, every invalid byte as `\xHH`.
fn inspect_bytes(bytes: &[u8]) -> String {
    let mut out = String::from("\"");
    for chunk in bytes.utf8_chunks() {
        let valid = inspect_str(chunk.valid());
        out.push_str(&valid[1..valid.len() - 1]);
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{b:02X}"));
        }
    }
    out.push('"');
    out
}

/// The byte length of the UTF-8 character starting with `b`.
fn utf8_len(b: u8) -> usize {
    match b {
        0xF0..=0xFF => 4,
        0xE0..=0xEF => 3,
        0xC0..=0xDF => 2,
        _ => 1,
    }
}

/// The call's Parser arguments: Prism's plus a block-pass.
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

/// Whether a newline at `i` inside `content` (`begin..end`) of an
/// interpolating literal is a line continuation (an odd number of
/// backslashes before it).
fn continued(src: &[u8], begin: usize, i: usize) -> bool {
    let mut j = i;
    if j > begin && src[j - 1] == b'\r' {
        j -= 1;
    }
    src[begin..j]
        .iter()
        .rev()
        .take_while(|b| **b == b'\\')
        .count()
        % 2
        == 1
}

/// Whether some line break in `begin..end` starts a new Parser `str` part
/// (one not followed by the end of the content, nor a line continuation in
/// an interpolating literal).
fn splits_lines(src: &[u8], begin: usize, end: usize, interpolating: bool) -> bool {
    (begin..end)
        .any(|i| src[i] == b'\n' && i + 1 < end && !(interpolating && continued(src, begin, i)))
}

/// Whether Parser makes a `dstr` of a Prism `StringNode`: a quoted string
/// or heredoc whose content spans lines.
fn parser_dstr(src: &[u8], s: &ruby_prism::StringNode<'_>) -> bool {
    let Some(opening) = s.opening_loc().map(|o| o.as_slice()) else {
        return false;
    };
    if opening == b"?" {
        return false;
    }
    let interpolating = if opening.starts_with(b"<<") {
        !opening.contains(&b'\'')
    } else {
        !(opening == b"'" || opening.starts_with(b"%q"))
    };
    let content = s.content_loc();
    splits_lines(
        src,
        content.start() as usize,
        content.end() as usize,
        interpolating,
    )
}

/// Whether Parser makes a `dsym` of a Prism `SymbolNode`: an empty quoted
/// symbol (`:""`, `%s()`) or one whose content spans lines.
fn parser_dsym(src: &[u8], s: &ruby_prism::SymbolNode<'_>) -> bool {
    let Some(opening) = s.opening_loc().map(|l| l.as_slice()) else {
        return false;
    };
    if !(opening.starts_with(b":\"") || opening.starts_with(b":'") || opening.starts_with(b"%s")) {
        return false;
    }
    let content = s.content_loc();
    let (begin, end) = (content.start() as usize, content.end() as usize);
    begin == end || splits_lines(src, begin, end, opening.starts_with(b":\""))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_split() {
        assert!(splits_lines(b"a\nb", 0, 3, true));
        assert!(!splits_lines(b"a\n", 0, 2, true));
        assert!(!splits_lines(b"a\\\nb", 0, 4, true));
        assert!(splits_lines(b"a\\\nb", 0, 4, false));
        assert!(splits_lines(b"a\\\\\nb", 0, 5, true));
    }

    #[test]
    fn fixed_encoding_raises_on_binary() {
        let re = |s: &str| Arc::new(Regexp::new(s.to_string(), 0));
        assert!(fixed_utf8(&re("é")));
        assert!(fixed_utf8(&re(r"\p{Lu}")));
        assert!(!fixed_utf8(&re(r"_v1\z")));
        // Comments don't fix the encoding (Ruby 3.3.6 `fixed_encoding?`).
        assert!(!fixed_utf8(&re(r"(?#\p{L})caf")));
        assert!(!fixed_utf8(&re(r"(?ux)caf # \p{L}")));
        assert!(!fixed_utf8(&re(r"(?u)caf")));
        assert!(fixed_utf8(&re("(?x)caf # é")));
        assert!(fixed_utf8(&re(r"(?a)\p{L}")));
        let x = |s: &str, o| Arc::new(Regexp::new(s.to_string(), o));
        assert!(!fixed_utf8(&x("caf # \\p{L}\n", Regexp::EXTENDED)));
        // The loader's `FIXEDENCODING` bit is not what decides it.
        let opts = Regexp::FIXEDENCODING;
        assert!(!fixed_utf8(&x(r"(?#\p{L})caf", opts)));
        assert!(!fixed_utf8(&x("caf", Regexp::NOENCODING)));
        let pats = [re("caf"), re("é")];
        assert_eq!(any_match(&pats, "caf\u{FFFD}", true), Ok(true));
        assert_eq!(any_match(&pats, "x\u{FFFD}", true), Err(()));
        assert_eq!(any_match(&pats, "x\u{FFFD}", false), Ok(false));
    }

    #[test]
    fn inspect_invalid() {
        assert_eq!(inspect_bytes(b"\xff"), r#""\xFF""#);
        assert_eq!(inspect_bytes(b"a\xffB\"#{\n"), r#""a\xFFB\"\#{\n""#);
    }
}
