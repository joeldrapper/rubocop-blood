//! `Style/StringHashKeys`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_pair`: a pair whose key is a Parser `str`
//! (`(pair (str _) _)`), not a heredoc, whose value is valid in its
//! encoding, and whose hash is not an argument (or receiver) of a method that
//! takes an environment hash: `^^(send ...)` for `IO.popen`,
//! `Open3.capture2`/`capture2e`/`capture3`/`popen2`/`popen2e`/`popen3`,
//! `spawn`/`system` (bare or on `Kernel`) and `gsub`/`gsub!` (any receiver),
//! and `^^^(send ...)` for `Open3.pipeline*`, where the hash is a Parser
//! child of a Parser child of the call (`Open3.pipeline(['cmd', {...}])`).
//! The offense is the key; the correction replaces it with
//! `key.str_content.to_sym.inspect`.
//!
//! Parser shapes: a `StringNode` is a `str` unless it spans source lines
//! or is an empty `%q()`/`%()` (`dstr`s); `?a` is a `str`; `__FILE__` is a
//! `str` holding the file's path; interpolated strings (and adjacent
//! literals, `'a' 'b'`) are `dstr`s. The ancestor patterns are matched
//! top-down: from each matching call to the hashes that are Parser children
//! of it ([`hash_children`]).

use super::style_string_literals::{ValueEncoding, line_chunks};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, NodeList, StringNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/StringHashKeys";

const MSG: &str = "Prefer symbols instead of strings as hash keys.";

pub const COP: super::Cop = super::Cop {
    native: Some(&StringHashKeys),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A difftests (corpus + spec mini corpus), fixtures for every env-hash method (IO.popen, Open3.*, pipeline grandchildren, spawn/system, Kernel, ::cbase, csend, gsub/gsub!), str shapes (heredoc, dstr, %q()/%(), ?a, __FILE__, multiline), Symbol#inspect (bare names, control chars, US-ASCII vs UTF-8 escapes, astral), Latin-1/binary/US-ASCII/Shift_JIS/invalid UTF-8, CRLF, _1/it at Ruby 2.6 and 3.4, directives, Enabled/Safe config with -a/-A",
};

pub struct StringHashKeys;

struct Configured {
    safe: bool,
}

impl super::NativeCop for StringHashKeys {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters. `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
            exempt: HashSet::new(),
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        for o in &mut c.offenses {
            o.correction_safe = self.safe;
        }
        c.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    /// Ranges of hashes whose pairs `receive_environments_method?` matches.
    exempt: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_hash(node: &Node<'_>) -> bool {
    matches!(node, Node::HashNode { .. } | Node::KeywordHashNode { .. })
}

/// Which ancestor pattern a call is the `send` of.
enum EnvCall {
    /// `^^(send ...)`: the hash is a child of the call.
    Parent,
    /// `^^^(send ...)`: the hash is a grandchild.
    Grandparent,
}

fn env_call(call: &CallNode<'_>) -> Option<EnvCall> {
    use super::util::is_global_const;
    if call.is_safe_navigation() {
        return None;
    }
    let name = call.name().as_slice();
    let recv = call.receiver();
    let on = |c: &[u8]| recv.as_ref().is_some_and(|r| is_global_const(r, &[c]));
    match name {
        b"popen" if on(b"IO") => Some(EnvCall::Parent),
        b"capture2" | b"capture2e" | b"capture3" | b"popen2" | b"popen2e" | b"popen3"
            if on(b"Open3") =>
        {
            Some(EnvCall::Parent)
        }
        b"pipeline" | b"pipeline_r" | b"pipeline_rw" | b"pipeline_start" | b"pipeline_w"
            if on(b"Open3") =>
        {
            Some(EnvCall::Grandparent)
        }
        b"spawn" | b"system" if recv.is_none() || on(b"Kernel") => Some(EnvCall::Parent),
        b"gsub" | b"gsub!" => Some(EnvCall::Parent),
        _ => None,
    }
}

/// The Parser children of a `send` (a call without its literal block):
/// receiver, arguments, `&blk`.
fn send_children<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = call.receiver().into_iter().collect();
    v.extend(super::util::parser_args(call.arguments(), call.block()));
    v
}

/// A block body's Parser node when it is a single statement.
fn sole_statement<'pr>(body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    match body.and_then(|b| b.as_statements_node()) {
        Some(st) if st.body().len() == 1 => st.body().iter().collect(),
        _ => vec![],
    }
}

fn list<'pr>(l: NodeList<'pr>) -> Vec<Node<'pr>> {
    l.iter().collect()
}

/// The hashes among the Parser children of the Parser node `x` stands for.
fn hash_children<'pr>(x: &Node<'pr>) -> Vec<Node<'pr>> {
    let children: Vec<Node<'pr>> = match x {
        Node::ArrayNode { .. } => list(x.as_array_node().unwrap().elements()),
        Node::CallNode { .. } => {
            let call = x.as_call_node().unwrap();
            match call.block().and_then(|b| b.as_block_node()) {
                // A `block`: (block send args body).
                Some(b) => sole_statement(b.body()),
                None => send_children(&call),
            }
        }
        Node::LambdaNode { .. } => sole_statement(x.as_lambda_node().unwrap().body()),
        Node::SuperNode { .. } => {
            let s = x.as_super_node().unwrap();
            match s.block().and_then(|b| b.as_block_node()) {
                Some(b) => sole_statement(b.body()),
                None => super::util::parser_args(s.arguments(), s.block()),
            }
        }
        Node::ForwardingSuperNode { .. } => {
            let s = x.as_forwarding_super_node().unwrap();
            s.block()
                .map(|b| sole_statement(b.body()))
                .unwrap_or_default()
        }
        Node::YieldNode { .. } => x
            .as_yield_node()
            .unwrap()
            .arguments()
            .map(|a| list(a.arguments()))
            .unwrap_or_default(),
        Node::ReturnNode { .. } => x
            .as_return_node()
            .unwrap()
            .arguments()
            .map(|a| list(a.arguments()))
            .unwrap_or_default(),
        Node::BreakNode { .. } => x
            .as_break_node()
            .unwrap()
            .arguments()
            .map(|a| list(a.arguments()))
            .unwrap_or_default(),
        Node::NextNode { .. } => x
            .as_next_node()
            .unwrap()
            .arguments()
            .map(|a| list(a.arguments()))
            .unwrap_or_default(),
        Node::ParenthesesNode { .. } => match x.as_parentheses_node().unwrap().body() {
            Some(b) => match b.as_statements_node() {
                Some(st) => list(st.body()),
                None => vec![b],
            },
            None => vec![],
        },
        Node::BeginNode { .. } => {
            let b = x.as_begin_node().unwrap();
            if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
                vec![]
            } else {
                b.statements().map(|s| list(s.body())).unwrap_or_default()
            }
        }
        Node::SplatNode { .. } => x
            .as_splat_node()
            .unwrap()
            .expression()
            .into_iter()
            .collect(),
        Node::BlockArgumentNode { .. } => x
            .as_block_argument_node()
            .unwrap()
            .expression()
            .into_iter()
            .collect(),
        Node::DefinedNode { .. } => vec![x.as_defined_node().unwrap().value()],
        Node::AndNode { .. } => {
            let n = x.as_and_node().unwrap();
            vec![n.left(), n.right()]
        }
        Node::OrNode { .. } => {
            let n = x.as_or_node().unwrap();
            vec![n.left(), n.right()]
        }
        Node::RangeNode { .. } => {
            let n = x.as_range_node().unwrap();
            n.left().into_iter().chain(n.right()).collect()
        }
        Node::LocalVariableWriteNode { .. } => {
            vec![x.as_local_variable_write_node().unwrap().value()]
        }
        Node::InstanceVariableWriteNode { .. } => {
            vec![x.as_instance_variable_write_node().unwrap().value()]
        }
        Node::ClassVariableWriteNode { .. } => {
            vec![x.as_class_variable_write_node().unwrap().value()]
        }
        Node::GlobalVariableWriteNode { .. } => {
            vec![x.as_global_variable_write_node().unwrap().value()]
        }
        Node::ConstantWriteNode { .. } => vec![x.as_constant_write_node().unwrap().value()],
        Node::LocalVariableOrWriteNode { .. } => {
            vec![x.as_local_variable_or_write_node().unwrap().value()]
        }
        Node::LocalVariableAndWriteNode { .. } => {
            vec![x.as_local_variable_and_write_node().unwrap().value()]
        }
        Node::LocalVariableOperatorWriteNode { .. } => {
            vec![x.as_local_variable_operator_write_node().unwrap().value()]
        }
        Node::InstanceVariableOrWriteNode { .. } => {
            vec![x.as_instance_variable_or_write_node().unwrap().value()]
        }
        Node::IfNode { .. } => {
            let n = x.as_if_node().unwrap();
            let mut v = vec![n.predicate()];
            v.extend(sole_statement(n.statements().map(|s| s.as_node())));
            if let Some(e) = n.subsequent().and_then(|e| e.as_else_node()) {
                v.extend(sole_statement(e.statements().map(|s| s.as_node())));
            }
            v
        }
        Node::UnlessNode { .. } => {
            let n = x.as_unless_node().unwrap();
            let mut v = vec![n.predicate()];
            v.extend(sole_statement(n.statements().map(|s| s.as_node())));
            if let Some(e) = n.else_clause() {
                v.extend(sole_statement(e.statements().map(|s| s.as_node())));
            }
            v
        }
        Node::WhileNode { .. } => {
            let n = x.as_while_node().unwrap();
            let mut v = vec![n.predicate()];
            v.extend(sole_statement(n.statements().map(|s| s.as_node())));
            v
        }
        Node::UntilNode { .. } => {
            let n = x.as_until_node().unwrap();
            let mut v = vec![n.predicate()];
            v.extend(sole_statement(n.statements().map(|s| s.as_node())));
            v
        }
        Node::MultiWriteNode { .. } => vec![x.as_multi_write_node().unwrap().value()],
        // (case subject when... else) and (case_match subject in_pattern... else).
        Node::CaseNode { .. } => {
            let n = x.as_case_node().unwrap();
            let mut v: Vec<Node<'pr>> = n.predicate().into_iter().collect();
            if let Some(e) = n.else_clause() {
                v.extend(sole_statement(e.statements().map(|s| s.as_node())));
            }
            v
        }
        Node::CaseMatchNode { .. } => {
            let n = x.as_case_match_node().unwrap();
            let mut v: Vec<Node<'pr>> = n.predicate().into_iter().collect();
            if let Some(e) = n.else_clause() {
                v.extend(sole_statement(e.statements().map(|s| s.as_node())));
            }
            v
        }
        // (for var collection body).
        Node::ForNode { .. } => {
            let n = x.as_for_node().unwrap();
            let mut v = vec![n.collection()];
            v.extend(sole_statement(n.statements().map(|s| s.as_node())));
            v
        }
        Node::DefNode { .. } => sole_statement(x.as_def_node().unwrap().body()),
        Node::ClassNode { .. } => {
            let n = x.as_class_node().unwrap();
            let mut v: Vec<Node<'pr>> = n.superclass().into_iter().collect();
            v.extend(sole_statement(n.body()));
            v
        }
        Node::ModuleNode { .. } => sole_statement(x.as_module_node().unwrap().body()),
        Node::SingletonClassNode { .. } => {
            let n = x.as_singleton_class_node().unwrap();
            let mut v = vec![n.expression()];
            v.extend(sole_statement(n.body()));
            v
        }
        _ => write_value(x).into_iter().collect(),
    };
    children.into_iter().filter(is_hash).collect()
}

/// The value of an assignment Prism splits into its own node kinds:
/// Parser's `(op_asgn target op value)`, `(or_asgn target value)`,
/// `(and_asgn target value)` and `(casgn scope name value)`.
fn write_value<'pr>(x: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! value {
        ($($kind:ident => $as:ident),* $(,)?) => {
            match x {
                $(Node::$kind { .. } => Some(x.$as().unwrap().value()),)*
                _ => None,
            }
        };
    }
    value!(
        InstanceVariableAndWriteNode => as_instance_variable_and_write_node,
        InstanceVariableOperatorWriteNode => as_instance_variable_operator_write_node,
        ClassVariableOrWriteNode => as_class_variable_or_write_node,
        ClassVariableAndWriteNode => as_class_variable_and_write_node,
        ClassVariableOperatorWriteNode => as_class_variable_operator_write_node,
        GlobalVariableOrWriteNode => as_global_variable_or_write_node,
        GlobalVariableAndWriteNode => as_global_variable_and_write_node,
        GlobalVariableOperatorWriteNode => as_global_variable_operator_write_node,
        ConstantOrWriteNode => as_constant_or_write_node,
        ConstantAndWriteNode => as_constant_and_write_node,
        ConstantOperatorWriteNode => as_constant_operator_write_node,
        ConstantPathWriteNode => as_constant_path_write_node,
        ConstantPathOrWriteNode => as_constant_path_or_write_node,
        ConstantPathAndWriteNode => as_constant_path_and_write_node,
        ConstantPathOperatorWriteNode => as_constant_path_operator_write_node,
        IndexOrWriteNode => as_index_or_write_node,
        IndexAndWriteNode => as_index_and_write_node,
        IndexOperatorWriteNode => as_index_operator_write_node,
        CallOrWriteNode => as_call_or_write_node,
        CallAndWriteNode => as_call_and_write_node,
        CallOperatorWriteNode => as_call_operator_write_node,
    )
}

impl Checker<'_, '_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        let Some(kind) = env_call(call) else {
            return;
        };
        let children = send_children(call);
        let hashes: Vec<Node<'_>> = match kind {
            EnvCall::Parent => children.into_iter().filter(is_hash).collect(),
            EnvCall::Grandparent => children.iter().flat_map(hash_children).collect(),
        };
        for h in hashes {
            self.exempt.insert(range(&h));
        }
    }

    fn on_hash(&mut self, hash: &Node<'_>, elements: NodeList<'_>) {
        if self.exempt.contains(&range(hash)) {
            return;
        }
        for e in &elements {
            let Some(pair) = e.as_assoc_node() else {
                continue;
            };
            self.on_pair(&pair.key());
        }
    }

    fn on_pair(&mut self, key: &Node<'_>) {
        // `__FILE__`'s string is UTF-8 whatever the source's encoding.
        let mut enc = self.enc;
        let value = match key {
            Node::StringNode { .. } => {
                let s = key.as_string_node().unwrap();
                if !self.string_is_str(&s) {
                    return;
                }
                // `heredoc?`
                if s.opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"<<"))
                {
                    return;
                }
                self.str_value(&s)
            }
            Node::SourceFileNode { .. } => {
                if matches!(enc, ValueEncoding::Binary) {
                    enc = ValueEncoding::Utf8;
                }
                self.file.path.as_os_str().as_encoded_bytes().to_vec()
            }
            _ => return,
        };
        if !matches!(enc, ValueEncoding::Binary) && std::str::from_utf8(&value).is_err() {
            return;
        }
        let (begin, end) = range(key);
        let replacement = sym_inspect(&value, enc);
        let o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        );
        self.offenses.push(o);
    }

    /// Whether a `StringNode` is a Parser `str` (not a `dstr`).
    fn string_is_str(&self, s: &StringNode<'_>) -> bool {
        let Some(open) = s.opening_loc() else {
            return true;
        };
        let open = open.as_slice();
        let content = s.content_loc();
        let (cb, ce) = (content.start() as usize, content.end() as usize);
        if open.starts_with(b"<<") {
            return self.src[cb..ce].iter().filter(|&&b| b == b'\n').count() == 1;
        }
        if open == b"?" {
            return true;
        }
        let interpolating = !(open == b"'" || open.starts_with(b"%q"));
        if line_chunks(self.src, cb, ce, interpolating).len() > 1 {
            return false;
        }
        !(open.starts_with(b"%") && s.unescaped().is_empty())
    }

    /// The value of a Parser `str`, as upstream's Ruby string holds it.
    fn str_value(&self, s: &StringNode<'_>) -> Vec<u8> {
        let value = s.unescaped();
        if let ValueEncoding::Transcoded(source) = self.enc
            && !value.is_ascii()
        {
            let c = s.content_loc();
            let (cb, ce) = (c.start() as usize, c.end() as usize);
            if &self.src[cb..ce] == value {
                return source.text(cb, ce).into_owned().into_bytes();
            }
            // Parser lexes the source transcoded to UTF-8: literal
            // characters become UTF-8, escapes keep their bytes. Reparse
            // the transcoded literal to get that value.
            let l = s.location();
            let text = source
                .text(l.start() as usize, l.end() as usize)
                .into_owned();
            let parse = ruby_prism::parse(text.as_bytes());
            let reparsed = parse
                .node()
                .as_program_node()
                .and_then(|p| p.statements().body().iter().next())
                .and_then(|n| n.as_string_node().map(|n| n.unescaped().to_vec()));
            return reparsed
                .unwrap_or_else(|| String::from_utf8_lossy(value).into_owned().into_bytes());
        }
        value.to_vec()
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.on_hash(&node.as_node(), node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.on_hash(&node.as_node(), node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }
}

/// `Symbol#inspect` of `String#to_sym`, as UTF-8 bytes (a binary source's
/// own bytes).
fn sym_inspect(name: &[u8], enc: ValueEncoding<'_>) -> Vec<u8> {
    let mut s = vec![b':'];
    if symbol::symname(name, matches!(enc, ValueEncoding::Binary)) {
        s.extend_from_slice(name);
    } else if matches!(enc, ValueEncoding::Binary) || name.is_ascii() {
        // `String#to_sym` gives an ASCII-only name the US-ASCII encoding,
        // whose `inspect` escapes control bytes as `\xNN`, not `\uNNNN`.
        s.extend(symbol::binary_inspect(name).into_bytes());
    } else {
        s.extend(symbol::utf8_inspect(name, symbol::utf8_external()).into_bytes());
    }
    s
}

/// Ruby's `String#inspect` and `Symbol#inspect` pieces (copied from
/// `Lint/LiteralInInterpolation`, which keeps them private).
pub mod symbol {
    /// Whether Ruby's `Encoding.default_external` is UTF-8 (otherwise
    /// US-ASCII).
    pub fn utf8_external() -> bool {
        static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *UTF8.get_or_init(|| {
            matches!(
                crate::source::encodings::Encoding::find("external"),
                Ok(Some(e)) if e.name == "UTF-8"
            )
        })
    }

    /// Whether `String#inspect` prints the character as is: `[[:print:]]`,
    /// and only ASCII when the external encoding is not UTF-8.
    fn printable(c: char, utf8_external: bool) -> bool {
        (utf8_external || c.is_ascii()) && crate::unicode::is_print(c)
    }

    /// Ruby's `String#inspect` for a UTF-8 string, invalid bytes as `\xNN`.
    pub fn utf8_inspect(s: &[u8], utf8_external: bool) -> String {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for chunk in s.utf8_chunks() {
            let valid = chunk.valid();
            let mut chars = valid.chars().peekable();
            while let Some(c) = chars.next() {
                match c {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
                    '\n' => out.push_str("\\n"),
                    '\t' => out.push_str("\\t"),
                    '\r' => out.push_str("\\r"),
                    '\x0c' => out.push_str("\\f"),
                    '\x0b' => out.push_str("\\v"),
                    '\x08' => out.push_str("\\b"),
                    '\x07' => out.push_str("\\a"),
                    '\x1b' => out.push_str("\\e"),
                    c if printable(c, utf8_external) => out.push(c),
                    c if (c as u32) > 0xffff => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
                    c => out.push_str(&format!("\\u{:04X}", c as u32)),
                }
            }
            for b in chunk.invalid() {
                out.push_str(&format!("\\x{b:02X}"));
            }
        }
        out.push('"');
        out
    }

    /// Ruby's `String#inspect` for an ASCII-8BIT string.
    pub fn binary_inspect(s: &[u8]) -> String {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for (i, &b) in s.iter().enumerate() {
            match b {
                b'"' => out.push_str("\\\""),
                b'\\' => out.push_str("\\\\"),
                b'#' if matches!(s.get(i + 1), Some(b'{' | b'$' | b'@')) => out.push_str("\\#"),
                b'\n' => out.push_str("\\n"),
                b'\t' => out.push_str("\\t"),
                b'\r' => out.push_str("\\r"),
                0x0c => out.push_str("\\f"),
                0x0b => out.push_str("\\v"),
                0x08 => out.push_str("\\b"),
                0x07 => out.push_str("\\a"),
                0x1b => out.push_str("\\e"),
                0x20..=0x7e => out.push(b as char),
                _ => out.push_str(&format!("\\x{b:02X}")),
            }
        }
        out.push('"');
        out
    }

    /// `rb_str_symname_p`: whether `Symbol#inspect` prints the name bare.
    pub fn symname(name: &[u8], binary: bool) -> bool {
        let utf8 = utf8_external();
        if name.contains(&0) {
            return false;
        }
        if binary {
            if !name.iter().all(|&b| (0x20..=0x7e).contains(&b)) {
                return false;
            }
        } else {
            let Ok(s) = std::str::from_utf8(name) else {
                return false;
            };
            if !s.chars().all(|c| printable(c, utf8)) {
                return false;
            }
        }
        symname_type(name)
    }

    /// `rb_enc_symname_type(..., IDSET_ATTRSET_FOR_SYNTAX) != -1`.
    fn symname_type(name: &[u8]) -> bool {
        #[derive(PartialEq)]
        enum Id {
            Local,
            Global,
            Instance,
            Class,
        }
        let Some(&first) = name.first() else {
            return false;
        };
        let at = |i: usize| name.get(i).copied();
        let (ty, start) = match first {
            b'$' => {
                if special_global_name(&name[1..]) {
                    return true;
                }
                (Id::Global, 1)
            }
            b'@' => {
                if at(1) == Some(b'@') {
                    (Id::Class, 2)
                } else {
                    (Id::Instance, 1)
                }
            }
            b'<' => {
                let m = match (at(1), at(2)) {
                    (Some(b'<'), _) => 2,
                    (Some(b'='), Some(b'>')) => 3,
                    (Some(b'='), _) => 2,
                    _ => 1,
                };
                return m == name.len();
            }
            b'>' => {
                let m = if matches!(at(1), Some(b'>' | b'=')) {
                    2
                } else {
                    1
                };
                return m == name.len();
            }
            b'=' => {
                let m = match (at(1), at(2)) {
                    (Some(b'~'), _) => 2,
                    (Some(b'='), Some(b'=')) => 3,
                    (Some(b'='), _) => 2,
                    _ => return false,
                };
                return m == name.len();
            }
            b'*' => {
                let m = if at(1) == Some(b'*') { 2 } else { 1 };
                return m == name.len();
            }
            b'+' | b'-' => {
                let m = if at(1) == Some(b'@') { 2 } else { 1 };
                return m == name.len();
            }
            b'|' | b'^' | b'&' | b'/' | b'%' | b'~' | b'`' => return name.len() == 1,
            b'[' if at(1) == Some(b']') => {
                let m = if at(2) == Some(b'=') { 3 } else { 2 };
                return m == name.len();
            }
            b'!' => {
                if name.len() == 1 {
                    return true;
                }
                return matches!(at(1), Some(b'=' | b'~')) && name.len() == 2;
            }
            _ => (Id::Local, 0),
        };
        let ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric() || !b.is_ascii();
        let mut m = start;
        match at(m) {
            Some(b) if b == b'_' || b.is_ascii_alphabetic() || !b.is_ascii() => {}
            _ => return false,
        }
        while m < name.len() && ident(name[m]) {
            m += 1;
        }
        if m == name.len() {
            return true;
        }
        match name[m] {
            b'?' | b'!' => ty == Id::Local && m + 1 == name.len(),
            b'=' => ty == Id::Local && m + 1 == name.len(),
            _ => false,
        }
    }

    /// `is_special_global_name` on the name after `$`.
    fn special_global_name(rest: &[u8]) -> bool {
        let Some(&first) = rest.first() else {
            return false;
        };
        if b"~*$?!@/\\;,.=:<>\"&`'+0".contains(&first) {
            return rest.len() == 1;
        }
        if first == b'-' {
            let Some(&next) = rest.get(1) else {
                return false;
            };
            if next == b'_' || next.is_ascii_alphanumeric() {
                return rest.len() == 2;
            }
            if !next.is_ascii() {
                let len = std::str::from_utf8(&rest[1..])
                    .ok()
                    .and_then(|s| s.chars().next())
                    .map_or(1, char::len_utf8);
                return rest.len() == 1 + len;
            }
            return rest.len() == 1;
        }
        first.is_ascii_digit() && rest.iter().all(u8::is_ascii_digit)
    }
}
