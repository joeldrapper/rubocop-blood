//! `Bundler/DuplicatedGem`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_new_investigation`:
//!
//! * `def_node_search :gem_declarations, '(send nil? :gem str ...)'` over the
//!   whole AST (pre-order), grouped with `group_by(&:first_argument)`
//!   (Parser node `hash`/`eql?`), keeping groups of two or more that are not
//!   a "conditional declaration".
//! * A group is conditional when the first declaration's nearest non-`begin`
//!   ancestor is an `if` (root: that `if`) or a `when` (root: its `case`),
//!   and every declaration of the group is "within" the root: some branch of
//!   `root.branches` (`IfNode#branches` flattens an `elsif` chain, a ternary
//!   has both branches, a modifier or `else`-less `if` only its `if_branch`;
//!   `CaseNode#branches` is the `when` bodies plus the `else` body) is `==`
//!   to the declaration or has it among its `child_nodes`. `==` is Parser's
//!   structural equality, so an identical declaration anywhere else in the
//!   file counts as within the conditional too.
//! * Every declaration after the first of a group is reported, with the
//!   gem's name and the first declaration's line, on a range that starts at
//!   the `send` and is `last_column - column` characters long on its first
//!   line (`RangeHelp#source_range`): a multi-line declaration's range ends
//!   at its last line's end column counted from the first line (possibly
//!   running past that line, or empty). No configuration, no autocorrect.
//! * The message is `format(MSG, gem_name: node.first_argument.to_a.first,
//!   ...)`: the `str`'s value keeps its encoding, so in a binary source a
//!   non-ASCII name makes a binary message flagged 7-bit, and a name with
//!   bytes that are invalid UTF-8 (escapes in any other source, which Parser
//!   transcodes to UTF-8) a broken UTF-8 one, which upstream's formatters
//!   raise on (`Offense::message_state`). Encodings also decide `==`: in a
//!   binary source parser_whitequark keeps a literal with a `\u` escape
//!   UTF-8 (Prism's translation makes it binary), and `__FILE__` is the
//!   UTF-8 path under both, so neither is `==` to a binary literal of the
//!   same non-ASCII bytes (`EncSig`).
//!
//! Parser shapes over Prism:
//!
//! * The `send` is a receiver-less `CallNode` named `gem`; with a literal
//!   block it is the `send` child of a Parser `block` (whose `send` range
//!   excludes the block, `util::send_range`). Its first Parser argument must
//!   be a `str`: [`util::ParserEq`] renders a node as Parser does (a string
//!   spanning lines or a multi-line heredoc is a `dstr`, `__FILE__` and `?a`
//!   are `str`), and its rendering is the grouping key (with
//!   parser_whitequark's stale `<<~` hash quirk) and the structural `==`.
//! * Ancestors: Prism's `StatementsNode`, `ParenthesesNode`, `ElseNode`,
//!   `ArgumentsNode` and `EmbeddedStatementsNode` are skipped (Parser has no
//!   node there, or a `begin`); `IfNode`/`UnlessNode` are Parser `if`
//!   (ternaries, modifiers and `elsif` included), `WhenNode` a `when`.
//! * A Parser body is nil, one statement, or a `begin` of several; a
//!   `begin`'s `child_nodes` are its statements. Other nodes' children come
//!   from Prism's direct children, with Prism-only wrappers (arguments,
//!   statements, `else`) looked through, and the shapes that differ handled
//!   explicitly (a call with a literal block, `begin`/`rescue`, `rescue`
//!   modifiers, attribute op-assigns, `super` with a block).

use super::nodes::{Id, NodeIndex};
use super::util::{ParserEq, literal_block, offense, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::rstring::{Enc, State};
use crate::source::LineIndex;
use ruby_prism::{
    CallNode, Node, SourceFileNode, StatementsNode, StringNode, SymbolNode, Visit, XStringNode,
};
use std::collections::HashMap;

pub const COP_NAME: &str = "Bundler/DuplicatedGem";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicatedGem),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), fixtures for Include (default *.gemfile/Gemfile/gems.rb, non-matching files, custom Include via -c), if/elsif/unless/ternary/case-when conditionals and structural ==, str/dstr/sym/%q/heredoc/multi-line str/__FILE__/?c, blocks, numblock/it at Ruby 2.6 and 3.4, self./csend/cbase receivers, multi-line ranges, begin/rescue, parens, disable directive, CRLF, BOM; encodings: escaped vs literal names (\\x, \\u, octal, %Q/%q, single-quoted, heredocs, ?c, multi-line str, conditionals, blocks, extra args/hash values, multi-line ranges, CRLF) in ISO-8859-1, Windows-1252, Shift_JIS (0x5C trail byte), EUC-JP, UTF-8, binary and no magic comment; messages byte for byte (progress, json, -P, at Ruby 2.7 and 3.4): the gem name keeps its Ruby encoding through `format` (binary non-ASCII: a binary string flagged 7-bit, printed raw; invalid UTF-8 from escapes in UTF-8, US-ASCII, ISO-8859-1, Windows-1252 or Shift_JIS sources: upstream's formatters raise, reproduced), and in a binary source a non-ASCII UTF-8 value is not `==` to a binary one of the same bytes (grouping and the conditional check): parser_whitequark's `\\u` literals (str, dstr/dsym parts, %W/%I, heredoc, ?c, xstr, symbols; Prism's translation makes them binary) and `__FILE__` under a non-ASCII directory (UTF-8 under both parsers); no autocorrect upstream",
};

pub struct DuplicatedGem;

struct Cfg;

impl super::NativeCop for DuplicatedGem {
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
}

/// One `gem` declaration found by the search.
struct Decl<'pr> {
    call: CallNode<'pr>,
    /// The conditional root (`if`, or the `case` of a `when`) when the
    /// declaration's nearest non-`begin` Parser ancestor is an `if`/`when`.
    root: Option<Node<'pr>>,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let path = file.path.as_os_str().as_bytes();
        // Parser transcodes a source that is neither UTF-8 nor binary to
        // UTF-8 before lexing: a literal character changes bytes, while the
        // bytes of an escape (`"\xC3\xA9"`) do not, so `"\xC3\xA9"` and a
        // literal `é` are the same `str`. Walk Prism's parse of that UTF-8
        // text (the encoding locked, as Parser's buffer is), mapping
        // positions back by line and character column.
        let transcoded = !enc.is_binary() && !enc.name.eq_ignore_ascii_case("UTF-8");
        let utf8_text: Vec<u8>;
        let opts;
        let reparse;
        let (src, root, idx) = if transcoded {
            utf8_text = file
                .source
                .decode_bytes(&file.source.raw)
                .into_owned()
                .into_bytes();
            opts = ruby_prism::Options::default()
                .encoding("UTF-8")
                .encoding_locked(true)
                .build();
            reparse = ruby_prism::parse_with_options(&utf8_text, &opts);
            (
                &utf8_text[..],
                reparse.node(),
                std::borrow::Cow::Owned(LineIndex::new(&utf8_text)),
            )
        } else {
            (
                &file.source.raw[..],
                file.parse.node(),
                std::borrow::Cow::Borrowed(file.source.line_index()),
            )
        };
        // `group_by` (`hash`/`eql?`) and `==`: they differ only in the
        // stale `<<~` hash.
        let hash_eq = ParserEq {
            src,
            file_path: Some(path),
            fold_signed_numeric: whitequark,
            legacy_static_regexp: false,
            it_blocks: crate::cops::util::parser_it_blocks(file.config),
            stale_heredoc_hash: whitequark,
            transcoded: false,
            numblock: true,
        };
        let eq = ParserEq {
            stale_heredoc_hash: false,
            ..hash_eq
        };
        let mut w = Walker {
            eq: &hash_eq,
            source: file.source,
            utf8: transcoded,
            sig: EncSig {
                binary: enc.is_binary(),
                utf8_escapes: whitequark && enc.is_binary(),
                path_ascii: path.is_ascii(),
            },
            decls: vec![],
            keys: HashMap::new(),
            groups: vec![],
        };
        // The shared walk, or (for the transcoded parse) one of its own.
        let own;
        let nodes = if transcoded {
            own = NodeIndex::build(&root);
            &own
        } else {
            file.nodes()
        };
        for (id, call) in nodes.calls() {
            w.check(nodes, id, &call);
        }

        let mut offenses: Vec<Offense> = vec![];
        for (name, group) in &w.groups {
            if group.len() < 2 || conditional_declaration(&eq, w.sig, &w.decls, group) {
                continue;
            }
            let first = &w.decls[group[0]];
            let first_line = idx.line_of(first.call.location().start() as usize) + 1;
            for &i in &group[1..] {
                let (begin, end) = offense_range(file, &idx, &w.decls[i].call);
                if offenses.iter().any(|o| o.begin == begin && o.end == end) {
                    continue;
                }
                // `format(MSG, gem_name: value, ...)`: a binary value with
                // non-ASCII bytes makes a binary string flagged 7-bit, an
                // invalid UTF-8 one a UTF-8 string with an unknown (broken)
                // coderange; what the formatters print or raise then
                // follows from that state.
                let (bytes, value_enc) = name;
                let state = match value_enc {
                    Enc::Binary if !bytes.is_ascii() => Some(State::FORMATTED_BINARY),
                    Enc::Utf8 if std::str::from_utf8(bytes).is_err() => Some(State {
                        enc: Enc::Utf8,
                        cr: None,
                    }),
                    _ => None,
                };
                let quoted = match state {
                    Some(_) => crate::rstring::spell(bytes),
                    None => String::from_utf8_lossy(bytes).into_owned(),
                };
                let msg = format!(
                    "Gem `{quoted}` requirements already given on line {first_line} of the Gemfile."
                );
                offenses.push(
                    offense(COP_NAME, Severity::Convention, msg, begin, end, None)
                        .with_message_state(state),
                );
            }
        }
        offenses
    }
}

/// `source_range(buffer, first_line, column...last_column)` for the `send`,
/// whose offsets index the walked text (`idx`): its line and character
/// columns carry over to the file.
fn offense_range(
    file: &super::FileContext<'_>,
    idx: &LineIndex,
    call: &CallNode<'_>,
) -> (usize, usize) {
    let (begin, end) = send_range(call);
    let (line, column) = idx.line_col(begin);
    let last_column = idx.line_col(end).1;
    let len = last_column.saturating_sub(column);
    let file_idx = file.source.line_index();
    let start = file_idx.char_offset(file_idx.line_start(line - 1)) + column;
    (
        super::util::byte_at_char(file.source, start),
        super::util::byte_at_char(file.source, start + len),
    )
}

struct Walker<'a, 'pr> {
    eq: &'a ParserEq<'a>,
    /// For string values as Parser's UTF-8 buffer has them.
    source: &'a crate::source::SourceFile,
    /// The walked parse is of the file transcoded to UTF-8, so values are
    /// already as Parser has them.
    utf8: bool,
    /// See [`EncSig`].
    sig: EncSig,
    decls: Vec<Decl<'pr>>,
    /// Grouping key -> index into `groups`.
    keys: HashMap<Vec<u8>, usize>,
    /// (gem name's value and its encoding, declaration indices), in
    /// first-seen order.
    groups: Vec<((Vec<u8>, Enc), Vec<usize>)>,
}

impl<'pr> Walker<'_, 'pr> {
    /// The conditional root for a declaration, from its ancestors as the
    /// old walk's stack held them: those entered through `Visit::visit`.
    fn root(&self, nodes: &NodeIndex<'pr>, id: Id, call: &CallNode<'pr>) -> Option<Node<'pr>> {
        if literal_block(call).is_some() {
            // The Parser parent of the `send` is its `block`.
            return None;
        }
        // The stack had the call itself on top only if it was entered.
        let mut it = nodes
            .ancestors(id)
            .filter(|&a| nodes.entered(a))
            .skip(usize::from(!nodes.entered(id)))
            .map(|a| nodes.node(a));
        let parent = it.find(|a| {
            a.as_statements_node().is_none()
                && a.as_parentheses_node().is_none()
                && a.as_else_node().is_none()
                && a.as_arguments_node().is_none()
                && a.as_embedded_statements_node().is_none()
        })?;
        if parent.as_if_node().is_some() || parent.as_unless_node().is_some() {
            dup_root(parent)
        } else if parent.as_when_node().is_some() {
            it.next().and_then(dup_root)
        } else {
            None
        }
    }
}

/// A new handle on an `if`/`unless`/`case` node (Prism nodes are not
/// `Copy`).
fn dup_root<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    if let Some(n) = node.as_if_node() {
        Some(n.as_node())
    } else if let Some(n) = node.as_unless_node() {
        Some(n.as_node())
    } else {
        node.as_case_node().map(|n| n.as_node())
    }
}

impl<'pr> Walker<'_, 'pr> {
    fn check(&mut self, nodes: &NodeIndex<'pr>, id: Id, node: &CallNode<'pr>) {
        if node.receiver().is_none()
            && node.name().as_slice() == b"gem"
            && let Some(first) = parser_args(node.arguments(), node.block())
                .into_iter()
                .next()
        {
            let mut key = self.eq.sexp(&first);
            if key.starts_with(b"(str ") || key.starts_with(b"(str?") {
                let name = if let Some(s) = first.as_string_node() {
                    let enc = if self.source.encoding().is_binary()
                        && !(self.sig.utf8_escapes && s.is_forced_utf8_encoding())
                    {
                        Enc::Binary
                    } else {
                        Enc::Utf8
                    };
                    let value = if self.utf8 {
                        s.unescaped().to_vec()
                    } else {
                        super::bundler_gem_comment::gem_declaration::utf8_value(self.source, &s)
                    };
                    (value, enc)
                } else {
                    // `__FILE__`: the buffer name.
                    (self.eq.file_path.unwrap_or_default().to_vec(), Enc::Utf8)
                };
                key.extend(self.sig.of([first]));
                let i = self.decls.len();
                self.decls.push(Decl {
                    call: node.as_node().as_call_node().expect("call"),
                    root: self.root(nodes, id, node),
                });
                match self.keys.get(&key) {
                    Some(&g) => self.groups[g].1.push(i),
                    None => {
                        self.keys.insert(key, self.groups.len());
                        self.groups.push((name, vec![i]));
                    }
                }
            }
        }
    }
}

/// A Parser branch body: one node, or the statements of a `begin`.
enum Branch<'pr> {
    Single(Node<'pr>),
    Begin(Vec<Node<'pr>>),
}

/// The Parser body for a Prism statements list (`nil` when empty).
fn body<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<Branch<'pr>> {
    let mut s: Vec<Node<'pr>> = stmts?.body().iter().collect();
    match s.len() {
        0 => None,
        1 => s.pop().map(Branch::Single),
        _ => Some(Branch::Begin(s)),
    }
}

/// `root.branches.compact`.
fn branches<'pr>(root: &Node<'pr>, out: &mut Vec<Branch<'pr>>) {
    if let Some(n) = root.as_if_node() {
        out.extend(body(n.statements()));
        let ternary = n.if_keyword_loc().is_none();
        match n.subsequent() {
            Some(sub) if !ternary && sub.as_if_node().is_some() => {
                // `elsif`: its own branches.
                branches(&sub, out);
            }
            Some(sub) => {
                if let Some(e) = sub.as_else_node() {
                    out.extend(body(e.statements()));
                }
            }
            None => {}
        }
    } else if let Some(n) = root.as_unless_node() {
        out.extend(body(n.statements()));
        if let Some(e) = n.else_clause() {
            out.extend(body(e.statements()));
        }
    } else if let Some(n) = root.as_case_node() {
        for w in &n.conditions() {
            if let Some(w) = w.as_when_node() {
                out.extend(body(w.statements()));
            }
        }
        if let Some(e) = n.else_clause() {
            out.extend(body(e.statements()));
        }
    }
}

/// `conditional_declaration?(nodes)`.
fn conditional_declaration(
    eq: &ParserEq<'_>,
    sig: EncSig,
    decls: &[Decl<'_>],
    group: &[usize],
) -> bool {
    let Some(root) = &decls[group[0]].root else {
        return false;
    };
    let mut bs = vec![];
    branches(root, &mut bs);
    let send_sexp = |c: &CallNode<'_>| send_sexp(eq, sig, c);
    let as_send = |n: &Node<'_>| {
        n.as_call_node()
            .filter(|c| literal_block(c).is_none())
            .map(|c| send_sexp(&c))
    };
    group.iter().all(|&i| {
        let target = send_sexp(&decls[i].call);
        bs.iter().any(|b| match b {
            Branch::Single(s) => {
                as_send(s).is_some_and(|x| x == target)
                    || child_sends(s).iter().any(|c| send_sexp(c) == target)
            }
            Branch::Begin(stmts) => stmts
                .iter()
                .any(|s| as_send(s).is_some_and(|x| x == target)),
        })
    })
}

/// The encodings of the values `ParserEq` leaves out. In a binary source
/// a literal's value is a binary string, except that parser_whitequark
/// keeps one with a `\u` escape UTF-8 (Prism's translation makes it binary
/// too), while `__FILE__`'s value, the buffer name, is the path as a UTF-8
/// string under both parsers. A non-ASCII UTF-8 string is not `==` to a
/// binary one of the same bytes, so nodes `ParserEq` renders alike can
/// differ for Parser. (In any other source every value is UTF-8.)
#[derive(Clone, Copy)]
struct EncSig {
    /// The source is binary: the signature is on.
    binary: bool,
    /// parser_whitequark: a literal with a `\u` escape is UTF-8.
    utf8_escapes: bool,
    /// `__FILE__`'s value is ASCII, so comparable to anything.
    path_ascii: bool,
}

impl EncSig {
    /// For each value in `nodes` (strings, string parts, `?c`, `%w`
    /// elements, symbols, `__FILE__`) with non-ASCII bytes, in order,
    /// whether it is UTF-8 or binary. Structurally equal nodes have their
    /// values in the same order, so equal signatures mean equal encodings.
    fn of<'pr>(self, nodes: impl IntoIterator<Item = Node<'pr>>) -> Vec<u8> {
        struct Sig(EncSig, Vec<u8>);
        impl Sig {
            fn push(&mut self, value: &[u8], forced_utf8: bool) {
                if !value.is_ascii() {
                    let utf8 = self.0.utf8_escapes && forced_utf8;
                    self.1.push(if utf8 { b'u' } else { b'b' });
                }
            }
        }
        impl<'pr> Visit<'pr> for Sig {
            fn visit_string_node(&mut self, n: &StringNode<'pr>) {
                self.push(n.unescaped(), n.is_forced_utf8_encoding());
            }
            fn visit_x_string_node(&mut self, n: &XStringNode<'pr>) {
                self.push(n.unescaped(), n.is_forced_utf8_encoding());
            }
            fn visit_symbol_node(&mut self, n: &SymbolNode<'pr>) {
                self.push(n.unescaped(), n.is_forced_utf8_encoding());
            }
            fn visit_source_file_node(&mut self, _: &SourceFileNode<'pr>) {
                if !self.0.path_ascii {
                    self.1.push(b'u');
                }
            }
        }
        let mut sig = Sig(self, vec![]);
        if self.binary {
            for n in nodes {
                sig.visit(&n);
            }
        }
        sig.1
    }
}

/// The Parser `send`/`csend` rendering of a call, without its literal block
/// (and its [`EncSig`]).
fn send_sexp(eq: &ParserEq<'_>, sig: EncSig, call: &CallNode<'_>) -> Vec<u8> {
    let mut out: Vec<u8> = if call.is_safe_navigation() {
        b"(csend".to_vec()
    } else {
        b"(send".to_vec()
    };
    match call.receiver() {
        Some(r) => {
            out.push(b' ');
            out.extend(eq.sexp(&r));
        }
        None => out.extend_from_slice(b" nil"),
    }
    let name = call.name().as_slice();
    out.push(b' ');
    out.extend_from_slice(format!("{}:", name.len()).as_bytes());
    out.extend_from_slice(name);
    let args = parser_args(call.arguments(), call.block());
    for a in &args {
        out.push(b' ');
        out.extend(eq.sexp(a));
    }
    out.push(b')');
    out.extend(sig.of(call.receiver().into_iter().chain(args)));
    out
}

/// The Parser `send` children (`child_nodes`) of a single-node body.
fn child_sends<'pr>(node: &Node<'pr>) -> Vec<CallNode<'pr>> {
    let sends = |v: Vec<Node<'pr>>| -> Vec<CallNode<'pr>> {
        v.into_iter()
            .filter_map(|n| n.as_call_node())
            .filter(|c| literal_block(c).is_none())
            .collect()
    };
    let single = |s: Option<Node<'pr>>| -> Vec<Node<'pr>> {
        match s.and_then(|b| b.as_statements_node()) {
            Some(st) if st.body().len() == 1 => st.body().iter().collect(),
            _ => vec![],
        }
    };
    if let Some(c) = node.as_call_node() {
        if let Some(b) = literal_block(&c) {
            // `(block (send ...) (args) body)`.
            let mut v = vec![c];
            v.extend(sends(single(b.body())));
            return v;
        }
        let mut v: Vec<Node<'pr>> = c.receiver().into_iter().collect();
        v.extend(parser_args(c.arguments(), c.block()));
        return sends(v);
    }
    if let Some(p) = node.as_parentheses_node() {
        return match p.body() {
            Some(b) => match b.as_statements_node() {
                Some(st) => sends(st.body().iter().collect()),
                None => sends(vec![b]),
            },
            None => vec![],
        };
    }
    if let Some(b) = node.as_begin_node() {
        if b.rescue_clause().is_some() || b.ensure_clause().is_some() {
            return vec![];
        }
        return sends(
            b.statements()
                .map(|s| s.body().iter().collect())
                .unwrap_or_default(),
        );
    }
    if let Some(r) = node.as_rescue_modifier_node() {
        return sends(vec![r.expression()]);
    }
    if let Some(n) = node.as_call_operator_write_node() {
        return sends(vec![n.value()]);
    }
    if let Some(n) = node.as_call_and_write_node() {
        return sends(vec![n.value()]);
    }
    if let Some(n) = node.as_call_or_write_node() {
        return sends(vec![n.value()]);
    }
    if let Some(n) = node.as_index_operator_write_node() {
        return sends(vec![n.value()]);
    }
    if let Some(n) = node.as_index_and_write_node() {
        return sends(vec![n.value()]);
    }
    if let Some(n) = node.as_index_or_write_node() {
        return sends(vec![n.value()]);
    }
    let super_block = node.as_super_node().and_then(|s| s.block()).or_else(|| {
        node.as_forwarding_super_node()
            .and_then(|s| s.block().map(|b| b.as_node()))
    });
    if let Some(b) = super_block.and_then(|b| b.as_block_node()) {
        // `(block (super ...) (args) body)`.
        return sends(single(b.body()));
    }
    let mut k = Kids {
        depth: 0,
        counted: vec![],
        out: vec![],
    };
    k.visit(node);
    k.out
}

/// Collects a node's direct Prism children that are calls without a literal
/// block, looking through statements (a single statement; several are a
/// Parser `begin`), arguments and `else` wrappers.
struct Kids<'pr> {
    depth: usize,
    /// Per entered branch node: whether it counted as a level.
    counted: Vec<bool>,
    out: Vec<CallNode<'pr>>,
}

impl<'pr> Visit<'pr> for Kids<'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if self.depth == 1 && (node.as_statements_node().is_some() || node.as_else_node().is_some())
        {
            self.counted.push(false);
            return;
        }
        if self.depth == 1
            && let Some(c) = node.as_call_node()
            && literal_block(&c).is_none()
        {
            self.out.push(c);
        }
        self.counted.push(true);
        self.depth += 1;
    }

    fn visit_branch_node_leave(&mut self) {
        if self.counted.pop() == Some(true) {
            self.depth -= 1;
        }
    }

    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        if self.depth == 1 && node.body().len() > 1 {
            // A Parser `begin`: its statements are not direct children.
            return;
        }
        ruby_prism::visit_statements_node(self, node);
    }
}
