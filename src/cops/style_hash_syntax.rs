//! `Style/HashSyntax` (with its `HashShorthandSyntax` mixin), matched
//! directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works on the Parser gem's AST:
//!
//! * `on_hash` sees every `hash`: Prism's `HashNode` (braces) and
//!   `KeywordHashNode` (bare keyword arguments; rubocop-ast emits no
//!   `kwargs`). `on_pair` also sees the pairs of a `hash_pattern`, which it
//!   ignores (`!pair.parent.hash_type?`), so pattern pairs are skipped here.
//! * A pair's `loc.operator` is its `=>`, or the `:` ending a label; the key
//!   range leaves that `:` out (`a` in `a: 1`, `"a"` in `"a": 1`). An
//!   omitted value (`{a:}`) is the key range itself.
//! * `value_omission?` is `pair.source.end_with?(':')`, which also holds for
//!   `{a: ?:}`; that upstream quirk is reproduced.
//! * The shorthand checks look at the enclosing method call, its Parser
//!   parent and ancestors, and right siblings (`last_expression?`). Those
//!   are rebuilt from a Prism ancestor stack by [`Checker::up`]: a call with
//!   a block is a `send` inside a `block` in Parser, `StatementsNode`s are
//!   transparent unless they hold several statements (a `begin`), `unless`
//!   swaps its branches, and so on.

use crate::config::regex;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{AssocNode, Node, NodeList, Visit};
use std::collections::HashSet;
use std::sync::OnceLock;

pub const COP_NAME: &str = "Style/HashSyntax";

const MSG_19: &str = "Use the new Ruby 1.9 hash syntax.";
const MSG_NO_MIXED_KEYS: &str = "Don't mix styles in the same hash.";
const MSG_HASH_ROCKETS: &str = "Use hash rockets syntax.";
const OMIT_HASH_VALUE_MSG: &str = "Omit the hash value.";
const EXPLICIT_HASH_VALUE_MSG: &str = "Include the hash value.";
const DO_NOT_MIX_OMIT_VALUE_MSG: &str =
    "Do not mix explicit and implicit hash values. Omit the hash value.";
const DO_NOT_MIX_EXPLICIT_VALUE_MSG: &str =
    "Do not mix explicit and implicit hash values. Include the hash value.";

/// `HashShorthandSyntax::KEYWORDS`.
const KEYWORDS: &[&[u8]] = &[
    b"__ENCODING__",
    b"__FILE__",
    b"__LINE__",
    b"BEGIN",
    b"END",
    b"alias",
    b"and",
    b"begin",
    b"break",
    b"case",
    b"class",
    b"def",
    b"do",
    b"else",
    b"elsif",
    b"end",
    b"ensure",
    b"false",
    b"for",
    b"if",
    b"in",
    b"module",
    b"next",
    b"nil",
    b"not",
    b"or",
    b"redo",
    b"rescue",
    b"retry",
    b"return",
    b"self",
    b"super",
    b"then",
    b"true",
    b"undef",
    b"unless",
    b"until",
    b"when",
    b"while",
    b"yield",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    Ruby19,
    HashRockets,
    NoMixedKeys,
    Ruby19NoMixedKeys,
}

/// `EnforcedShorthandSyntax`; any other value behaves like `never`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shorthand {
    Always,
    Never,
    Either,
    Consistent,
    EitherConsistent,
}

#[derive(Debug, Clone)]
pub struct Config {
    pub style: Style,
    pub shorthand: Shorthand,
    pub use_hash_rockets_with_symbol_values: bool,
    pub prefer_hash_rockets_for_non_alnum_ending_symbols: bool,
    pub target_ruby_version: f64,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            style: Style::Ruby19,
            shorthand: Shorthand::Either,
            use_hash_rockets_with_symbol_values: false,
            prefer_hash_rockets_for_non_alnum_ending_symbols: false,
            target_ruby_version: 2.7,
        }
    }
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashSyntax),
    notes: "all EnforcedStyle/EnforcedShorthandSyntax values native (an EnforcedStyle outside SupportedStyles goes to the bridge); 0 diffs: spec corpus + default/src copdiff, repos, full spec suite, 96 option configs (4 styles x 5 shorthand, symbol-value/non-alnum flags, Ruby 2.7/3.0/3.1/3.4, Prism engine) on CRLF/Shift_JIS/binary/heredoc/&./numblock/itblock edge files; autocorrect native (-a/-A on repos, mini spec corpus, edge files)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashSyntax;

impl super::NativeCop for HashSyntax {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises unless `EnforcedStyle` is
        // one of `SupportedStyles`: leave anything unusual to the bridge.
        let style_name = cop_config
            .str("EnforcedStyle")
            .ok_or("EnforcedStyle is not a string")?;
        let supported = cop_config
            .get("SupportedStyles")
            .and_then(|v| v.as_array())
            .ok_or("SupportedStyles is not an array")?;
        if !supported.iter().any(|s| s.as_str() == Some(style_name)) {
            return Err(format!("unsupported EnforcedStyle {style_name}"));
        }
        let style = match style_name {
            "ruby19" => Style::Ruby19,
            "hash_rockets" => Style::HashRockets,
            "no_mixed_keys" => Style::NoMixedKeys,
            "ruby19_no_mixed_keys" => Style::Ruby19NoMixedKeys,
            _ => return Err(format!("unsupported EnforcedStyle {style_name}")),
        };
        // `cop_config.fetch('EnforcedShorthandSyntax', 'always')`.
        let shorthand = match cop_config.get("EnforcedShorthandSyntax") {
            None => Shorthand::Always,
            Some(v) => match v.as_str() {
                Some("always") => Shorthand::Always,
                Some("either") => Shorthand::Either,
                Some("consistent") => Shorthand::Consistent,
                Some("either_consistent") => Shorthand::EitherConsistent,
                _ => Shorthand::Never,
            },
        };
        let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        Ok(Box::new(Config {
            style,
            shorthand,
            use_hash_rockets_with_symbol_values: truthy("UseHashRocketsWithSymbolValues"),
            prefer_hash_rockets_for_non_alnum_ending_symbols: truthy(
                "PreferHashRocketsForNonAlnumEndingSymbols",
            ),
            target_ruby_version: config.target_ruby_version(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, root: &Node<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        cfg,
        stack: vec![],
        offenses: vec![],
        seen: HashSet::new(),
    };
    v.visit(root);
    v.offenses
}

fn re(cell: &'static OnceLock<onig::Regex>, src: &str, opts: i64) -> &'static onig::Regex {
    cell.get_or_init(|| regex::compile(src, opts).expect("built-in regexp compiles"))
}

static WORD_SYMBOL: OnceLock<onig::Regex> = OnceLock::new();
static ALNUM_END: OnceLock<onig::Regex> = OnceLock::new();
static RUBY19_SUB: OnceLock<onig::Regex> = OnceLock::new();

/// A Parser key type (`pair.key`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum KeyKind {
    Sym,
    Dsym,
    Other,
}

/// What `pair.value` is, as far as the cop asks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueKind {
    Sym,
    Lvar,
    Send,
    Other,
}

/// A Parser `pair`, with byte offsets into the raw source.
struct Pair<'pr> {
    begin: usize,
    end: usize,
    key_begin: usize,
    key_end: usize,
    op_begin: usize,
    op_end: usize,
    rocket: bool,
    key: KeyKind,
    /// The symbol's value, for a `sym` key.
    key_name: Option<Vec<u8>>,
    value_begin: usize,
    value_end: usize,
    value: ValueKind,
    /// The Prism value (inside an `ImplicitNode` for an omitted value).
    value_node: Node<'pr>,
    omission: bool,
}

/// A position in the Parser tree: `stack[idx]`, and for a Prism node that
/// is two Parser nodes (a call with a block literal: `send` inside `block`;
/// `a[i] += v`, `a.b += v`: `send` inside `op_asgn`), `inner` selects the
/// inner one.
#[derive(Clone, Copy)]
struct Pos {
    idx: usize,
    inner: bool,
}

/// A Parser node's parent, and whether the node has a right sibling there.
struct Up {
    at: Pos,
    right_sibling: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Call,
    Super,
    Yield,
    If,
    While,
    Until,
    Assignment,
    Other,
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b)
        && a.location().start() as usize == b.location().start() as usize
        && a.location().end() as usize == b.location().end() as usize
}

fn same_opt(a: &Node<'_>, b: Option<Node<'_>>) -> bool {
    b.is_some_and(|b| same(a, &b))
}

fn index_in(list: &NodeList<'_>, child: &Node<'_>) -> Option<(usize, usize)> {
    let mut n = 0;
    let mut found = None;
    for (i, item) in list.iter().enumerate() {
        if same(&item, child) {
            found = Some(i);
        }
        n += 1;
    }
    found.map(|i| (i, n))
}

fn is_block_node(n: Option<Node<'_>>) -> bool {
    n.is_some_and(|n| n.as_block_node().is_some())
}

fn is_block_argument(n: Option<Node<'_>>) -> bool {
    n.is_some_and(|n| n.as_block_argument_node().is_some())
}

fn statements_present(n: Option<ruby_prism::StatementsNode<'_>>) -> bool {
    n.is_some()
}

/// An `ElseNode` whose body is not empty (an empty one is `nil` in Parser).
fn else_present(n: Option<Node<'_>>) -> bool {
    n.is_some_and(|n| match n.as_else_node() {
        Some(e) => e.statements().is_some(),
        None => true,
    })
}

struct Checker<'pr, 'a> {
    source: &'a SourceFile,
    src: &'a [u8],
    cfg: &'a Config,
    /// Prism ancestors of the node being visited (and the node itself).
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl<'pr> Checker<'pr, '_> {
    fn add(&mut self, begin: usize, end: usize, message: &str, edits: Vec<Edit>) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }

    fn push_if_new(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|top| same(top, &node)) {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn text(&self, b: usize, e: usize) -> &[u8] {
        &self.src[b..e]
    }

    /// `src[b..e]` as Parser's buffer holds it (UTF-8, CRLF as LF): what
    /// upstream copies into a correction.
    fn buffer(&self, b: usize, e: usize) -> Vec<u8> {
        let mut out = vec![];
        self.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn key_buffer(&self, p: &Pair<'_>) -> Vec<u8> {
        self.buffer(p.key_begin, p.key_end)
    }

    // ---- pairs ----

    fn pair(&self, node: &AssocNode<'pr>) -> Pair<'pr> {
        let loc = node.location();
        let key = node.key();
        let kloc = key.location();
        let (mut key_begin, mut key_end) = (kloc.start() as usize, kloc.end() as usize);
        let (op_begin, op_end, rocket) = match node.operator_loc() {
            Some(op) => (op.start() as usize, op.end() as usize, true),
            None => {
                // A label: the `:` ends the key's Prism location.
                key_end -= 1;
                (key_end, key_end + 1, false)
            }
        };
        if key_begin > key_end {
            key_begin = key_end;
        }
        let (kind, key_name) = if let Some(s) = key.as_symbol_node() {
            if self.multiline_symbol(&s) {
                (KeyKind::Dsym, None)
            } else {
                (KeyKind::Sym, Some(s.unescaped().to_vec()))
            }
        } else if key.as_interpolated_symbol_node().is_some() {
            (KeyKind::Dsym, None)
        } else {
            (KeyKind::Other, None)
        };
        let raw_value = node.value();
        let (value_node, value_begin, value_end) = match raw_value.as_implicit_node() {
            Some(imp) => (imp.value(), key_begin, key_end),
            None => {
                let l = raw_value.location();
                (raw_value, l.start() as usize, l.end() as usize)
            }
        };
        let value = self.value_kind(&value_node);
        Pair {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            key_begin,
            key_end,
            op_begin,
            op_end,
            rocket,
            key: kind,
            key_name,
            value_begin,
            value_end,
            value,
            value_node,
            omission: self.src[..loc.end() as usize].ends_with(b":"),
        }
    }

    /// A quoted symbol whose content spans lines is a `dsym` in Parser.
    fn multiline_symbol(&self, s: &ruby_prism::SymbolNode<'_>) -> bool {
        if s.opening_loc().is_none() {
            return false;
        }
        let c = s.content_loc();
        let content = self.text(c.start() as usize, c.end() as usize);
        let body = content.strip_suffix(b"\n").unwrap_or(content);
        body.contains(&b'\n')
    }

    fn value_kind(&self, v: &Node<'_>) -> ValueKind {
        if let Some(s) = v.as_symbol_node() {
            return if self.multiline_symbol(&s) {
                ValueKind::Other
            } else {
                ValueKind::Sym
            };
        }
        if v.as_local_variable_read_node().is_some() || v.as_it_local_variable_read_node().is_some()
        {
            return ValueKind::Lvar;
        }
        if let Some(c) = v.as_call_node()
            && !c.is_safe_navigation()
            && !is_block_node(c.block())
        {
            return ValueKind::Send;
        }
        ValueKind::Other
    }

    fn key_src(&self, p: &Pair<'_>) -> &[u8] {
        self.text(p.key_begin, p.key_end)
    }

    fn value_src(&self, p: &Pair<'_>) -> &[u8] {
        self.text(p.value_begin, p.value_end)
    }

    fn delimiter_is(&self, p: &Pair<'_>, rocket: bool) -> bool {
        p.rocket == rocket
    }

    fn sym_indices(&self, pairs: &[Pair<'_>]) -> bool {
        pairs.iter().all(|p| self.word_symbol_pair(p))
    }

    fn word_symbol_pair(&self, p: &Pair<'_>) -> bool {
        if p.key == KeyKind::Other {
            return false;
        }
        let src = self.source.text(p.key_begin, p.key_end);
        let name = src.strip_prefix(':').unwrap_or(&src);
        if self.cfg.prefer_hash_rockets_for_non_alnum_ending_symbols
            && re(&ALNUM_END, r#"[\p{Alnum}"']\z"#, 0).find(name).is_none()
        {
            return false;
        }
        if re(&WORD_SYMBOL, r"\A[_a-z]\w*[?!]?\z", 1)
            .find(name)
            .is_some()
        {
            return true;
        }
        if self.cfg.target_ruby_version <= 2.1 {
            return false;
        }
        (name.starts_with('\'') && name.ends_with('\''))
            || (name.starts_with('"') && name.ends_with('"'))
    }

    fn force_hash_rockets(&self, pairs: &[Pair<'_>]) -> bool {
        self.cfg.use_hash_rockets_with_symbol_values
            && pairs.iter().any(|p| p.value == ValueKind::Sym)
    }

    fn keyword_value(&self, p: &Pair<'_>) -> bool {
        p.key_name.as_deref().is_some_and(|n| KEYWORDS.contains(&n))
    }

    // ---- on_hash ----

    fn on_hash(&mut self, elements: &NodeList<'pr>, braces: bool) {
        let pairs: Vec<Pair<'pr>> = elements
            .iter()
            .filter_map(|e| e.as_assoc_node().map(|a| self.pair(&a)))
            .collect();
        if pairs.is_empty() {
            return;
        }
        let hash_idx = self.stack.len() - 1;
        let hash_loc = self.stack[hash_idx].location();
        let hash = HashCtx {
            idx: hash_idx,
            begin: hash_loc.start() as usize,
            end: hash_loc.end() as usize,
            braces,
        };

        self.on_hash_for_mixed_shorthand(&pairs, &hash);

        let style = self.cfg.style;
        if style == Style::HashRockets || self.force_hash_rockets(&pairs) {
            self.check(&pairs, &hash, false, MSG_HASH_ROCKETS);
        } else if style == Style::Ruby19NoMixedKeys {
            if self.sym_indices(&pairs) {
                self.check(&pairs, &hash, true, MSG_19);
            } else {
                self.check(&pairs, &hash, false, MSG_NO_MIXED_KEYS);
            }
        } else if style == Style::NoMixedKeys {
            if self.sym_indices(&pairs) {
                // `pairs.first.inverse_delimiter`
                let delim_rocket = !pairs[0].rocket;
                self.check(&pairs, &hash, delim_rocket, MSG_NO_MIXED_KEYS);
            } else {
                self.check(&pairs, &hash, false, MSG_NO_MIXED_KEYS);
            }
        } else if self.sym_indices(&pairs) {
            self.check(&pairs, &hash, true, MSG_19);
        }

        for p in &pairs {
            self.on_pair(p, &pairs, &hash);
        }
    }

    /// `check(pairs, delim, msg)`; `rocket` says whether `delim` is `=>`.
    fn check(&mut self, pairs: &[Pair<'pr>], hash: &HashCtx, rocket: bool, msg: &str) {
        for (i, p) in pairs.iter().enumerate() {
            if !self.delimiter_is(p, rocket) {
                continue;
            }
            if p.omission && self.keyword_value(p) {
                continue;
            }
            let edits = self.autocorrect(p, i == 0, pairs, hash);
            self.add(p.begin, p.op_end, msg, edits);
        }
    }

    fn autocorrect(
        &self,
        p: &Pair<'pr>,
        first: bool,
        pairs: &[Pair<'pr>],
        hash: &HashCtx,
    ) -> Vec<Edit> {
        let style = self.cfg.style;
        if style == Style::HashRockets || self.force_hash_rockets(pairs) {
            self.autocorrect_hash_rockets(p)
        } else if matches!(style, Style::NoMixedKeys | Style::Ruby19NoMixedKeys) {
            if p.rocket {
                self.autocorrect_ruby19(p, first, hash)
            } else {
                self.autocorrect_hash_rockets(p)
            }
        } else {
            self.autocorrect_ruby19(p, first, hash)
        }
    }

    fn autocorrect_ruby19(&self, p: &Pair<'pr>, first: bool, hash: &HashCtx) -> Vec<Edit> {
        let begin = p.key_begin;
        let end = self.skip_space_right(p.op_end, true);
        let space = if self.argument_without_space(hash) {
            " "
        } else {
            ""
        };
        let source = String::from_utf8_lossy(&self.buffer(begin, end)).into_owned();
        let replaced = match re(&RUBY19_SUB, r"^:(.*\S)\s*=>\s*$", 0).captures(&source) {
            Some(caps) => {
                let (s, e) = caps.pos(0).unwrap();
                format!(
                    "{}{}{}: {}",
                    &source[..s],
                    space,
                    caps.at(1).unwrap_or(""),
                    &source[e..]
                )
            }
            None => source,
        };
        let replace = Edit {
            begin,
            end,
            replacement: replaced.into_bytes(),
            replacement_json: None,
        };
        if first && !hash.braces && self.parent_is_return(hash) {
            return vec![
                insertion(hash.begin, "{"),
                replace,
                insertion(hash.end, "}"),
            ];
        }
        vec![replace]
    }

    fn autocorrect_hash_rockets(&self, p: &Pair<'pr>) -> Vec<Edit> {
        let key = self.key_buffer(p);
        let mut text = Vec::with_capacity(key.len() * 2 + 5);
        text.push(b':');
        text.extend_from_slice(&key);
        text.extend_from_slice(if p.rocket { b": " } else { b" => " });
        if p.omission {
            text.extend_from_slice(&key);
        }
        let op_begin = self.skip_space_left(p.op_begin, !p.omission);
        let op_end = self.skip_space_right(p.op_end, !p.omission);
        vec![
            Edit {
                begin: p.key_begin,
                end: p.key_end,
                replacement: text,
                replacement_json: None,
            },
            Edit {
                begin: op_begin,
                end: op_end,
                replacement: vec![],
                replacement_json: None,
            },
        ]
    }

    /// `range_with_surrounding_space` going right (no continuations or
    /// other whitespace): spaces and tabs, then newlines.
    fn skip_space_right(&self, mut pos: usize, newlines: bool) -> usize {
        let s = self.src;
        while pos < s.len() && (s[pos] == b' ' || s[pos] == b'\t') {
            pos += 1;
        }
        if newlines {
            loop {
                if s[pos..].starts_with(b"\r\n") {
                    pos += 2;
                } else if s[pos..].starts_with(b"\n") {
                    pos += 1;
                } else {
                    break;
                }
            }
        }
        pos
    }

    fn skip_space_left(&self, mut pos: usize, newlines: bool) -> usize {
        let s = self.src;
        while pos > 0 && (s[pos - 1] == b' ' || s[pos - 1] == b'\t') {
            pos -= 1;
        }
        if newlines {
            while pos > 0 && s[pos - 1] == b'\n' {
                pos -= 1;
                if pos > 0 && s[pos - 1] == b'\r' {
                    pos -= 1;
                }
            }
        }
        pos
    }

    /// `argument_without_space?(hash)`: the hash is an argument of a `send`
    /// (not `csend`) and starts right where its selector ends.
    fn argument_without_space(&self, hash: &HashCtx) -> bool {
        let Some(up) = self.up(Pos {
            idx: hash.idx,
            inner: false,
        }) else {
            return false;
        };
        let Some(call) = self.stack[up.at.idx].as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() {
            return false;
        }
        let Some(args) = call.arguments() else {
            return false;
        };
        let hash_node = &self.stack[hash.idx];
        if !args.arguments().iter().any(|a| same(&a, hash_node)) {
            return false;
        }
        match call.message_loc() {
            Some(sel) => hash.begin == sel.end() as usize,
            None => false,
        }
    }

    fn parent_is_return(&self, hash: &HashCtx) -> bool {
        self.up(Pos {
            idx: hash.idx,
            inner: false,
        })
        .is_some_and(|up| self.stack[up.at.idx].as_return_node().is_some())
    }

    // ---- HashShorthandSyntax ----

    fn hash_rockets_enforced(&self, pairs: &[Pair<'_>]) -> bool {
        self.cfg.style == Style::HashRockets
            || self.force_hash_rockets(pairs)
            || self.no_mixed_keys_enforces_hash_rockets(pairs)
    }

    fn no_mixed_keys_enforces_hash_rockets(&self, pairs: &[Pair<'_>]) -> bool {
        match self.cfg.style {
            Style::NoMixedKeys => !self.sym_indices(pairs) || pairs[0].rocket,
            Style::Ruby19NoMixedKeys => !self.sym_indices(pairs),
            _ => false,
        }
    }

    fn on_pair(&mut self, p: &Pair<'pr>, pairs: &[Pair<'pr>], hash: &HashCtx) {
        let sh = self.cfg.shorthand;
        if self.cfg.target_ruby_version <= 3.0
            || matches!(
                sh,
                Shorthand::Either | Shorthand::Consistent | Shorthand::EitherConsistent
            )
            || self.hash_rockets_enforced(pairs)
        {
            return;
        }
        let (message, replacement) = if sh == Shorthand::Always {
            if p.omission || self.require_hash_value(self.key_src(p), p, hash) {
                return;
            }
            let key = self.key_buffer(p);
            (OMIT_HASH_VALUE_MSG, [&key[..], b":"].concat())
        } else {
            if !p.omission || self.keyword_value(p) {
                return;
            }
            let key = self.key_buffer(p);
            (
                EXPLICIT_HASH_VALUE_MSG,
                [&key[..], b": ", &key[..]].concat(),
            )
        };
        self.register_offense(p, pairs, hash, message, replacement);
    }

    fn on_hash_for_mixed_shorthand(&mut self, pairs: &[Pair<'pr>], hash: &HashCtx) {
        if self.cfg.target_ruby_version <= 3.0
            || !matches!(
                self.cfg.shorthand,
                Shorthand::Consistent | Shorthand::EitherConsistent
            )
            || self.hash_rockets_enforced(pairs)
        {
            return;
        }
        // `group_by`, keeping the order in which the groups first appear.
        let mut order: Vec<Breakdown> = vec![];
        let mut groups: Vec<Breakdown> = vec![];
        for p in pairs {
            let g = if p.omission {
                Breakdown::Omitted
            } else if self.require_hash_value(self.key_src(p), p, hash) {
                Breakdown::Needed
            } else {
                Breakdown::Omittable
            };
            if !order.contains(&g) {
                order.push(g);
            }
            groups.push(g);
        }
        let needed = order.contains(&Breakdown::Needed);
        if order.len() > 1 {
            if needed {
                for (i, p) in pairs.iter().enumerate() {
                    if groups[i] != Breakdown::Omitted || self.keyword_value(p) {
                        continue;
                    }
                    let key = self.key_buffer(p);
                    let repl = [&key[..], b": ", &key[..]].concat();
                    self.register_offense(p, pairs, hash, DO_NOT_MIX_EXPLICIT_VALUE_MSG, repl);
                }
            } else {
                for (i, p) in pairs.iter().enumerate() {
                    if groups[i] != Breakdown::Omittable {
                        continue;
                    }
                    let repl = [&self.key_buffer(p)[..], b":"].concat();
                    self.register_offense(p, pairs, hash, DO_NOT_MIX_OMIT_VALUE_MSG, repl);
                }
            }
        } else {
            if needed {
                return;
            }
            if order == [Breakdown::Omittable] && self.cfg.shorthand == Shorthand::EitherConsistent
            {
                return;
            }
            for (i, p) in pairs.iter().enumerate() {
                if groups[i] != Breakdown::Omittable {
                    continue;
                }
                let repl = [&self.key_buffer(p)[..], b":"].concat();
                self.register_offense(p, pairs, hash, OMIT_HASH_VALUE_MSG, repl);
            }
        }
    }

    fn require_hash_value(&self, key: &[u8], p: &Pair<'_>, hash: &HashCtx) -> bool {
        if p.key != KeyKind::Sym || self.require_hash_value_for_around_hash_literal(hash) {
            return true;
        }
        if !matches!(p.value, ValueKind::Send | ValueKind::Lvar) {
            return true;
        }
        key != self.value_src(p) || key.ends_with(b"!") || key.ends_with(b"?")
    }

    fn require_hash_value_for_around_hash_literal(&self, hash: &HashCtx) -> bool {
        // A braced hash is never part of this (`!node.parent.braces?`).
        if hash.braces {
            return false;
        }
        let Some(dispatch) = self.find_ancestor_method_dispatch_node(hash) else {
            return false;
        };
        // `use_modifier_form_without_parenthesized_method_call?`
        if self.paren_end(dispatch) {
            return false;
        }
        let mut cur = dispatch;
        while let Some(up) = self.up(cur) {
            if self.modifier_form(up.at) {
                return true;
            }
            cur = up.at;
        }
        false
    }

    fn register_offense(
        &mut self,
        p: &Pair<'pr>,
        pairs: &[Pair<'pr>],
        hash: &HashCtx,
        message: &str,
        replacement: Vec<u8>,
    ) {
        let mut edits = vec![Edit {
            begin: p.begin,
            end: p.end,
            replacement,
            replacement_json: None,
        }];
        if !p.omission
            && !hash.braces
            && let Some((ws_begin, ws_end, close)) =
                self.def_node_that_require_parentheses(p, pairs, hash)
        {
            edits.insert(0, insertion_range(ws_begin, ws_end, "("));
            if close {
                edits.push(insertion(hash.end, ")"));
            }
        }
        self.add(p.value_begin, p.value_end, message, edits);
    }

    /// For a bare-keyword hash: the whitespace between the selector and the
    /// first argument to replace with `(`, and whether `)` goes after the
    /// hash (`node == last_argument.pairs.last`, structurally).
    fn def_node_that_require_parentheses(
        &self,
        p: &Pair<'pr>,
        pairs: &[Pair<'pr>],
        hash: &HashCtx,
    ) -> Option<(usize, usize, bool)> {
        let last = pairs.last()?;
        if self.key_src(last) != self.value_src(last) {
            return None;
        }
        let dispatch = self.find_ancestor_method_dispatch_node(hash)?;
        let node = &self.stack[dispatch.idx];
        if let Some(c) = node.as_call_node() {
            let name = c.name().as_slice();
            if name.ends_with(b"=") && !matches!(name, b"==" | b"!=" | b"<=" | b">=" | b"===") {
                return None;
            }
        }
        if self.paren_end(dispatch) {
            return None;
        }
        let parent = self.up(dispatch);
        if let Some(up) = &parent
            && self.paren_end(up.at)
        {
            return None;
        }
        if self.last_expression(dispatch) && !self.requires_parentheses_context(&parent) {
            return None;
        }
        // `DefNode`: selector, first and last arguments.
        let (selector_end, args, block_pass) = if let Some(c) = node.as_call_node() {
            (
                c.message_loc()?.end() as usize,
                c.arguments(),
                is_block_argument(c.block()),
            )
        } else if let Some(s) = node.as_super_node() {
            (
                s.keyword_loc().end() as usize,
                s.arguments(),
                is_block_argument(s.block()),
            )
        } else {
            let y = node.as_yield_node()?;
            (y.keyword_loc().end() as usize, y.arguments(), false)
        };
        let args = args?;
        let list = args.arguments();
        let first = list.iter().next()?;
        let last_arg = list.iter().last()?;
        if block_pass || !same(&last_arg, &self.stack[hash.idx]) {
            // `last_argument` is not this hash: only the pair is replaced.
            return None;
        }
        let close = self.structurally_equal(p, last);
        Some((selector_end, first.location().start() as usize, close))
    }

    /// `pair == other_pair` (AST equality) for the pairs this is asked
    /// about: `x: x` with a `send`/`lvar` value.
    fn structurally_equal(&self, a: &Pair<'_>, b: &Pair<'_>) -> bool {
        if std::ptr::eq(a, b) || (a.begin == b.begin && a.end == b.end) {
            return true;
        }
        a.key == KeyKind::Sym
            && b.key == KeyKind::Sym
            && a.key_name == b.key_name
            && a.value == b.value
            && matches!(a.value, ValueKind::Send | ValueKind::Lvar)
            && std::mem::discriminant(&a.value_node) == std::mem::discriminant(&b.value_node)
            && self.value_src(a) == self.value_src(b)
    }

    // ---- the Parser tree, rebuilt from the Prism stack ----

    /// `find_ancestor_method_dispatch_node`: the hash's parent, when it is
    /// a `send`/`csend`/`super`/`yield` other than `[]`/`[]=`.
    fn find_ancestor_method_dispatch_node(&self, hash: &HashCtx) -> Option<Pos> {
        let up = self.up(Pos {
            idx: hash.idx,
            inner: false,
        })?;
        match self.kind(up.at) {
            Kind::Call => {
                let node = &self.stack[up.at.idx];
                let c = node.as_call_node()?; // index op-writes are `[]`
                if matches!(c.name().as_slice(), b"[]" | b"[]=") {
                    return None;
                }
                Some(up.at)
            }
            Kind::Super | Kind::Yield => Some(up.at),
            _ => None,
        }
    }

    fn has_block_literal(&self, idx: usize) -> bool {
        let n = &self.stack[idx];
        if let Some(c) = n.as_call_node() {
            return is_block_node(c.block());
        }
        if let Some(s) = n.as_super_node() {
            return is_block_node(s.block());
        }
        if let Some(s) = n.as_forwarding_super_node() {
            return s.block().is_some();
        }
        false
    }

    fn is_op_write_with_send(n: &Node<'_>) -> bool {
        n.as_index_operator_write_node().is_some()
            || n.as_index_or_write_node().is_some()
            || n.as_index_and_write_node().is_some()
            || n.as_call_operator_write_node().is_some()
            || n.as_call_or_write_node().is_some()
            || n.as_call_and_write_node().is_some()
    }

    /// The Parser type of the node at `pos`, as far as the cop asks.
    fn kind(&self, pos: Pos) -> Kind {
        let n = &self.stack[pos.idx];
        if Self::is_op_write_with_send(n) {
            return if pos.inner {
                Kind::Call
            } else {
                Kind::Assignment
            };
        }
        if n.as_call_node().is_some() {
            return if pos.inner || !self.has_block_literal(pos.idx) {
                Kind::Call
            } else {
                Kind::Other
            };
        }
        if n.as_super_node().is_some() {
            return if pos.inner || !self.has_block_literal(pos.idx) {
                Kind::Super
            } else {
                Kind::Other
            };
        }
        if n.as_yield_node().is_some() {
            return Kind::Yield;
        }
        if n.as_if_node().is_some() || n.as_unless_node().is_some() {
            return Kind::If;
        }
        if let Some(w) = n.as_while_node() {
            return if w.is_begin_modifier() {
                Kind::Other
            } else {
                Kind::While
            };
        }
        if let Some(w) = n.as_until_node() {
            return if w.is_begin_modifier() {
                Kind::Other
            } else {
                Kind::Until
            };
        }
        if n.as_local_variable_write_node().is_some()
            || n.as_instance_variable_write_node().is_some()
            || n.as_class_variable_write_node().is_some()
            || n.as_global_variable_write_node().is_some()
            || n.as_constant_write_node().is_some()
            || n.as_constant_path_write_node().is_some()
            || n.as_multi_write_node().is_some()
            || n.as_local_variable_operator_write_node().is_some()
            || n.as_local_variable_or_write_node().is_some()
            || n.as_local_variable_and_write_node().is_some()
            || n.as_instance_variable_operator_write_node().is_some()
            || n.as_instance_variable_or_write_node().is_some()
            || n.as_instance_variable_and_write_node().is_some()
            || n.as_class_variable_operator_write_node().is_some()
            || n.as_class_variable_or_write_node().is_some()
            || n.as_class_variable_and_write_node().is_some()
            || n.as_global_variable_operator_write_node().is_some()
            || n.as_global_variable_or_write_node().is_some()
            || n.as_global_variable_and_write_node().is_some()
            || n.as_constant_operator_write_node().is_some()
            || n.as_constant_or_write_node().is_some()
            || n.as_constant_and_write_node().is_some()
            || n.as_constant_path_operator_write_node().is_some()
            || n.as_constant_path_or_write_node().is_some()
            || n.as_constant_path_and_write_node().is_some()
        {
            return Kind::Assignment;
        }
        Kind::Other
    }

    /// `loc.end` of the node at `pos` is `)`.
    fn paren_end(&self, pos: Pos) -> bool {
        let n = &self.stack[pos.idx];
        let is_paren =
            |l: Option<ruby_prism::Location<'_>>| l.is_some_and(|l| l.as_slice() == b")");
        if n.as_parentheses_node().is_some() {
            return true;
        }
        if let Some(c) = n.as_call_node() {
            return (pos.inner || !self.has_block_literal(pos.idx)) && is_paren(c.closing_loc());
        }
        if let Some(s) = n.as_super_node() {
            return (pos.inner || !self.has_block_literal(pos.idx)) && is_paren(s.rparen_loc());
        }
        if let Some(y) = n.as_yield_node() {
            return is_paren(y.rparen_loc());
        }
        if let Some(d) = n.as_defined_node() {
            return is_paren(d.rparen_loc());
        }
        false
    }

    /// `modifier_form?` of the node at `pos`.
    fn modifier_form(&self, pos: Pos) -> bool {
        let n = &self.stack[pos.idx];
        if let Some(i) = n.as_if_node() {
            return i.if_keyword_loc().is_some_and(|k| k.as_slice() == b"if")
                && i.end_keyword_loc().is_none();
        }
        if let Some(u) = n.as_unless_node() {
            return u.end_keyword_loc().is_none();
        }
        if let Some(w) = n.as_while_node() {
            return w.end_keyword_loc().is_none();
        }
        if let Some(w) = n.as_until_node() {
            return w.end_keyword_loc().is_none();
        }
        false
    }

    /// `requires_parentheses_context?`: the parent is a call, `if`,
    /// `super`, `until`, `while` or `yield`.
    fn requires_parentheses_context(&self, parent: &Option<Up>) -> bool {
        parent.as_ref().is_some_and(|up| {
            matches!(
                self.kind(up.at),
                Kind::Call | Kind::If | Kind::Super | Kind::Until | Kind::While | Kind::Yield
            )
        })
    }

    /// `last_expression?(node)`.
    fn last_expression(&self, pos: Pos) -> bool {
        let parent = self.up(pos);
        if parent.as_ref().is_some_and(|up| up.right_sibling) {
            return false;
        }
        let mut cur = pos;
        let assignment = loop {
            match self.up(cur) {
                None => return true,
                Some(up) => {
                    if self.kind(up.at) == Kind::Assignment {
                        break up.at;
                    }
                    cur = up.at;
                }
            }
        };
        match self.up(assignment) {
            None => true,
            Some(up) if self.kind(up.at) == Kind::Assignment => self.last_expression(up.at),
            Some(up) => !up.right_sibling,
        }
    }

    /// The Parser parent of the node at `pos`.
    fn up(&self, pos: Pos) -> Option<Up> {
        let node = &self.stack[pos.idx];
        if pos.inner {
            // The `send` of a call with a block literal (child 0 of the
            // `block`), or the `send` of `a[i] op= v` (child 0 of `op_asgn`).
            return Some(Up {
                at: Pos {
                    idx: pos.idx,
                    inner: false,
                },
                right_sibling: true,
            });
        }
        if pos.idx == 0 {
            return None;
        }
        let j = pos.idx - 1;
        let q = &self.stack[j];
        let at = |idx: usize, inner: bool| Pos { idx, inner };
        let up = |idx: usize, inner: bool, right: bool| {
            Some(Up {
                at: at(idx, inner),
                right_sibling: right,
            })
        };
        if q.as_program_node().is_some() {
            return None;
        }
        if let Some(st) = q.as_statements_node() {
            let (k, n) = index_in(&st.body(), node).unwrap_or((0, 1));
            let right = k + 1 < n;
            if j == 0 {
                return None;
            }
            let owner = &self.stack[j - 1];
            if owner.as_parentheses_node().is_some()
                || owner.as_embedded_statements_node().is_some()
            {
                return up(j - 1, false, right);
            }
            if let Some(b) = owner.as_begin_node()
                && b.begin_keyword_loc().is_some()
                && b.rescue_clause().is_none()
                && b.ensure_clause().is_none()
            {
                return up(j - 1, false, right);
            }
            if n > 1 {
                // An implicit `begin`, standing at the StatementsNode.
                return up(j, false, right);
            }
            return self.up(at(j, false));
        }
        if let Some(args) = q.as_arguments_node() {
            let (k, n) = index_in(&args.arguments(), node).unwrap_or((0, 1));
            let last = k + 1 >= n;
            if j == 0 {
                return None;
            }
            let owner = &self.stack[j - 1];
            if let Some(c) = owner.as_call_node() {
                let right = !last || is_block_argument(c.block());
                return up(j - 1, is_block_node(c.block()), right);
            }
            if let Some(s) = owner.as_super_node() {
                let right = !last || is_block_argument(s.block());
                return up(j - 1, is_block_node(s.block()), right);
            }
            if owner.as_index_operator_write_node().is_some()
                || owner.as_index_or_write_node().is_some()
                || owner.as_index_and_write_node().is_some()
            {
                return up(j - 1, true, true);
            }
            return up(j - 1, false, !last);
        }
        if let Some(c) = q.as_call_node() {
            if same_opt(node, c.block()) {
                if is_block_node(c.block()) {
                    // The block literal is the `block` wrapping the call.
                    return self.up(at(j, false));
                }
                return up(j, false, false);
            }
            // The receiver.
            return up(j, is_block_node(c.block()), true);
        }
        if let Some(s) = q.as_super_node() {
            if is_block_node(s.block()) {
                return self.up(at(j, false));
            }
            return up(j, false, false);
        }
        if q.as_forwarding_super_node().is_some() {
            return self.up(at(j, false));
        }
        if let Some(b) = q.as_block_node() {
            let right = same_opt(node, b.parameters());
            return up(j, false, right);
        }
        if let Some(l) = q.as_lambda_node() {
            let right = same_opt(node, l.parameters());
            return up(j, false, right);
        }
        if let Some(d) = q.as_def_node() {
            return up(j, false, !same_opt(node, d.body()));
        }
        if let Some(i) = q.as_if_node() {
            let right = if same(node, &i.predicate()) {
                statements_present(i.statements())
            } else if same_opt(node, i.statements().map(|s| s.as_node())) {
                else_present(i.subsequent())
            } else {
                false
            };
            return up(j, false, right);
        }
        if let Some(u) = q.as_unless_node() {
            // Parser: (if cond else-branch then-branch).
            let right = if same(node, &u.predicate()) {
                else_present(u.else_clause().map(|e| e.as_node()))
            } else if same_opt(node, u.else_clause().map(|e| e.as_node())) {
                statements_present(u.statements())
            } else {
                false
            };
            return up(j, false, right);
        }
        if q.as_else_node().is_some() {
            // Transparent: its statements are a branch of the owner.
            return self.up(at(j, false));
        }
        if let Some(w) = q.as_while_node() {
            let right = same(node, &w.predicate()) && statements_present(w.statements());
            return up(j, false, right);
        }
        if let Some(w) = q.as_until_node() {
            let right = same(node, &w.predicate()) && statements_present(w.statements());
            return up(j, false, right);
        }
        if let Some(w) = q.as_when_node() {
            let right = match index_in(&w.conditions(), node) {
                Some((k, n)) => k + 1 < n || statements_present(w.statements()),
                None => false,
            };
            return up(j, false, right);
        }
        if let Some(c) = q.as_case_node() {
            let right = same_opt(node, c.predicate())
                || index_in(&c.conditions(), node).is_some_and(|(k, n)| {
                    k + 1 < n || else_present(c.else_clause().map(|e| e.as_node()))
                });
            return up(j, false, right);
        }
        if let Some(c) = q.as_case_match_node() {
            let right = same_opt(node, c.predicate())
                || index_in(&c.conditions(), node).is_some_and(|(k, n)| {
                    k + 1 < n || else_present(c.else_clause().map(|e| e.as_node()))
                });
            return up(j, false, right);
        }
        if let Some(b) = q.as_begin_node() {
            // rescue / ensure / kwbegin around the statements.
            let right = if same_opt(node, b.statements().map(|s| s.as_node())) {
                if b.rescue_clause().is_some() {
                    true
                } else if let Some(e) = b.ensure_clause() {
                    e.statements().is_some()
                } else {
                    false
                }
            } else if same_opt(node, b.rescue_clause().map(|r| r.as_node())) {
                let r = b.rescue_clause().unwrap();
                r.subsequent().is_some() || else_present(b.else_clause().map(|e| e.as_node()))
            } else {
                false
            };
            return up(j, false, right);
        }
        if let Some(r) = q.as_rescue_node() {
            let right = !same_opt(node, r.statements().map(|s| s.as_node()));
            return up(j, false, right);
        }
        if q.as_ensure_node().is_some() {
            return up(j, false, false);
        }
        if let Some(r) = q.as_rescue_modifier_node() {
            return up(j, false, same(node, &r.expression()));
        }
        if let Some(a) = q.as_and_node() {
            return up(j, false, same(node, &a.left()));
        }
        if let Some(o) = q.as_or_node() {
            return up(j, false, same(node, &o.left()));
        }
        if let Some(a) = q.as_array_node() {
            let right = index_in(&a.elements(), node).is_some_and(|(k, n)| k + 1 < n);
            return up(j, false, right);
        }
        if let Some(h) = q.as_hash_node() {
            let right = index_in(&h.elements(), node).is_some_and(|(k, n)| k + 1 < n);
            return up(j, false, right);
        }
        if let Some(h) = q.as_keyword_hash_node() {
            let right = index_in(&h.elements(), node).is_some_and(|(k, n)| k + 1 < n);
            return up(j, false, right);
        }
        if let Some(a) = q.as_assoc_node() {
            return up(j, false, same(node, &a.key()));
        }
        if let Some(r) = q.as_range_node() {
            return up(j, false, same_opt(node, r.left()) && r.right().is_some());
        }
        if let Some(f) = q.as_for_node() {
            let right = if same(node, &f.collection()) {
                statements_present(f.statements())
            } else {
                !same_opt(node, f.statements().map(|s| s.as_node()))
            };
            return up(j, false, right);
        }
        if let Some(c) = q.as_class_node() {
            return up(j, false, !same_opt(node, c.body()) && c.body().is_some());
        }
        if Self::is_op_write_with_send(q) {
            // The receiver is in the `send`; the value ends the `op_asgn`.
            let value = q
                .as_index_operator_write_node()
                .map(|n| n.value())
                .or_else(|| q.as_index_or_write_node().map(|n| n.value()))
                .or_else(|| q.as_index_and_write_node().map(|n| n.value()))
                .or_else(|| q.as_call_operator_write_node().map(|n| n.value()))
                .or_else(|| q.as_call_or_write_node().map(|n| n.value()))
                .or_else(|| q.as_call_and_write_node().map(|n| n.value()));
            if value.is_some_and(|v| same(node, &v)) {
                return up(j, false, false);
            }
            return up(j, true, true);
        }
        if let Some(m) = q.as_multi_write_node() {
            return up(j, false, !same(node, &m.value()));
        }
        if q.as_match_predicate_node().is_some() || q.as_match_required_node().is_some() {
            return up(j, false, true);
        }
        // Assignments (value last), splats, `defined?`, interpolation and
        // the rest: the node is taken to be the last child.
        up(j, false, false)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Breakdown {
    Omitted,
    Needed,
    Omittable,
}

struct HashCtx {
    idx: usize,
    begin: usize,
    end: usize,
    braces: bool,
}

fn insertion(pos: usize, text: &str) -> Edit {
    insertion_range(pos, pos, text)
}

fn insertion_range(begin: usize, end: usize, text: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: text.as_bytes().to_vec(),
        replacement_json: None,
    }
}

impl<'pr> Visit<'pr> for Checker<'pr, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.on_hash(&node.elements(), true);
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.on_hash(&node.elements(), false);
        ruby_prism::visit_keyword_hash_node(self, node);
    }

    // Nodes the default visitor reaches without `visit_branch_node_enter`:
    // keep them on the stack too.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_else_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_block_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_block_argument_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_parameters_node(&mut self, node: &ruby_prism::ParametersNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_parameters_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_rescue_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_ensure_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_splat_node(&mut self, node: &ruby_prism::SplatNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_splat_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        let pushed = self.push_if_new(node.as_node());
        ruby_prism::visit_call_node(self, node);
        if pushed {
            self.stack.pop();
        }
    }

    fn visit_hash_pattern_node(&mut self, node: &ruby_prism::HashPatternNode<'pr>) {
        // `on_pair` ignores `hash_pattern` pairs; nested values may still
        // hold real hashes (`^(...)`), so keep visiting.
        ruby_prism::visit_hash_pattern_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, cfg: &Config) -> Vec<(usize, usize, String, Vec<(usize, usize, String)>)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let mut offs = check(&file, &result.node(), cfg);
        crate::offense::sort(&mut offs);
        offs.into_iter()
            .map(|o| {
                let edits = o
                    .edits
                    .iter()
                    .map(|e| (e.begin, e.end, e.replacement_str().into_owned()))
                    .collect();
                (o.begin, o.end, o.message, edits)
            })
            .collect()
    }

    fn cfg(style: Style, shorthand: Shorthand, target: f64) -> Config {
        Config {
            style,
            shorthand,
            target_ruby_version: target,
            ..Config::default()
        }
    }

    #[test]
    fn ruby19_rockets() {
        let offs = run(
            "x = { :a => 1, :b? => 2 }\n",
            &cfg(Style::Ruby19, Shorthand::Either, 2.7),
        );
        assert_eq!(offs.len(), 2);
        assert_eq!(offs[0].2, MSG_19);
        assert_eq!(offs[0].3, vec![(6, 12, "a: ".to_string())]);
    }

    #[test]
    fn ruby19_return_wraps() {
        let offs = run(
            "return :a => 1\n",
            &cfg(Style::Ruby19, Shorthand::Either, 2.7),
        );
        assert_eq!(
            offs[0].3,
            vec![
                (7, 7, "{".to_string()),
                (7, 13, "a: ".to_string()),
                (14, 14, "}".to_string())
            ]
        );
    }

    #[test]
    fn hash_rockets_style() {
        let offs = run(
            "f(a: 1, \"b\": 2)\n",
            &cfg(Style::HashRockets, Shorthand::Either, 2.7),
        );
        assert_eq!(offs.len(), 2);
        assert_eq!(
            offs[0].3,
            vec![(2, 3, ":a => ".to_string()), (3, 5, String::new())]
        );
        assert_eq!(offs[1].3[0], (8, 11, ":\"b\" => ".to_string()));
    }

    #[test]
    fn shorthand_always_adds_parentheses() {
        let offs = run(
            "foo value: value\nbar\n",
            &cfg(Style::Ruby19, Shorthand::Always, 3.1),
        );
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].2, OMIT_HASH_VALUE_MSG);
        assert_eq!(
            offs[0].3,
            vec![
                (3, 4, "(".to_string()),
                (4, 16, "value:".to_string()),
                (16, 16, ")".to_string())
            ]
        );
        let offs = run(
            "foo value: value\n",
            &cfg(Style::Ruby19, Shorthand::Always, 3.1),
        );
        assert_eq!(offs[0].3, vec![(4, 16, "value:".to_string())]);
    }

    #[test]
    fn shorthand_modifier_requires_value() {
        let offs = run(
            "foo value: value if bar\n",
            &cfg(Style::Ruby19, Shorthand::Always, 3.1),
        );
        assert!(offs.is_empty());
        let offs = run(
            "foo(value: value) if bar\n",
            &cfg(Style::Ruby19, Shorthand::Always, 3.1),
        );
        assert_eq!(offs.len(), 1);
    }

    #[test]
    fn shorthand_never_and_keywords() {
        let offs = run("f(a:, if:)\n", &cfg(Style::Ruby19, Shorthand::Never, 3.1));
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].3, vec![(2, 4, "a: a".to_string())]);
    }
}
