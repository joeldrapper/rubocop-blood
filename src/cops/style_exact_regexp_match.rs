//! `Style/ExactRegexpMatch`, matched on Prism's AST.
//!
//! Upstream matches `(call _ {:=~ :!~ :match :match?} (regexp (str $_)
//! (regopt)))` and `(send (regexp (str $_) (regopt)) :=== _)` with a
//! receiver, parses the `str` value with `regexp_parser` and reports when
//! the top-level expressions start with `bos`, an unquantified `literal`,
//! `eos` (anything may follow: `/\Afoo\zbar/` counts).
//!
//! * The `str` value: Parser keeps regexp escapes as written, drops
//!   backslash-newline, and drops the backslash of an escaped delimiter (or
//!   backslash) unless the character is a regexp metacharacter. Prism's
//!   translation (target >= 3.3) takes Prism's `unescaped`, which also drops
//!   the backslash before a multibyte character. A raw newline before the
//!   end of the content splits the regexp into several `str`s in both
//!   (no offense); a regexp with flags has a non-empty `regopt`.
//! * `regexp_parser` (2.13.4) is reproduced for what decides the match: the
//!   literal run (every character but `$()*+.?[\^|`, NUL and a `{` that
//!   opens a valid interval), a lone escape it scans as a literal (`\-`,
//!   `\y`, `\é`, ...), a quantifier on `\A`/`\z` (a second one wraps the
//!   anchor in a passive group), and a top-level alternation after `\z`.
//!   The rest is valid Onigmo (Parser and Prism reject the file otherwise),
//!   which `regexp_parser` parses.
//! * Correction (`boolean_result?`, `truthiness_only?`, `value_used?`,
//!   `parenthesize?`): Parser parents rebuilt from the Prism ancestors
//!   (multi-statement bodies and parentheses are `begin`, `begin...end`
//!   without `rescue`/`ensure` is `kwbegin`, a call with a literal block has
//!   the `block` as parent, an op-assign's receiver/index has its
//!   synthesized `send`).

use super::util::{literal_block, offense, operator_method, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, RegularExpressionNode, Visit};

pub const COP_NAME: &str = "Style/ExactRegexpMatch";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ExactRegexpMatch),
    notes: "0 diffs incl. -a/-A corrections (no config options): spec corpus, 11 corpus dirs \
            (19 offenses), default repos, rubocop spec suite (17), mini corpus, edge cases \
            (csend/`&.===`, numblock/itblock, heredocs, escaped delimiters, quotes/backslashes, \
            quantified anchors, alternation, flags, interpolation, multiline, value-used \
            vs condition contexts, parenthesized replacements, CRLF, ISO-8859-1, Shift_JIS, \
            Ruby 2.7/3.4); regexp_parser's tokenization of `\\A literal \\z` reproduced",
};

pub struct ExactRegexpMatch;

struct Cfg;

impl super::NativeCop for ExactRegexpMatch {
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
        let mut w = Walker {
            file,
            parser_gem: file.config.parser_engine() == "parser_whitequark",
            stack: vec![],
            out: vec![],
        };
        w.visit(&file.parse.node());
        w.out
    }
}

struct Walker<'a, 'f, 'pr> {
    file: &'a super::FileContext<'f>,
    parser_gem: bool,
    stack: Vec<Node<'pr>>,
    out: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        if let Some(call) = node.as_call_node() {
            self.check(&call, &node);
        }
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    // Prism's default visitors call these directly for typed fields (a
    // `for` body, an index target's arguments, ...), without the
    // branch-node hooks: keep them on the ancestor stack all the same.
    fn visit_statements_node(&mut self, n: &ruby_prism::StatementsNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_statements_node(w, n));
    }

    fn visit_arguments_node(&mut self, n: &ruby_prism::ArgumentsNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_arguments_node(w, n));
    }

    fn visit_else_node(&mut self, n: &ruby_prism::ElseNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_else_node(w, n));
    }

    fn visit_block_argument_node(&mut self, n: &ruby_prism::BlockArgumentNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_block_argument_node(w, n));
    }

    fn visit_splat_node(&mut self, n: &ruby_prism::SplatNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_splat_node(w, n));
    }

    fn visit_rescue_node(&mut self, n: &ruby_prism::RescueNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_rescue_node(w, n));
    }

    fn visit_ensure_node(&mut self, n: &ruby_prism::EnsureNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_ensure_node(w, n));
    }

    fn visit_block_node(&mut self, n: &ruby_prism::BlockNode<'pr>) {
        self.typed(n.as_node(), |w| ruby_prism::visit_block_node(w, n));
    }
}

impl<'pr> Walker<'_, '_, 'pr> {
    /// Visits a typed child with `node` on the stack (unless the generic
    /// hook already pushed it).
    fn typed(&mut self, node: Node<'pr>, f: impl FnOnce(&mut Self)) {
        if self.stack.last().is_some_and(|t| same(t, &node)) {
            f(self);
        } else {
            self.stack.push(node);
            f(self);
            self.stack.pop();
        }
    }

    fn check(&mut self, call: &CallNode<'pr>, node: &Node<'pr>) {
        let name = call.name().as_slice();
        if !matches!(name, b"=~" | b"!~" | b"match" | b"match?" | b"===") {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        let args = parser_args(call.arguments(), call.block());
        if args.len() != 1 {
            return;
        }
        let (regexp, subject) = if name == b"===" {
            if call.is_safe_navigation() {
                return;
            }
            (receiver.as_regular_expression_node(), &args[0])
        } else {
            (args[0].as_regular_expression_node(), &receiver)
        };
        let Some(value) = regexp.and_then(|r| self.str_value(&r)) else {
            return;
        };
        let Some((b, e)) = exact_literal(&value) else {
            return;
        };
        let text = String::from_utf8_lossy(&value[b..e]);
        let mut string = String::with_capacity(text.len());
        for c in text.chars() {
            if c == '\'' || c == '\\' {
                string.push('\\');
            }
            string.push(c);
        }
        let loc = subject.location();
        let subject_src = self
            .file
            .source
            .text(loc.start() as usize, loc.end() as usize);
        let op = if name == b"!~" { "!=" } else { "==" };
        let prefer = format!("{subject_src} {op} '{string}'");
        let (begin, end) = send_range(call);

        let mut path: Vec<&Node<'pr>> = self.stack.iter().collect();
        path.push(node);
        let i = path.len() - 1;
        let boolean_result =
            !call.is_safe_navigation() && matches!(name, b"===" | b"!~" | b"match?");
        let correctable = boolean_result || truthiness_only(&path, i);
        let edits = correctable.then(|| {
            let replacement = if parenthesize(&path, i) {
                format!("({prefer})")
            } else {
                prefer.clone()
            };
            vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]
        });
        self.out.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `{prefer}`."),
            begin,
            end,
            edits,
        ));
    }

    /// The value of the regexp's only `str` child, if it has exactly one
    /// and no options.
    fn str_value(&self, r: &RegularExpressionNode<'_>) -> Option<Vec<u8>> {
        if r.closing_loc().as_slice().len() != 1 {
            return None;
        }
        let content = r.content_loc().as_slice();
        // Prism's translation splits `%r'...'` as a non-interpolating
        // string: at every line end, backslash-newline included.
        let plain = !self.parser_gem && r.opening_loc().as_slice().ends_with(b"'");
        if content.is_empty() || splits_lines(content, plain) {
            return None;
        }
        if !self.parser_gem {
            return Some(r.unescaped().to_vec());
        }
        let opening = r.opening_loc().as_slice();
        let start = opening.last().copied().unwrap_or(b'/');
        let end = *r.closing_loc().as_slice().first()?;
        let c = r.content_loc();
        let text = self
            .file
            .source
            .text(c.start() as usize, c.end() as usize)
            .into_owned();
        Some(parser_regexp_value(text.as_bytes(), start, end))
    }
}

/// Whether a raw line break (not a backslash-newline) comes before the
/// content's last byte: Parser (and Prism's translation) then emit one
/// `str` per line (`plain`: backslash-newline too).
fn splits_lines(content: &[u8], plain: bool) -> bool {
    let mut i = 0;
    while i < content.len() {
        match content[i] {
            // A backslash-CRLF continuation is one escaped line break
            // (Parser reads the source with CRLF normalized to LF).
            b'\\' if !plain && content[i + 1..].starts_with(b"\r\n") => i += 3,
            b'\\' if !plain => i += 2,
            b'\n' if i + 1 < content.len() => return true,
            _ => i += 1,
        }
    }
    false
}

/// Parser's `REGEXP_META_CHARACTERS`.
fn regexp_meta(c: u8) -> bool {
    b"\\$()*+.<>?[]^{|}".contains(&c)
}

/// The `str` value Parser's lexer builds for regexp content: escapes as
/// written, except backslash-newline (dropped) and an escaped delimiter or
/// backslash that is not a metacharacter (the backslash dropped).
fn parser_regexp_value(content: &[u8], start: u8, end: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(content.len());
    let mut i = 0;
    while i < content.len() {
        let b = content[i];
        if b != b'\\' || i + 1 >= content.len() {
            out.push(b);
            i += 1;
            continue;
        }
        let c = content[i + 1];
        if c == b'\n' {
            i += 2;
            continue;
        }
        let len = utf8_len(c);
        let munge = c == b'\\' || c == start || c == end;
        if munge && !regexp_meta(c) {
            out.push(c);
        } else {
            out.push(b'\\');
            out.extend_from_slice(&content[i + 1..(i + 1 + len).min(content.len())]);
        }
        i += 1 + len;
    }
    out
}

fn utf8_len(b: u8) -> usize {
    match b {
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf7 => 4,
        _ => 1,
    }
}

/// The byte range of `parsed_regexp[1].text` when upstream's
/// `exact_match_pattern?` holds for `regexp_parser`'s parse of `v`.
fn exact_literal(v: &[u8]) -> Option<(usize, usize)> {
    // A raw byte that isn't valid UTF-8 (possible in an ASCII-8BIT source)
    // makes upstream's regexp parse fail, so it never reports such a regexp.
    if !v.starts_with(b"\\A") || v.contains(&0) || std::str::from_utf8(v).is_err() {
        return None;
    }
    let mut p = 2;
    p = anchor_quantifier(v, p)?;
    let start = p;
    if *v.get(p)? == b'\\' {
        let c = *v.get(p + 1)?;
        if !literal_escape(c) {
            return None;
        }
        p += 1 + utf8_len(c);
    } else {
        while p < v.len() && literal_char(v, p) {
            p += utf8_len(v[p]);
        }
        if p == start {
            return None;
        }
    }
    let end = p;
    if !v[p..].starts_with(b"\\z") {
        return None;
    }
    p = anchor_quantifier(v, p + 2)?;
    if top_level_alternation(&v[p..]) {
        return None;
    }
    Some((start, end))
}

/// Skips the quantifier of an anchor at `p`; `None` when a second one
/// follows (`regexp_parser` wraps the anchor in an implicit passive group).
fn anchor_quantifier(v: &[u8], p: usize) -> Option<usize> {
    match quantifier_len(v, p) {
        Some(n) => quantifier_len(v, p + n).is_none().then_some(p + n),
        None => Some(p),
    }
}

/// The length of the quantifier token `regexp_parser` scans at `p`.
fn quantifier_len(v: &[u8], p: usize) -> Option<usize> {
    match *v.get(p)? {
        b'?' | b'*' | b'+' => Some(if matches!(v.get(p + 1), Some(b'?' | b'+')) {
            2
        } else {
            1
        }),
        b'{' => {
            let n = interval_len(v, p)?;
            let ranged = v[p..p + n].contains(&b',');
            Some(if ranged && v.get(p + n) == Some(&b'?') {
                n + 1
            } else {
                n
            })
        }
        _ => None,
    }
}

/// The length of a valid interval (`{n}`, `{n,}`, `{,m}`, `{n,m}`) at `p`.
fn interval_len(v: &[u8], p: usize) -> Option<usize> {
    let digits = |q: usize| {
        v[q.min(v.len())..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count()
    };
    let mut q = p + 1;
    let a = digits(q);
    q += a;
    let mut b = 0;
    if v.get(q) == Some(&b',') {
        q += 1;
        b = digits(q);
        q += b;
    }
    (v.get(q) == Some(&b'}') && a + b > 0).then_some(q + 1 - p)
}

/// Whether the character at `p` continues a literal run.
fn literal_char(v: &[u8], p: usize) -> bool {
    match v[p] {
        b'$' | b'(' | b')' | b'*' | b'+' | b'.' | b'?' | b'[' | b'\\' | b'^' | b'|' | 0 => false,
        b'{' => interval_len(v, p).is_none(),
        _ => true,
    }
}

/// Whether `regexp_parser` scans `\c` as a lone `literal` token.
fn literal_escape(c: u8) -> bool {
    c >= 0x80
        || matches!(
            c,
            0..=35
                | b'%'
                | b'&'
                | b'\''
                | b','
                | b'-'
                | b'/'
                | b':'..=b'>'
                | b'@'
                | b'E'
                | b'F'
                | b'I'
                | b'J'
                | b'L'
                | b'N'..=b'Q'
                | b'T'..=b'V'
                | b'Y'
                | b'_'
                | b'`'
                | b'g'
                | b'i'..=b'm'
                | b'o'..=b'q'
                | b'y'
                | b'~'
                | 127
        )
}

/// Whether `rest` (what follows `\z` and its quantifier) holds a `|`
/// outside any group or character set, which makes the root an
/// alternation.
fn top_level_alternation(rest: &[u8]) -> bool {
    let mut depth = 0usize;
    let mut i = 0;
    while i < rest.len() {
        match rest[i] {
            b'\\' => i += 1,
            b'[' => {
                i = skip_set(rest, i);
                continue;
            }
            b'(' if rest[i + 1..].starts_with(b"?#") => {
                i += rest[i..]
                    .iter()
                    .position(|&b| b == b')')
                    .unwrap_or(rest.len() - i);
            }
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'|' if depth == 0 => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// The index after the character set opening at `i` (nested sets and
/// escapes skipped; a `]` first in the set is literal).
fn skip_set(v: &[u8], mut i: usize) -> usize {
    let mut depth = 0usize;
    while i < v.len() {
        match v[i] {
            b'\\' => i += 1,
            b'[' => {
                depth += 1;
                i += 1;
                if v.get(i) == Some(&b'^') {
                    i += 1;
                }
                if v.get(i) == Some(&b']') {
                    i += 1;
                }
                continue;
            }
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    v.len()
}

/// A Parser parent, as `value_used?`, `truthiness_only?` and
/// `parenthesize?` see it.
#[derive(Clone, Copy)]
enum Parent {
    /// `begin` (`last`: the node is its last child).
    Begin {
        last: bool,
    },
    /// `kwbegin`.
    KwBegin {
        last: bool,
    },
    /// Types whose `value_used?` is the parent's: `array`, `hash`, `pair`,
    /// `dstr`, `dsym`, `regexp`, `xstr`, `defined?`, ranges, flip-flops,
    /// `when`.
    Through,
    For {
        body: bool,
    },
    If {
        cond: bool,
    },
    Case {
        cond: bool,
    },
    While {
        cond: bool,
        post: bool,
    },
    AndOr,
    Call {
        bang: bool,
        csend: bool,
        receiver: bool,
        operator: bool,
    },
    Other,
}

fn key<'pr>(n: &Node<'pr>) -> (usize, usize, std::mem::Discriminant<Node<'pr>>) {
    let l = n.location();
    (
        l.start() as usize,
        l.end() as usize,
        std::mem::discriminant(n),
    )
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    key(a) == key(b)
}

fn pure_kwbegin(n: &Node<'_>) -> bool {
    n.as_begin_node().is_some_and(|b| {
        b.begin_keyword_loc().is_some()
            && b.rescue_clause().is_none()
            && b.ensure_clause().is_none()
    })
}

fn is_last<'pr>(stmts: impl Iterator<Item = Node<'pr>>, child: &Node<'_>) -> bool {
    stmts.last().is_some_and(|l| same(&l, child))
}

/// The Parser parent of `path[i]`: its index in `path` (`None` for a
/// parent outside the path, such as a call's `block`) and kind; `None` at
/// the root.
fn parser_parent(path: &[&Node<'_>], i: usize) -> Option<(Option<usize>, Parent)> {
    let child = path[i];
    if child
        .as_call_node()
        .is_some_and(|c| literal_block(&c).is_some())
    {
        return Some((None, Parent::Other));
    }
    let mut j = i;
    loop {
        if j == 0 {
            return None;
        }
        j -= 1;
        let p = path[j];
        let kind = match p {
            Node::StatementsNode { .. } => {
                let s = p.as_statements_node().unwrap();
                let wrapped = j > 0
                    && (matches!(
                        path[j - 1],
                        Node::ParenthesesNode { .. } | Node::EmbeddedStatementsNode { .. }
                    ) || pure_kwbegin(path[j - 1]));
                if wrapped || s.body().len() < 2 {
                    continue;
                }
                Parent::Begin {
                    last: is_last(s.body().iter(), child),
                }
            }
            Node::ElseNode { .. } | Node::ArgumentsNode { .. } => continue,
            Node::ProgramNode { .. } => return None,
            Node::ParenthesesNode { .. } => {
                let last = match p.as_parentheses_node().unwrap().body() {
                    Some(b) => match b.as_statements_node() {
                        Some(s) => is_last(s.body().iter(), child),
                        None => same(&b, child),
                    },
                    None => false,
                };
                Parent::Begin { last }
            }
            Node::EmbeddedStatementsNode { .. } => Parent::Begin {
                last: p
                    .as_embedded_statements_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| is_last(s.body().iter(), child)),
            },
            Node::BeginNode { .. } if pure_kwbegin(p) => Parent::KwBegin {
                last: p
                    .as_begin_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| is_last(s.body().iter(), child)),
            },
            Node::AndNode { .. } | Node::OrNode { .. } => Parent::AndOr,
            Node::IfNode { .. } => Parent::If {
                cond: same(&p.as_if_node().unwrap().predicate(), child),
            },
            Node::UnlessNode { .. } => Parent::If {
                cond: same(&p.as_unless_node().unwrap().predicate(), child),
            },
            Node::WhileNode { .. } => {
                let w = p.as_while_node().unwrap();
                Parent::While {
                    cond: same(&w.predicate(), child),
                    post: w.is_begin_modifier(),
                }
            }
            Node::UntilNode { .. } => {
                let w = p.as_until_node().unwrap();
                Parent::While {
                    cond: same(&w.predicate(), child),
                    post: w.is_begin_modifier(),
                }
            }
            Node::CaseNode { .. } => Parent::Case {
                cond: p
                    .as_case_node()
                    .unwrap()
                    .predicate()
                    .is_some_and(|c| same(&c, child)),
            },
            Node::ForNode { .. } => Parent::For {
                body: p
                    .as_for_node()
                    .unwrap()
                    .statements()
                    .is_some_and(|s| same(&s.as_node(), path[j + 1])),
            },
            Node::WhenNode { .. }
            | Node::ArrayNode { .. }
            | Node::HashNode { .. }
            | Node::KeywordHashNode { .. }
            | Node::AssocNode { .. }
            | Node::DefinedNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::InterpolatedSymbolNode { .. }
            | Node::InterpolatedRegularExpressionNode { .. }
            | Node::InterpolatedXStringNode { .. }
            | Node::RangeNode { .. }
            | Node::FlipFlopNode { .. } => Parent::Through,
            Node::CallNode { .. } => {
                let c = p.as_call_node().unwrap();
                let name = c.name().as_slice();
                Parent::Call {
                    bang: name == b"!",
                    csend: c.is_safe_navigation(),
                    receiver: c.receiver().is_some_and(|r| same(&r, child)),
                    operator: operator_method(name) && name != b"[]",
                }
            }
            // An op-assign's target is a `send` of its own in Parser.
            Node::CallOperatorWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallTargetNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexTargetNode { .. } => target_send(p, path[j + 1], child),
            _ => Parent::Other,
        };
        return Some((Some(j), kind));
    }
}

/// The Parser parent of `child` under an op-assign or masgn target `p`
/// (`below` is the Prism child of `p` on the path).
fn target_send(p: &Node<'_>, below: &Node<'_>, child: &Node<'_>) -> Parent {
    let call = |receiver: bool, operator: bool| Parent::Call {
        bang: false,
        csend: false,
        receiver,
        operator,
    };
    let receiver = match p {
        Node::CallOperatorWriteNode { .. } => p.as_call_operator_write_node().unwrap().receiver(),
        Node::CallAndWriteNode { .. } => p.as_call_and_write_node().unwrap().receiver(),
        Node::CallOrWriteNode { .. } => p.as_call_or_write_node().unwrap().receiver(),
        Node::CallTargetNode { .. } => Some(p.as_call_target_node().unwrap().receiver()),
        Node::IndexOperatorWriteNode { .. } => p.as_index_operator_write_node().unwrap().receiver(),
        Node::IndexAndWriteNode { .. } => p.as_index_and_write_node().unwrap().receiver(),
        Node::IndexOrWriteNode { .. } => p.as_index_or_write_node().unwrap().receiver(),
        Node::IndexTargetNode { .. } => Some(p.as_index_target_node().unwrap().receiver()),
        _ => None,
    };
    if receiver.is_some_and(|r| same(&r, child)) {
        return call(true, false);
    }
    if below.as_arguments_node().is_some() {
        // `recv[args] op= v` reads with `:[]`; a masgn target writes with `:[]=`.
        return call(false, p.as_index_target_node().is_some());
    }
    Parent::Other
}

/// `Node#value_used?` for `path[i]`.
fn value_used(path: &[&Node<'_>], i: usize) -> bool {
    let Some((j, kind)) = parser_parent(path, i) else {
        return false;
    };
    let up = || j.is_some_and(|j| value_used(path, j));
    match kind {
        Parent::Through => up(),
        Parent::Begin { last } | Parent::KwBegin { last } => last && up(),
        Parent::For { body } => !body || up(),
        Parent::If { cond } | Parent::Case { cond } => cond || up(),
        Parent::While { cond, .. } => cond,
        Parent::AndOr | Parent::Call { .. } | Parent::Other => true,
    }
}

/// The cop's `truthiness_only?` for `path[i]`.
fn truthiness_only(path: &[&Node<'_>], i: usize) -> bool {
    if !value_used(path, i) {
        return true;
    }
    let Some((j, kind)) = parser_parent(path, i) else {
        return false;
    };
    match kind {
        Parent::Begin { .. } | Parent::AndOr => j.is_some_and(|j| truthiness_only(path, j)),
        Parent::If { cond } => cond,
        Parent::While { cond, post } => !post && cond,
        Parent::Call { bang, csend, .. } => bang && !csend,
        _ => false,
    }
}

/// The cop's `parenthesize?` for `path[i]`.
fn parenthesize(path: &[&Node<'_>], i: usize) -> bool {
    match parser_parent(path, i) {
        Some((
            _,
            Parent::Call {
                receiver, operator, ..
            },
        )) => receiver || operator,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lit(v: &str) -> Option<&str> {
        exact_literal(v.as_bytes()).map(|(b, e)| &v[b..e])
    }

    #[test]
    fn literal_detection() {
        assert_eq!(lit(r"\Afoo\z"), Some("foo"));
        assert_eq!(lit(r"\Afoo\zbar"), Some("foo"));
        assert_eq!(lit(r"\Afoo\z|bar"), None);
        assert_eq!(lit(r"\Afoo\z(a|b)"), Some("foo"));
        assert_eq!(lit(r"\Afoo\z[|]"), Some("foo"));
        assert_eq!(lit(r"\Afoo\z(?#\)|"), None);
        assert_eq!(lit(r"\Afo+\z"), None);
        assert_eq!(lit(r"\Aa{2}\z"), None);
        assert_eq!(lit(r"\Aa{,}\z"), Some("a{,}"));
        assert_eq!(lit(r"\Aa{ 1}\z"), Some("a{ 1}"));
        assert_eq!(lit(r"\A*foo\z"), Some("foo"));
        assert_eq!(lit(r"\A**foo\z"), None);
        assert_eq!(lit(r"\A{2}?foo\z"), None);
        assert_eq!(lit(r"\A{2,3}?foo\z"), Some("foo"));
        assert_eq!(lit(r"\Afoo\z{2}+"), None);
        assert_eq!(lit(r"\Afoo\z*+"), Some("foo"));
        assert_eq!(lit(r"\A\-\z"), Some(r"\-"));
        assert_eq!(lit(r"\A\-a\z"), None);
        assert_eq!(lit(r"\A\d\z"), None);
        assert_eq!(lit("\\A\\é\\z"), Some("\\é"));
        assert_eq!(lit(r"\A\z"), None);
        assert_eq!(lit(r"\Aa.b\z"), None);
    }

    #[test]
    fn binary_bytes_are_never_exact() {
        // Raw non-UTF-8 bytes from an ASCII-8BIT source: no offense upstream,
        // and no out-of-bounds slice here.
        assert_eq!(exact_literal(b"\\A\xC2"), None);
        assert_eq!(exact_literal(b"\\A\xC2\\z"), None);
        assert_eq!(exact_literal(b"\\A\xFF\\z"), None);
        assert_eq!(exact_literal("\\Aab\u{e9}\\z".as_bytes()), Some((2, 6)));
    }

    #[test]
    fn parser_values() {
        let v = |s: &str, a: u8, b: u8| {
            String::from_utf8(parser_regexp_value(s.as_bytes(), a, b)).unwrap()
        };
        assert_eq!(v(r"\Aa\/b\z", b'/', b'/'), r"\Aa/b\z");
        assert_eq!(v(r"\Aa\}b\z", b'{', b'}'), r"\Aa\}b\z");
        assert_eq!(v("\\Aa\\\nb\\z", b'/', b'/'), r"\Aab\z");
        assert_eq!(v(r"\A\\\z", b'/', b'/'), r"\A\\\z");
        assert_eq!(v(r"\A\!\z", b'!', b'!'), r"\A!\z");
    }
}
