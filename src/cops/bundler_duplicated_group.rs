//! `Bundler/DuplicatedGroup`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) searches the whole AST, in pre-order, for
//! `(send nil? :group ...)` and groups the matches by a key: the nearest
//! ancestor `block` (not `numblock`/`itblock`) whose method is `source`,
//! `git`, `platforms` or `path` contributes `"#{method}#{first_argument
//! source}"`, followed by the group's attributes, sorted and joined with no
//! separator. Every group after the first of a key is reported, on the first
//! line of its `send`, from the send's column to its `last_column` (a range
//! that can be empty or run past the first line), with `Gem group `<args
//! sources joined by ", ">` already defined on line <first's line> of the
//! Gemfile.`. No configuration, no autocorrect; the department severity
//! (the `Severity: warning` of `default.yml` is applied by the runner).
//!
//! An attribute is, per Parser argument:
//!
//! * a `hash` (braced, or keyword arguments, which rubocop-ast builds as
//!   `hash`): its `pair` sources (not `kwsplat`s), sorted and joined by ", ";
//! * a node that responds to `value`: `str`/`sym` give their contents,
//!   `int`/`float`/`rational`/`complex` Ruby's `to_s` of the number, `dstr`
//!   the join of its children's values (a `begin` or a variable gives its
//!   source), and `xstr` the `to_s` of its first child node (an s-expression);
//! * anything else: its source.
//!
//! Parser shapes over Prism:
//!
//! * The `send`s are receiver-less `CallNode`s named `group`; their Parser
//!   arguments are Prism's plus a `&blk`, and their range excludes a
//!   literal block (`send_range`).
//! * The ancestor `block`s are `CallNode`s with a literal `BlockNode`: the
//!   call's receiver and arguments are inside Parser's `block` too, and so
//!   is the group's own block. Numbered-parameter blocks are `numblock`s
//!   from target Ruby 2.7, `it` blocks `itblock`s from 3.4.
//! * `__FILE__` is a `str` of the file path, `__LINE__` an `int`; `- 1` (a
//!   sign, a space and a number) is one `int` under parser_whitequark and a
//!   `-@` send under parser_prism.
//! * Multi-line strings and heredocs are `dstr`s of one `str` per line in
//!   Parser; their joined value equals Prism's unescaped content.
//!
//! Not reproduced (no corpus hits; would need Parser's `inspect` of a node):
//! an `xstr` argument whose first child is an interpolation, or that spans
//! lines, is keyed by its source.

use super::bundler_gem_comment::gem_declaration::utf8_bytes;
use super::util::{
    BlockKind, block_kind, column, literal_block, offense, parser_args, send_range, signed_numeric,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Bundler/DuplicatedGroup";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&DuplicatedGroup),
    notes: "0 diffs: spec corpus, corpus (own/default config)",
};

pub struct DuplicatedGroup;

struct Cfg {
    /// Target Ruby 2.7+: numbered-parameter blocks are `numblock`s.
    numblock: bool,
    /// Target Ruby 3.4+: `it` blocks are `itblock`s.
    itblock: bool,
}

impl super::NativeCop for DuplicatedGroup {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
        }))
    }
}

/// One `group` send, in search order.
struct Group {
    key: Vec<u8>,
    begin: usize,
    end: usize,
    line: usize,
    name: String,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let mut w = Walker {
            cfg: self,
            file,
            path: file.path.as_os_str().as_bytes(),
            fold_signed: file.config.parser_engine() == "parser_whitequark",
            sources: vec![],
            groups: vec![],
        };
        w.visit(&file.parse.node());

        // `group_by` keeps the keys in first-occurrence order.
        let mut keys: Vec<(&[u8], Vec<usize>)> = vec![];
        for (i, g) in w.groups.iter().enumerate() {
            match keys.iter_mut().find(|(k, _)| *k == g.key.as_slice()) {
                Some((_, v)) => v.push(i),
                None => keys.push((&g.key, vec![i])),
            }
        }
        let mut offenses = vec![];
        for (_, idx) in keys.iter().filter(|(_, v)| v.len() > 1) {
            let first = w.groups[idx[0]].line;
            for &i in &idx[1..] {
                let g = &w.groups[i];
                let msg = format!(
                    "Gem group `{}` already defined on line {} of the Gemfile.",
                    g.name, first
                );
                offenses.push(offense(
                    COP_NAME,
                    Severity::Convention,
                    msg,
                    g.begin,
                    g.end,
                    None,
                ));
            }
        }
        offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    path: &'a [u8],
    fold_signed: bool,
    /// Keys of the enclosing `source`/`git`/`platforms`/`path` blocks.
    sources: Vec<Vec<u8>>,
    groups: Vec<Group>,
}

const SOURCE_BLOCK_NAMES: [&[u8]; 4] = [b"source", b"git", b"platforms", b"path"];

impl Walker<'_, '_> {
    fn src(&self, node: &Node<'_>) -> &[u8] {
        let l = node.location();
        &self.file.source.raw[l.start() as usize..l.end() as usize]
    }

    /// The `source_key` a qualifying ancestor block gives, if this call is
    /// one.
    fn source_key(&self, call: &CallNode<'_>) -> Option<Vec<u8>> {
        let block = literal_block(call)?;
        let is_block = match block_kind(&block) {
            BlockKind::Block => true,
            BlockKind::Numblock => !self.cfg.numblock,
            BlockKind::Itblock => !self.cfg.itblock,
        };
        let name = call.name().as_slice();
        if !is_block || !SOURCE_BLOCK_NAMES.contains(&name) {
            return None;
        }
        let mut key = name.to_vec();
        if let Some(a) = parser_args(call.arguments(), call.block()).first() {
            key.extend_from_slice(self.src(a));
        }
        Some(key)
    }

    fn record(&mut self, call: &CallNode<'_>) {
        let args = parser_args(call.arguments(), call.block());
        let mut attrs: Vec<Vec<u8>> = args.iter().map(|a| self.attribute(a)).collect();
        attrs.sort();
        let mut key = self.sources.last().cloned().unwrap_or_default();
        for a in attrs {
            key.extend_from_slice(&a);
        }
        let name = args
            .iter()
            .map(|a| {
                let l = a.location();
                self.file
                    .source
                    .text(l.start() as usize, l.end() as usize)
                    .into_owned()
            })
            .collect::<Vec<_>>()
            .join(", ");

        let src = self.file.source;
        let idx = src.line_index();
        let (begin, end) = send_range(call);
        let col = column(src, begin);
        let last_col = column(src, end);
        // `source_range(buffer, first_line, column...last_column)`.
        let len = last_col.saturating_sub(col);
        let end = super::util::byte_at_char(src, idx.char_offset(begin) + len);
        self.groups.push(Group {
            key,
            begin,
            end,
            line: idx.line_of(begin) + 1,
            name,
        });
    }

    /// `group_attributes` for one argument.
    fn attribute(&self, node: &Node<'_>) -> Vec<u8> {
        let elements = if let Some(h) = node.as_hash_node() {
            Some(h.elements())
        } else {
            node.as_keyword_hash_node().map(|h| h.elements())
        };
        if let Some(elements) = elements {
            let mut pairs: Vec<&[u8]> = elements
                .iter()
                .filter(|e| e.as_assoc_node().is_some())
                .map(|e| self.src(&e))
                .collect();
            pairs.sort();
            return pairs.join(&b", "[..]);
        }
        self.value(node).unwrap_or_else(|| self.src(node).to_vec())
    }

    /// `node.value.to_s` for nodes that respond to `value`.
    fn value(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        // Values as Parser's UTF-8 buffer holds them.
        if let Some(n) = node.as_string_node() {
            return Some(utf8_bytes(
                self.file.source,
                n.unescaped(),
                n.is_forced_utf8_encoding(),
            ));
        }
        if let Some(n) = node.as_symbol_node() {
            return Some(utf8_bytes(
                self.file.source,
                n.unescaped(),
                n.is_forced_utf8_encoding(),
            ));
        }
        if let Some(n) = node.as_interpolated_string_node() {
            let mut out = vec![];
            for p in n.parts().iter() {
                match self.value(&p) {
                    Some(v) => out.extend_from_slice(&v),
                    None => {
                        let p = p.as_embedded_variable_node().map_or(p, |v| v.variable());
                        out.extend_from_slice(self.src(&p));
                    }
                }
            }
            return Some(out);
        }
        if let Some(n) = node.as_x_string_node() {
            let v = &utf8_bytes(self.file.source, n.unescaped(), n.is_forced_utf8_encoding())[..];
            let single_line = !n.location().as_slice().contains(&b'\n');
            if v.is_empty() {
                return Some(vec![]);
            }
            if single_line {
                return Some(format!("(str {})", ruby_inspect(v)).into_bytes());
            }
            return None;
        }
        if node.as_source_file_node().is_some() {
            return Some(self.path.to_vec());
        }
        if node.as_source_line_node().is_some() {
            let line = self
                .file
                .source
                .line_index()
                .line_of(node.location().start() as usize)
                + 1;
            return Some(line.to_string().into_bytes());
        }
        if let Some(c) = node.as_call_node()
            && self.fold_signed
            && let Some(num) = signed_numeric(&c)
        {
            return numeric(&num, c.name().as_slice() == b"-@").map(String::into_bytes);
        }
        numeric(node, false).map(String::into_bytes)
    }
}

/// Ruby's `to_s` of a numeric literal's value, negated if `neg`.
fn numeric(node: &Node<'_>, neg: bool) -> Option<String> {
    if let Some(n) = node.as_integer_node() {
        return Some(int_to_s(&n.value(), neg));
    }
    if let Some(n) = node.as_float_node() {
        return Some(float_to_s(if neg { -n.value() } else { n.value() }));
    }
    if let Some(n) = node.as_rational_node() {
        return Some(format!(
            "{}/{}",
            int_to_s(&n.numerator(), neg),
            int_to_s(&n.denominator(), false)
        ));
    }
    if let Some(n) = node.as_imaginary_node() {
        // `Complex(0, imag).to_s`.
        let imag = numeric(&n.numeric(), neg)?;
        let (sign, abs) = match imag.strip_prefix('-') {
            Some(a) => ('-', a.to_string()),
            None => ('+', imag),
        };
        let star = if abs == "Infinity" || abs == "NaN" {
            "*"
        } else {
            ""
        };
        return Some(format!("0{sign}{abs}{star}i"));
    }
    None
}

/// `Integer#to_s` of Prism's integer, negated if `negate`.
fn int_to_s(v: &ruby_prism::Integer<'_>, negate: bool) -> String {
    let (neg, digits) = v.to_u32_digits();
    let mut limbs: Vec<u32> = digits.to_vec();
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return "0".to_string();
    }
    // Repeated division by 10^9, least significant chunk first.
    let mut chunks = vec![];
    while !limbs.is_empty() {
        let mut rem: u64 = 0;
        for l in limbs.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*l);
            *l = (cur / 1_000_000_000) as u32;
            rem = cur % 1_000_000_000;
        }
        chunks.push(rem as u32);
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
    }
    let mut s = String::new();
    if neg != negate {
        s.push('-');
    }
    s.push_str(&chunks.last().unwrap().to_string());
    for c in chunks.iter().rev().skip(1) {
        s.push_str(&format!("{c:09}"));
    }
    s
}

/// `Float#to_s`.
fn float_to_s(f: f64) -> String {
    if f.is_nan() {
        return "NaN".to_string();
    }
    if f.is_infinite() {
        return if f < 0.0 { "-Infinity" } else { "Infinity" }.to_string();
    }
    let sign = if f.is_sign_negative() { "-" } else { "" };
    if f == 0.0 {
        return format!("{sign}0.0");
    }
    // Shortest round-trip digits and the decimal exponent.
    let e = format!("{:e}", f.abs());
    let (mant, exp) = e.split_once('e').expect("exponent");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let decpt: i64 = exp.parse::<i64>().expect("exponent") + 1;
    let n = digits.len() as i64;
    if decpt > 0 && decpt < 16 {
        if n <= decpt {
            format!("{sign}{digits}{}.0", "0".repeat((decpt - n) as usize))
        } else {
            let (a, b) = digits.split_at(decpt as usize);
            format!("{sign}{a}.{b}")
        }
    } else if decpt <= 0 && decpt > -4 {
        format!("{sign}0.{}{digits}", "0".repeat((-decpt) as usize))
    } else {
        let (a, b) = digits.split_at(1);
        let b = if b.is_empty() { "0" } else { b };
        let x = decpt - 1;
        let xs = if x < 0 { '-' } else { '+' };
        format!("{sign}{a}.{b}e{xs}{:02}", x.abs())
    }
}

/// `String#inspect` of a UTF-8 string (printable characters as they are).
fn ruby_inspect(v: &[u8]) -> String {
    let s = String::from_utf8_lossy(v);
    let mut out = String::from("\"");
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '#' if matches!(chars.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x0c' => out.push_str("\\f"),
            '\x0b' => out.push_str("\\v"),
            '\x08' => out.push_str("\\b"),
            '\x07' => out.push_str("\\a"),
            '\x1b' => out.push_str("\\e"),
            '\x7f' => out.push_str("\\x7F"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04X}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.receiver().is_none() && node.name().as_slice() == b"group" {
            self.record(node);
        }
        match self.source_key(node) {
            Some(key) => {
                self.sources.push(key);
                ruby_prism::visit_call_node(self, node);
                self.sources.pop();
            }
            None => ruby_prism::visit_call_node(self, node),
        }
    }
}
