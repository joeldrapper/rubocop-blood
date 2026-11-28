//! `Lint/FormatParameterMismatch`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (no `csend`: it has
//! no `on_csend`) to `format`, `sprintf` or `%` on a string, parses the
//! format string with `Utils::FormatString` and compares the number of
//! fields with the number of arguments. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.`. Its Parser arguments are
//!   Prism's plus a `&blk` block pass (`util::parser_args`).
//! * `str`/`dstr` (`string_type?`) = a StringNode (`"..."`, `'...'`, `%q`,
//!   `?a`, heredocs), an InterpolatedStringNode, or `__FILE__` (a
//!   SourceFileNode, which Parser emits as a `str`). The one place where
//!   `str` and `dstr` differ (`first_arg.type?(:dstr, :array)` with no
//!   fields) only sees non-heredoc literals: an InterpolatedStringNode is a
//!   `dstr`, and so is a StringNode whose content Parser's lexer splits into
//!   more than one line (a newline before the last content byte, unless an
//!   interpolating literal escapes it with an odd number of backslashes).
//! * `const_type?` = ConstantReadNode/ConstantPathNode; `loc.name` is the
//!   last segment's name (`::Kernel` and `Foo::Kernel` both count).
//! * `splat_type?` = a SplatNode with an operand: an anonymous `*` is
//!   Parser's `forwarded_restarg`, which is no splat.
//! * `array_type?` = an ArrayNode (`[...]`, `%w`, `%i`, ...); its
//!   `child_nodes` are its elements (a braceless hash is one KeywordHashNode).
//! * `node.source` is the buffer's text of the node (`SourceFile::text`,
//!   UTF-8 with CRLF folded): a heredoc's is its opener `<<~X`, as Prism's
//!   location.
//!
//! `FormatString`'s `SEQUENCE` regexp is reproduced as a backtracking matcher
//! that enumerates each sub-pattern's end positions in Onigmo's priority
//! order (greedy quantifiers longest first, `.*?` shortest first,
//! alternatives left to right), keeping only what the cop reads: the match
//! text, whether a `name` group took part and whether it is `%%`.
//!
//! Upstream exceptions reproduced as cop errors: `"..".%` with no argument
//! (`NoMethodError` in `heredoc?`), and `FormatString#max_digit_dollar_num`
//! comparing `nil` with an Integer when a numbered format string also holds
//! `%%` (`ArgumentError` from `Array#max`).

use super::util::{offense, parser_args};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/FormatParameterMismatch";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FormatParameterMismatch),
    notes: "0 diffs: spec corpus, 10 real-repo runs (own/default config), and ~7.6k \
            offenses from fuzzed format strings (Ruby 3.3 and 3.4/Prism engine); \
            no options. Reproduces upstream's NoMethodError (`\"..\".%` without \
            arguments) and Array#max ArgumentError (numbered sequences with `%%`).",
};

const MSG_INVALID: &str = "Format string is invalid because formatting sequence types \
                           (numbered, named or unnumbered) are mixed.";

pub struct FormatParameterMismatch;

pub struct Cfg;

impl super::NativeCop for FormatParameterMismatch {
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

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

// ---------------------------------------------------------------------------
// Utils::FormatString
// ---------------------------------------------------------------------------

/// One `FormatSequence`, as far as this cop reads it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sequence {
    /// `match[0]`.
    pub source: String,
    /// `name` is set (a `<name>` or `{name}` group took part).
    pub named: bool,
    /// `type == '%'` (`%%`).
    pub percent: bool,
}

/// An arbitrary-size non-negative integer as normalized decimal digits
/// (`String#to_i` of `\d+`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Num(String);

impl Num {
    fn from_digits(d: &str) -> Num {
        let t = d.trim_start_matches('0');
        Num(if t.is_empty() { "0".into() } else { t.into() })
    }

    fn from_usize(n: usize) -> Num {
        Num(n.to_string())
    }

    fn is_zero(&self) -> bool {
        self.0 == "0"
    }

    fn cmp_num(&self, o: &Num) -> std::cmp::Ordering {
        self.0.len().cmp(&o.0.len()).then_with(|| self.0.cmp(&o.0))
    }

    /// `rb_cmperr`'s view of the value: a Fixnum is inspected, a Bignum
    /// shows its class.
    fn cmperr_name(&self) -> String {
        match self.0.parse::<u128>() {
            Ok(v) if v < (1u128 << 62) => self.0.clone(),
            _ => "Integer".into(),
        }
    }
}

impl Sequence {
    /// `FormatSequence#arity`.
    pub fn arity(&self) -> usize {
        self.source.matches('*').count() + 1
    }

    /// `FormatSequence#max_digit_dollar_num`: the largest `\d+` scanned
    /// as `\d+\$`.
    pub fn max_digit_dollar_num(&self) -> Option<Num> {
        let b = self.source.as_bytes();
        let mut best: Option<Num> = None;
        let mut i = 0;
        while i < b.len() {
            if !b[i].is_ascii_digit() {
                i += 1;
                continue;
            }
            let start = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            if i < b.len() && b[i] == b'$' {
                let n = Num::from_digits(&self.source[start..i]);
                if best.as_ref().is_none_or(|m| n.cmp_num(m).is_gt()) {
                    best = Some(n);
                }
                i += 1;
            }
        }
        best
    }
}

/// `FormatString#format_sequences`: `source.scan(SEQUENCE)`.
pub fn format_sequences(source: &str) -> Vec<Sequence> {
    let s = source.as_bytes();
    let mut out = vec![];
    let mut p = 0;
    while p < s.len() {
        if s[p] == b'%'
            && let Some((end, named, percent)) = sequence_at(s, p)
        {
            out.push(Sequence {
                source: source[p..end].to_string(),
                named,
                percent,
            });
            p = end;
            continue;
        }
        p += 1;
    }
    out
}

/// A matcher state: the position reached and whether a `name` group matched.
type St = (usize, bool);

fn push_unique(v: &mut Vec<St>, st: St) {
    if !v.contains(&st) {
        v.push(st);
    }
}

/// `(?<arg_number>\d+)\$`: `\d+` is greedy and only its longest run can be
/// followed by `$`.
fn digit_dollar(s: &[u8], p: usize) -> Option<usize> {
    let mut q = p;
    while q < s.len() && s[q].is_ascii_digit() {
        q += 1;
    }
    (q > p && s.get(q) == Some(&b'$')).then_some(q + 1)
}

/// `FLAG = /[ #0+-]|#{DIGIT_DOLLAR}/`.
fn flag(s: &[u8], p: usize) -> Vec<usize> {
    let mut v = vec![];
    if matches!(s.get(p), Some(b' ' | b'#' | b'0' | b'+' | b'-')) {
        v.push(p + 1);
    }
    if let Some(e) = digit_dollar(s, p)
        && !v.contains(&e)
    {
        v.push(e);
    }
    v
}

/// `FLAG*` (greedy) from each state of `from`, in priority order.
fn flags_star(s: &[u8], from: &[St]) -> Vec<St> {
    // A state seen before has already pushed itself and everything after
    // it, so revisiting it (another way to reach it) adds nothing.
    fn go(s: &[u8], st: St, seen: &mut Vec<St>, out: &mut Vec<St>) {
        if seen.contains(&st) {
            return;
        }
        seen.push(st);
        for e in flag(s, st.0) {
            go(s, (e, st.1), seen, out);
        }
        push_unique(out, st);
    }
    let (mut seen, mut out) = (vec![], vec![]);
    for &st in from {
        go(s, st, &mut seen, &mut out);
    }
    out
}

/// `NUMBER = /\d+|#{NUMBER_ARG}|#{INTERPOLATION}/`.
fn number(s: &[u8], p: usize) -> Vec<usize> {
    let mut v = vec![];
    match s.get(p) {
        Some(c) if c.is_ascii_digit() => {
            let mut q = p;
            while q < s.len() && s[q].is_ascii_digit() {
                q += 1;
            }
            v.extend((p + 1..=q).rev());
        }
        // NUMBER_ARG = /\*#{DIGIT_DOLLAR}?/
        Some(b'*') => {
            if let Some(e) = digit_dollar(s, p + 1) {
                v.push(e);
            }
            v.push(p + 1);
        }
        // INTERPOLATION = /\#\{.*?\}/
        Some(b'#') if s.get(p + 1) == Some(&b'{') => {
            for (k, &c) in s.iter().enumerate().skip(p + 2) {
                if c == b'\n' {
                    break;
                }
                if c == b'}' {
                    v.push(k + 1);
                }
            }
        }
        _ => {}
    }
    v
}

/// `WIDTH?` from each state.
fn opt_width(s: &[u8], from: &[St]) -> Vec<St> {
    let mut out = vec![];
    for &(p, n) in from {
        for e in number(s, p) {
            push_unique(&mut out, (e, n));
        }
        push_unique(&mut out, (p, n));
    }
    out
}

/// `PRECISION = /\.(?<precision>#{NUMBER}?)/`.
fn precision(s: &[u8], p: usize) -> Vec<usize> {
    if s.get(p) != Some(&b'.') {
        return vec![];
    }
    let mut v = number(s, p + 1);
    v.push(p + 1);
    v
}

/// `PRECISION?` from each state.
fn opt_precision(s: &[u8], from: &[St]) -> Vec<St> {
    let mut out = vec![];
    for &(p, n) in from {
        for e in precision(s, p) {
            push_unique(&mut out, (e, n));
        }
        push_unique(&mut out, (p, n));
    }
    out
}

/// `\w+` (ASCII) followed by `close`.
fn word_then(s: &[u8], p: usize, close: u8) -> Option<usize> {
    let mut q = p;
    while q < s.len() && (s[q].is_ascii_alphanumeric() || s[q] == b'_') {
        q += 1;
    }
    (q > p && s.get(q) == Some(&close)).then_some(q + 1)
}

/// `NAME = /<(?<name>\w+)>/`.
fn name(s: &[u8], p: usize) -> Option<usize> {
    if s.get(p) != Some(&b'<') {
        return None;
    }
    word_then(s, p + 1, b'>')
}

/// `NAME` from each state (required).
fn req_name(s: &[u8], from: &[St]) -> Vec<St> {
    let mut out = vec![];
    for &(p, _) in from {
        if let Some(e) = name(s, p) {
            push_unique(&mut out, (e, true));
        }
    }
    out
}

/// `NAME?` from each state.
fn opt_name(s: &[u8], from: &[St]) -> Vec<St> {
    let mut out = vec![];
    for &(p, n) in from {
        if let Some(e) = name(s, p) {
            push_unique(&mut out, (e, true));
        }
        push_unique(&mut out, (p, n));
    }
    out
}

/// `TYPE = /(?<type>[bBdiouxXeEfgGaAcps])/`.
fn is_type(s: &[u8], p: usize) -> bool {
    s.get(p).is_some_and(|c| b"bBdiouxXeEfgGaAcps".contains(c))
}

/// `TEMPLATE_NAME = /(?<!\#)\{(?<name>\w+)\}/`.
fn template_name(s: &[u8], p: usize) -> Option<usize> {
    if s.get(p) != Some(&b'{') || (p > 0 && s[p - 1] == b'#') {
        return None;
    }
    word_then(s, p + 1, b'}')
}

/// `SEQUENCE` at `p` (a `%`): the match end, whether `name` is set and
/// whether it is `%%`.
fn sequence_at(s: &[u8], p: usize) -> Option<(usize, bool, bool)> {
    if s.get(p + 1) == Some(&b'%') {
        return Some((p + 2, false, true));
    }
    let typed = |states: Vec<St>| {
        states
            .into_iter()
            .find(|&(q, _)| is_type(s, q))
            .map(|(q, n)| (q + 1, n, false))
    };
    for f in flags_star(s, &[(p + 1, false)]) {
        let f = [f];
        // WIDTH? PRECISION? NAME?
        let alt1 = opt_name(s, &opt_precision(s, &opt_width(s, &f)));
        if let Some(m) = typed(alt1) {
            return Some(m);
        }
        // WIDTH? NAME PRECISION?
        let alt2 = opt_precision(s, &req_name(s, &opt_width(s, &f)));
        if let Some(m) = typed(alt2) {
            return Some(m);
        }
        // NAME (?<more_flags>FLAG*) WIDTH? PRECISION?
        let alt3 = opt_precision(s, &opt_width(s, &flags_star(s, &req_name(s, &f))));
        if let Some(m) = typed(alt3) {
            return Some(m);
        }
        // WIDTH? PRECISION? TEMPLATE_NAME
        for (q, _) in opt_precision(s, &opt_width(s, &f)) {
            if let Some(e) = template_name(s, q) {
                return Some((e, true, false));
            }
        }
    }
    None
}

/// `FormatString#valid?`: numbered, named and unnumbered sequences are not
/// mixed.
fn valid(seqs: &[Sequence]) -> bool {
    let mut kinds: Vec<u8> = vec![];
    for seq in seqs.iter().filter(|s| !s.percent) {
        let k = if seq.named {
            0
        } else if seq.max_digit_dollar_num().is_some() {
            1
        } else {
            2
        };
        if !kinds.contains(&k) {
            kinds.push(k);
        }
    }
    kinds.len() <= 1
}

/// `FormatString#max_digit_dollar_num` (`Array#max` of the sequences'):
/// `Err` with `Array#max`'s `ArgumentError` message when it compares `nil`
/// with an Integer.
fn max_digit_dollar_num(seqs: &[Sequence]) -> Result<Option<Num>, String> {
    let mut it = seqs.iter().map(Sequence::max_digit_dollar_num);
    let Some(mut max) = it.next() else {
        return Ok(None);
    };
    for v in it {
        max = match (max, v) {
            (None, None) => None,
            (Some(a), Some(b)) => Some(if b.cmp_num(&a).is_gt() { b } else { a }),
            (Some(_), None) => {
                return Err("comparison of Integer with nil failed".into());
            }
            (None, Some(b)) => {
                return Err(format!(
                    "comparison of NilClass with {} failed",
                    b.cmperr_name()
                ));
            }
        };
    }
    Ok(max)
}

// ---------------------------------------------------------------------------
// The cop
// ---------------------------------------------------------------------------

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// An expected or passed count (`:unknown` is `None`).
type Count = Option<Num>;

fn string_type(node: &Node<'_>) -> bool {
    node.as_string_node().is_some()
        || node.as_interpolated_string_node().is_some()
        || node.as_source_file_node().is_some()
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

/// The last segment's name of a constant (`loc.name`).
fn const_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    if let Some(c) = node.as_constant_read_node() {
        return Some(c.name().as_slice());
    }
    node.as_constant_path_node()
        .and_then(|c| c.name().map(|n| n.as_slice()))
}

/// Whether Parser types a string-like literal `dstr`.
fn parser_dstr(src: &[u8], node: &Node<'_>) -> bool {
    if node.as_interpolated_string_node().is_some() {
        return true;
    }
    let Some(s) = node.as_string_node() else {
        return false;
    };
    let interpolating = match s.opening_loc() {
        None => return false,
        Some(o) => {
            let o = o.as_slice();
            if o.starts_with(b"<<") || o == b"?" {
                return false;
            }
            !(o == b"'" || o.starts_with(b"%q"))
        }
    };
    let content = s.content_loc();
    let (begin, end) = (content.start() as usize, content.end() as usize);
    (begin..end).any(|i| {
        if src[i] != b'\n' || i + 1 >= end {
            return false;
        }
        if !interpolating {
            return true;
        }
        let mut j = i;
        if j > begin && src[j - 1] == b'\r' {
            j -= 1;
        }
        let backslashes = src[begin..j]
            .iter()
            .rev()
            .take_while(|b| **b == b'\\')
            .count();
        backslashes % 2 == 0
    })
}

struct Call<'c, 'pr> {
    call: &'c CallNode<'pr>,
    receiver: Option<Node<'pr>>,
    args: Vec<Node<'pr>>,
}

impl<'pr> Call<'_, 'pr> {
    fn method(&self, m: &[u8]) -> bool {
        self.call.name().as_slice() == m
    }

    fn first_arg(&self) -> Option<&Node<'pr>> {
        self.args.first()
    }
}

/// An upstream exception: its class and message.
struct Raise(&'static str, String);

impl Walker<'_, '_> {
    fn source(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.file
            .source
            .text(loc.start() as usize, loc.end() as usize)
            .into_owned()
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        let c = Call {
            receiver: call.receiver(),
            args: parser_args(call.arguments(), call.block()),
            call,
        };
        if let Err(Raise(class, message)) = self.check(&c) {
            let (line, column) = self
                .file
                .source
                .line_index()
                .line_col(c.call.location().start() as usize);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: class.into(),
                message,
            });
        }
    }

    fn check(&mut self, c: &Call<'_, '_>) -> Result<(), Raise> {
        if !(called_on_string(c) && self.method_with_format_args(c)?) {
            return Ok(());
        }
        let Some(selector) = c.call.message_loc() else {
            return Ok(());
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        let fmt_node = if sprintf(c) || format(c) {
            c.first_arg()
        } else {
            c.receiver.as_ref()
        };
        let Some(fmt_node) = fmt_node else {
            return Ok(());
        };
        if !valid(&format_sequences(&self.source(fmt_node))) {
            self.add(begin, end, MSG_INVALID.to_string());
            return Ok(());
        }
        if !self.offending_node(c)? {
            return Ok(());
        }
        let (args, fields) = self.count_matches(c)?;
        let method_name = if c.method(b"%") {
            "String#%".to_string()
        } else {
            String::from_utf8_lossy(c.call.name().as_slice()).into_owned()
        };
        let (Some(args), Some(fields)) = (args, fields) else {
            return Ok(());
        };
        let msg = format!(
            "Number of arguments ({}) to `{}` doesn't match the number of fields ({}).",
            args.0, method_name, fields.0
        );
        self.add(begin, end, msg);
        Ok(())
    }

    fn add(&mut self, begin: usize, end: usize, message: String) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            None,
        ));
    }

    fn method_with_format_args(&self, c: &Call<'_, '_>) -> Result<bool, Raise> {
        Ok(sprintf(c) || format(c) || self.percent(c)?)
    }

    fn offending_node(&self, c: &Call<'_, '_>) -> Result<bool, Raise> {
        if self.splat_args(c)? {
            return Ok(false);
        }
        let (args, fields) = self.count_matches(c)?;
        let (Some(args), Some(fields)) = (args, fields) else {
            return Ok(false);
        };
        let first = c.first_arg().expect("counted calls have arguments");
        if fields.is_zero()
            && (parser_dstr(&self.file.source.raw, first) || first.as_array_node().is_some())
        {
            return Ok(false);
        }
        Ok(fields != args)
    }

    fn splat_args(&self, c: &Call<'_, '_>) -> Result<bool, Raise> {
        if self.percent(c)? {
            return Ok(false);
        }
        Ok(c.args
            .iter()
            .skip(1)
            .any(|a| a.as_splat_node().is_some_and(|s| s.expression().is_some())))
    }

    fn heredoc(&self, c: &Call<'_, '_>) -> Result<bool, Raise> {
        let Some(first) = c.first_arg() else {
            return Err(Raise(
                "NoMethodError",
                "undefined method `source' for nil".into(),
            ));
        };
        let start = first.location().start() as usize;
        Ok(self.file.source.raw[start..].starts_with(b"<<"))
    }

    fn count_matches(&self, c: &Call<'_, '_>) -> Result<(Count, Count), Raise> {
        if (sprintf(c) || format(c)) && !self.heredoc(c)? {
            let first = c.first_arg().expect("format calls have arguments");
            Ok((
                Some(Num::from_usize(c.args.len() - 1)),
                self.expected_fields_count(first)?,
            ))
        } else if self.percent(c)? && c.first_arg().is_some_and(|a| a.as_array_node().is_some()) {
            let arr = c.first_arg().and_then(|a| a.as_array_node()).unwrap();
            let recv = c.receiver.as_ref().expect("percent on a string");
            Ok((
                Some(Num::from_usize(arr.elements().len())),
                self.expected_fields_count(recv)?,
            ))
        } else {
            Ok((None, None))
        }
    }

    fn expected_fields_count(&self, node: &Node<'_>) -> Result<Count, Raise> {
        if !string_type(node) {
            return Ok(None);
        }
        let seqs = format_sequences(&self.source(node));
        if seqs.iter().any(|s| s.named) {
            return Ok(Some(Num::from_usize(1)));
        }
        let max = max_digit_dollar_num(&seqs).map_err(|m| Raise("ArgumentError", m))?;
        if let Some(m) = max
            && !m.is_zero()
        {
            return Ok(Some(m));
        }
        let sum: usize = seqs
            .iter()
            .filter(|s| !s.percent)
            .map(Sequence::arity)
            .sum();
        Ok(Some(Num::from_usize(sum)))
    }

    fn percent(&self, c: &Call<'_, '_>) -> Result<bool, Raise> {
        if !c.method(b"%") {
            return Ok(false);
        }
        let recv_str = c.receiver.as_ref().is_some_and(string_type);
        let percent = recv_str || first_arg_array(c)?;
        if percent && recv_str && self.heredoc(c)? {
            return Ok(false);
        }
        Ok(percent)
    }
}

/// `node.first_argument.array_type?` (raising on a missing argument).
fn first_arg_array(c: &Call<'_, '_>) -> Result<bool, Raise> {
    match c.first_arg() {
        Some(a) => Ok(a.as_array_node().is_some()),
        None => Err(Raise(
            "NoMethodError",
            "undefined method `array_type?' for nil".into(),
        )),
    }
}

/// `{(send {nil? const_type?} _ {str dstr} ...) (send {str dstr} ...)}`.
fn called_on_string(c: &Call<'_, '_>) -> bool {
    match &c.receiver {
        None => c.first_arg().is_some_and(string_type),
        Some(r) if is_const(r) => c.first_arg().is_some_and(string_type),
        Some(r) => string_type(r),
    }
}

/// `format_method?(name, node)`.
fn format_method(name: &[u8], c: &Call<'_, '_>) -> bool {
    if let Some(r) = &c.receiver
        && is_const(r)
        && const_name(r) != Some(b"Kernel")
    {
        return false;
    }
    if !c.method(name) {
        return false;
    }
    c.args.len() > 1 && c.first_arg().is_some_and(string_type)
}

fn format(c: &Call<'_, '_>) -> bool {
    format_method(b"format", c)
}

fn sprintf(c: &Call<'_, '_>) -> bool {
    format_method(b"sprintf", c)
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation()
            && matches!(node.name().as_slice(), b"format" | b"sprintf" | b"%")
        {
            self.on_send(node);
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seqs(s: &str) -> Vec<(String, bool, bool)> {
        format_sequences(s)
            .into_iter()
            .map(|q| (q.source, q.named, q.percent))
            .collect()
    }

    #[test]
    fn sequences() {
        assert_eq!(
            seqs("'%s %-5.2f %%'"),
            vec![
                ("%s".into(), false, false),
                ("%-5.2f".into(), false, false),
                ("%%".into(), false, true)
            ]
        );
        assert_eq!(
            seqs("%<a>s %{b}"),
            vec![("%<a>s".into(), true, false), ("%{b}".into(), true, false)]
        );
        assert_eq!(seqs("%#{x}s"), vec![("%#{x}s".into(), false, false)]);
        assert_eq!(seqs("%1$*2$d"), vec![("%1$*2$d".into(), false, false)]);
        assert_eq!(seqs("%#{a}"), vec![]);
    }
}
