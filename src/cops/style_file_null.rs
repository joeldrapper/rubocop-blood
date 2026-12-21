//! `Style/FileNull`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `str` node: in
//! `on_new_investigation` it notes whether any `str` below the root has the
//! value `/dev/null` (case-insensitively); `on_str` then reports a non-empty,
//! validly encoded `str` whose value matches `\A(/dev/null|NUL:?)\z`i, except
//! `NUL` when the file has no `/dev/null`, and except a `str` whose parent is
//! an `array`, a `pair` or a `dstr`. The correction replaces the `str` with
//! `File::NULL`.
//!
//! Parser `str` nodes as Prism spells them:
//!
//! * A one-line `StringNode` (quotes included in its range; value = Prism's
//!   unescaped). Its Parser parent is an `array` when Prism's parent is an
//!   `ArrayNode` (literal, implicit `a = 1, 'x'`, `%w`/`%W`) or a
//!   `RescueNode`'s exception list (`rescue 'a', 'b'` is `(resbody (array
//!   ...))`), a `pair` when it is an `AssocNode` key or value (hash patterns
//!   too).
//! * A literal spanning several physical lines is a `dstr` (`dsym` for a
//!   symbol, still a `regexp`/`xstr`) with one `str` per line, each ending
//!   after its newline; a `\`-newline does not end a line in an
//!   interpolating literal, and a trailing empty line is no `str`. Only the
//!   last line can equal one of the matched values.
//! * The text parts of an interpolated string / symbol / regexp / xstr are
//!   `str` children of the `dstr` / `dsym` / `regexp` / `xstr`, split the
//!   same way. A regexp's (`/nul/`) and an xstr's (`` `nul` ``) text is a
//!   `str` child even without interpolation, with the content's range, and
//!   is reported (upstream does not exclude those parents), as is the text
//!   of a `dsym` (`:"nul#{x}"`, `%I[nul#{x}]`, a multi-line `:"a\nnul"`).
//! * `?x` is a one-character `str`; `__FILE__` is a `str` whose value is the
//!   file's path.

use super::nodes::{Id, NodeIndex};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArrayNode, Location, Node, SourceFileNode, StringNode, SymbolNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Style/FileNull";

pub const COP: super::Cop = super::Cop {
    native: Some(&FileNull),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest --only), -a/-A with native_autocorrect true (corpus + spec mini corpus), fixtures for SafeAutoCorrect true/false, TargetRubyVersion 2.6/3.4, csend, ::File, %q/%Q/%w/%W/%i/%I, heredocs, dstr/dsym/regexp/xstr text, escapes, hash/array/rescue/pattern parents, `_1`/`it`, directives, CRLF, `# encoding: binary`/euc-jp, invalid-escape strings, root-only str, __FILE__",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FileNull;

struct Configured {
    /// `safe_autocorrect?` (`Offense#correction_safe`).
    safe: bool,
}

impl super::NativeCop for FileNull {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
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
        let path = file.path.to_string_lossy().into_owned().into_bytes();
        let strs = collect(&file.source.raw, file.nodes(), &path);
        let contains_dev_null = strs.iter().any(|s| {
            s.value
                .as_deref()
                .is_some_and(|v| v.eq_ignore_ascii_case(b"/dev/null"))
        });
        let mut seen = HashSet::new();
        let mut out = vec![];
        for s in strs {
            if s.acceptable {
                continue;
            }
            let Some(value) = s.value else { continue };
            if value.eq_ignore_ascii_case(b"nul") && !contains_dev_null {
                continue;
            }
            if !is_null_device(&value) || !seen.insert((s.begin, s.end)) {
                continue;
            }
            let message = format!(
                "Use `File::NULL` instead of `{}`.",
                String::from_utf8_lossy(&value)
            );
            let mut o = super::util::offense(
                COP_NAME,
                Severity::Convention,
                message,
                s.begin,
                s.end,
                Some(vec![Edit {
                    begin: s.begin,
                    end: s.end,
                    replacement: b"File::NULL".to_vec(),
                    replacement_json: None,
                }]),
            );
            o.correction_safe = self.safe;
            out.push(o);
        }
        out
    }
}

/// `REGEXP = %r{\A(/dev/null|NUL:?)\z}i`. Only ASCII can match: no
/// non-ASCII character case-folds to one of these letters.
fn is_null_device(v: &[u8]) -> bool {
    v.eq_ignore_ascii_case(b"/dev/null")
        || v.eq_ignore_ascii_case(b"nul")
        || v.eq_ignore_ascii_case(b"nul:")
}

/// One Parser `str`.
struct Str {
    begin: usize,
    end: usize,
    /// Its value, when it could be one of the matched ones (`None` when it
    /// cannot: the only use of a value is comparing it with those).
    value: Option<Vec<u8>>,
    /// Its parent is an `array`, `pair` or `dstr` (or it is the root, which
    /// no `str` both reported and needed for the `/dev/null` check is).
    acceptable: bool,
}

/// How a literal's text unescapes (for a line of a multi-line literal,
/// whose value Prism does not give separately).
#[derive(Clone, Copy)]
enum Kind {
    /// `'...'`, `%q`, `%w`, `%i`, `%s`, `<<~'EOS'`: only `\\` and an
    /// escaped delimiter.
    Single { open: u8, close: u8 },
    /// `"..."`, `%Q`, `%W`, `%I`, `:"..."`, backticks, `<<~EOS`.
    Double,
    /// `/.../`, `%r`: only an escaped delimiter (backslashes stay).
    Regexp { open: u8, close: u8 },
}

impl Kind {
    fn interpolating(self) -> bool {
        !matches!(self, Kind::Single { .. })
    }
}

fn kind_of(opening: &[u8], closing: Option<&[u8]>) -> Kind {
    let open = opening.last().copied().unwrap_or(0);
    let close = closing.and_then(|c| c.first().copied()).unwrap_or(0);
    if opening.starts_with(b"<<") {
        return if opening.contains(&b'\'') {
            Kind::Single { open: 0, close: 0 }
        } else {
            Kind::Double
        };
    }
    if opening.starts_with(b"/") || opening.starts_with(b"%r") {
        return Kind::Regexp { open, close };
    }
    if opening.starts_with(b"'")
        || opening.starts_with(b":'")
        || opening.starts_with(b"%q")
        || opening.starts_with(b"%w")
        || opening.starts_with(b"%i")
        || opening.starts_with(b"%s")
    {
        return Kind::Single { open, close };
    }
    Kind::Double
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Parser's `str` ranges for literal text `begin..end`: one per physical
/// line, each ending after its newline (an empty last line is no `str`).
/// An escaped newline does not end a line in an interpolating literal.
fn split_lines(src: &[u8], begin: usize, end: usize, interp: bool) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut start = begin;
    for j in begin..end {
        if src[j] != b'\n' {
            continue;
        }
        if interp {
            let mut k = j;
            if k > begin && src[k - 1] == b'\r' {
                k -= 1;
            }
            let backslashes = src[begin..k]
                .iter()
                .rev()
                .take_while(|&&b| b == b'\\')
                .count();
            if backslashes % 2 == 1 {
                continue;
            }
        }
        out.push((start, j + 1));
        start = j + 1;
    }
    if start < end {
        out.push((start, end));
    }
    out
}

/// The value of one line of literal text (no unescaped newline in it), as
/// far as comparing it with the matched values goes: `None` for an escape
/// that cannot yield one of their characters (`\c`, `\C-`, `\M-`).
fn unescape(s: &[u8], kind: Kind) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let c = s[i];
        if c != b'\\' || i + 1 >= s.len() {
            out.push(c);
            i += 1;
            continue;
        }
        let n = s[i + 1];
        if !matches!(kind, Kind::Single { .. }) && n == b'\r' && s.get(i + 2) == Some(&b'\n') {
            // A `\`-CRLF line continuation.
            i += 3;
            continue;
        }
        match kind {
            Kind::Single { open, close } => {
                if n == b'\\' || (n != 0 && (n == open || n == close)) {
                    out.push(n);
                } else {
                    out.extend_from_slice(&[c, n]);
                }
                i += 2;
            }
            Kind::Regexp { open, close } => {
                if n == b'\n' {
                    // A line continuation.
                } else if n == close && !matches!(n, b')' | b']' | b'}' | b'>')
                    || n == open && n != close && !matches!(n, b'(' | b'[' | b'{' | b'<')
                {
                    out.push(n);
                } else {
                    out.extend_from_slice(&[c, n]);
                }
                i += 2;
            }
            Kind::Double => {
                i += 2;
                match n {
                    b'n' => out.push(b'\n'),
                    b't' => out.push(b'\t'),
                    b'r' => out.push(b'\r'),
                    b's' => out.push(b' '),
                    b'a' => out.push(7),
                    b'b' => out.push(8),
                    b'e' => out.push(27),
                    b'f' => out.push(12),
                    b'v' => out.push(11),
                    b'\n' => {}
                    b'0'..=b'7' => {
                        let mut v = u32::from(n - b'0');
                        let mut k = 0;
                        while k < 2 && i < s.len() && (b'0'..=b'7').contains(&s[i]) {
                            v = v * 8 + u32::from(s[i] - b'0');
                            i += 1;
                            k += 1;
                        }
                        out.push((v & 0xff) as u8);
                    }
                    b'x' => {
                        let mut v = 0u32;
                        let mut k = 0;
                        while k < 2 && i < s.len() && s[i].is_ascii_hexdigit() {
                            v = v * 16 + (s[i] as char).to_digit(16)?;
                            i += 1;
                            k += 1;
                        }
                        if k == 0 {
                            return None;
                        }
                        out.push(v as u8);
                    }
                    b'u' => {
                        let (digits, braced) = if s.get(i) == Some(&b'{') {
                            let close = s[i..].iter().position(|&b| b == b'}')?;
                            let inner = &s[i + 1..i + close];
                            i += close + 1;
                            (inner.to_vec(), true)
                        } else {
                            let d: Vec<u8> = s[i..]
                                .iter()
                                .take(4)
                                .take_while(|b| b.is_ascii_hexdigit())
                                .copied()
                                .collect();
                            i += d.len();
                            (d, false)
                        };
                        let text = std::str::from_utf8(&digits).ok()?.trim();
                        if text.is_empty() || (!braced && text.contains(char::is_whitespace)) {
                            return None;
                        }
                        // `\u{6e 75 6c 6c}` holds several codepoints.
                        for cp in text.split_ascii_whitespace() {
                            let ch = char::from_u32(u32::from_str_radix(cp, 16).ok()?)?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                    }
                    b'c' | b'C' | b'M' => return None,
                    other => out.push(other),
                }
            }
        }
    }
    Some(out)
}

/// Every Parser `str` of the file (below the root), with its value and
/// whether its parent excuses it.
fn collect(src: &[u8], nodes: &NodeIndex<'_>, path: &[u8]) -> Vec<Str> {
    let mut c = Collector {
        src,
        path,
        strs: vec![],
    };
    let mut plan: HashMap<Id, Part> = HashMap::new();
    for (id, node) in nodes.iter() {
        match node {
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                match plan.remove(&id) {
                    Some(Part::Run(run, kind, acceptable, words)) => {
                        c.flush(&run, kind, acceptable, words)
                    }
                    Some(Part::InRun) => {}
                    Some(Part::String(acceptable)) => c.string(&s, acceptable, None),
                    // `rescue 'a', 'b'` is `(resbody (array ...))`.
                    None => match nodes.parent_node(id) {
                        Some(Node::ArrayNode { .. }) => {
                            let words =
                                words_of(&nodes.parent_node(id).unwrap().as_array_node().unwrap());
                            c.string(&s, true, words)
                        }
                        Some(Node::RescueNode { .. } | Node::AssocNode { .. }) => {
                            c.string(&s, true, None)
                        }
                        _ => c.string(&s, false, None),
                    },
                }
            }
            Node::SourceFileNode { .. } => {
                let acceptable = matches!(
                    nodes.parent_node(id),
                    Some(Node::ArrayNode { .. } | Node::AssocNode { .. })
                );
                c.source_file(&node.as_source_file_node().unwrap(), acceptable);
            }
            Node::InterpolatedStringNode { .. } => {
                let node = node.as_interpolated_string_node().unwrap();
                let words = node.opening_loc().is_none();
                let kind = opening_kind(node.opening_loc(), node.closing_loc());
                Collector::parts(nodes, id, kind, true, words, &mut plan);
            }
            Node::SymbolNode { .. } => c.symbol(&node.as_symbol_node().unwrap()),
            Node::InterpolatedSymbolNode { .. } => {
                let node = node.as_interpolated_symbol_node().unwrap();
                let words = node.opening_loc().is_none();
                let kind = opening_kind(node.opening_loc(), node.closing_loc());
                Collector::parts(nodes, id, kind, false, words, &mut plan);
            }
            Node::RegularExpressionNode { .. } => {
                let node = node.as_regular_expression_node().unwrap();
                let kind = kind_of(
                    node.opening_loc().as_slice(),
                    Some(node.closing_loc().as_slice()),
                );
                c.content(&node.content_loc(), node.unescaped(), kind);
            }
            Node::MatchLastLineNode { .. } => {
                let node = node.as_match_last_line_node().unwrap();
                let kind = kind_of(
                    node.opening_loc().as_slice(),
                    Some(node.closing_loc().as_slice()),
                );
                c.content(&node.content_loc(), node.unescaped(), kind);
            }
            Node::InterpolatedRegularExpressionNode { .. } => {
                let node = node.as_interpolated_regular_expression_node().unwrap();
                let kind = kind_of(
                    node.opening_loc().as_slice(),
                    Some(node.closing_loc().as_slice()),
                );
                Collector::parts(nodes, id, kind, false, false, &mut plan);
            }
            Node::InterpolatedMatchLastLineNode { .. } => {
                let node = node.as_interpolated_match_last_line_node().unwrap();
                let kind = kind_of(
                    node.opening_loc().as_slice(),
                    Some(node.closing_loc().as_slice()),
                );
                Collector::parts(nodes, id, kind, false, false, &mut plan);
            }
            Node::XStringNode { .. } => {
                let node = node.as_x_string_node().unwrap();
                c.content(&node.content_loc(), node.unescaped(), Kind::Double);
            }
            Node::InterpolatedXStringNode { .. } => {
                Collector::parts(nodes, id, Kind::Double, false, false, &mut plan);
            }
            _ => {}
        }
    }
    c.strs
}

struct Collector<'a> {
    src: &'a [u8],
    path: &'a [u8],
    strs: Vec<Str>,
}

impl Collector<'_> {
    /// A `StringNode` with its own Parser node: a `str` (one line) or a
    /// `dstr` of line `str`s, whose parent is excused when `acceptable`.
    fn string(&mut self, node: &StringNode<'_>, acceptable: bool, words: Option<Kind>) {
        let loc = node.location();
        let kind = match node.opening_loc() {
            Some(o) => {
                let o = o.as_slice();
                if o.starts_with(b"?") {
                    // `?x`: one character.
                    return;
                }
                kind_of(o, node.closing_loc().map(|c| c.as_slice()))
            }
            None => words.unwrap_or(Kind::Double),
        };
        let (cb, ce) = range(&node.content_loc());
        let segs = split_lines(self.src, cb, ce, kind.interpolating());
        if segs.len() <= 1 || words.is_some() {
            let (b, e) = range(&loc);
            self.strs.push(Str {
                begin: b,
                end: e,
                value: Some(node.unescaped().to_vec()),
                acceptable,
            });
            return;
        }
        // A `dstr` of line `str`s.
        self.lines(&segs, kind, true, &[]);
    }

    /// Line `str`s of a `dstr`/`dsym`/`regexp`/`xstr`; only the last line
    /// can match. A line that is exactly one Prism text part has its value.
    fn lines(
        &mut self,
        segs: &[(usize, usize)],
        kind: Kind,
        acceptable: bool,
        parts: &[(usize, usize, Vec<u8>)],
    ) {
        for &(b, e) in segs {
            let value = match parts.iter().find(|p| (p.0, p.1) == (b, e)) {
                Some(p) => Some(p.2.clone()),
                // A line ending in an unescaped newline keeps it in its
                // value (and cannot match); a `\`-newline continuation at
                // the end of the last line is no newline.
                None => unescape(&self.src[b..e], kind),
            };
            self.strs.push(Str {
                begin: b,
                end: e,
                value,
                acceptable,
            });
        }
    }

    /// The parts of an interpolated literal (the children of node `id`):
    /// adjacent text parts are merged and split at Parser's line boundaries
    /// (not in a `%W`/`%I` word). Planned here and done when the walk
    /// reaches each part, where the old walk's recursion did them.
    fn parts(
        nodes: &NodeIndex<'_>,
        id: Id,
        kind: Kind,
        acceptable: bool,
        words: bool,
        plan: &mut HashMap<Id, Part>,
    ) {
        let mut run: Vec<(usize, usize, Vec<u8>)> = vec![];
        let mut head = 0;
        let end = nodes.subtree(id).end;
        let mut child = id + 1;
        while child < end {
            let part = nodes.node(child);
            if let Some(s) = part.as_string_node()
                && s.opening_loc().is_none()
            {
                let (b, e) = range(&s.location());
                if run.last().is_some_and(|r| r.1 != b) {
                    let run = std::mem::take(&mut run);
                    plan.insert(head, Part::Run(run, kind, acceptable, words));
                }
                if run.is_empty() {
                    head = child;
                } else {
                    plan.insert(child, Part::InRun);
                }
                run.push((b, e, s.unescaped().to_vec()));
            } else {
                if !run.is_empty() {
                    let run = std::mem::take(&mut run);
                    plan.insert(head, Part::Run(run, kind, acceptable, words));
                }
                if part.as_string_node().is_some() {
                    plan.insert(child, Part::String(acceptable));
                }
            }
            child = nodes.subtree(child).end;
        }
        if !run.is_empty() {
            plan.insert(head, Part::Run(run, kind, acceptable, words));
        }
    }

    fn flush(
        &mut self,
        run: &[(usize, usize, Vec<u8>)],
        kind: Kind,
        acceptable: bool,
        words: bool,
    ) {
        let (b, e) = (run[0].0, run[run.len() - 1].1);
        let segs = if words {
            vec![(b, e)]
        } else {
            split_lines(self.src, b, e, kind.interpolating())
        };
        if segs.len() == 1 && segs[0] == (b, e) {
            let value = run.iter().flat_map(|p| p.2.iter().copied()).collect();
            self.strs.push(Str {
                begin: b,
                end: e,
                value: Some(value),
                acceptable,
            });
            return;
        }
        self.lines(&segs, kind, acceptable, run);
    }

    /// The text of a non-interpolated regexp or xstr: `str` children of the
    /// `regexp`/`xstr`, with the content's range.
    fn content(&mut self, content: &Location<'_>, unescaped: &[u8], kind: Kind) {
        let (cb, ce) = range(content);
        let segs = split_lines(self.src, cb, ce, kind.interpolating());
        self.lines(&segs, kind, false, &[(cb, ce, unescaped.to_vec())]);
    }
}

fn opening_kind(opening: Option<Location<'_>>, closing: Option<Location<'_>>) -> Kind {
    match opening {
        Some(o) => kind_of(o.as_slice(), closing.as_ref().map(|c| c.as_slice())),
        None => Kind::Double,
    }
}

/// What the old walk's `parts` did with a part of an interpolated literal.
enum Part {
    /// The first text part of a run of adjacent ones: the run, flushed here.
    Run(Vec<(usize, usize, Vec<u8>)>, Kind, bool, bool),
    /// A later text part of a run (flushed with its first).
    InRun,
    /// A literal of its own in a concatenation (`'a' 'b'`), with whether
    /// its parent excuses it.
    String(bool),
}

/// The `%w`/`%i`/`%W`/`%I` kind of an array's elements.
fn words_of(node: &ArrayNode<'_>) -> Option<Kind> {
    node.opening_loc().and_then(|o| {
        let o = o.as_slice();
        match o.get(..2) {
            Some(b"%w") | Some(b"%i") => Some(Kind::Single {
                open: o[2],
                close: node.closing_loc().map_or(0, |c| c.as_slice()[0]),
            }),
            Some(b"%W") | Some(b"%I") => Some(Kind::Double),
            _ => None,
        }
    })
}

impl Collector<'_> {
    fn source_file(&mut self, node: &SourceFileNode<'_>, acceptable: bool) {
        let (b, e) = range(&node.location());
        self.strs.push(Str {
            begin: b,
            end: e,
            value: Some(self.path.to_vec()),
            acceptable,
        });
    }

    fn symbol(&mut self, node: &SymbolNode<'_>) {
        let Some(opening) = node.opening_loc() else {
            return;
        };
        let content = node.content_loc();
        let kind = kind_of(opening.as_slice(), node.closing_loc().map(|c| c.as_slice()));
        let (cb, ce) = range(&content);
        let segs = split_lines(self.src, cb, ce, kind.interpolating());
        if segs.len() > 1 {
            // A `dsym` of line `str`s.
            self.lines(&segs, kind, false, &[]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn values(src: &str) -> Vec<(String, Option<String>, bool)> {
        let result = ruby_prism::parse(src.as_bytes());
        collect(src.as_bytes(), &NodeIndex::build(&result.node()), b"/x.rb")
            .into_iter()
            .map(|s| {
                (
                    src[s.begin..s.end].to_string(),
                    s.value.map(|v| String::from_utf8_lossy(&v).into_owned()),
                    s.acceptable,
                )
            })
            .collect()
    }

    #[test]
    fn multi_line_string_is_dstr_of_lines() {
        let v = values("x = \"a\n\\x2fdev/null\"\n");
        assert_eq!(v.len(), 2);
        assert_eq!(v[1].1.as_deref(), Some("/dev/null"));
        assert!(v[1].2);
    }

    #[test]
    fn regexp_text_is_reported() {
        let v = values("/a\\/b/\n");
        assert_eq!(v, vec![("a\\/b".into(), Some("a/b".into()), false)]);
    }

    #[test]
    fn rescue_list_is_array() {
        let v = values("begin; rescue 'nul'; end\n");
        assert!(v[0].2);
    }

    #[test]
    fn unescape_double() {
        assert_eq!(
            unescape(b"\\u002fdev\\/nu\\154l", Kind::Double).unwrap(),
            b"/dev/null"
        );
        assert_eq!(unescape(b"\\cA", Kind::Double), None);
        assert_eq!(
            unescape(b"/dev/null\\\n", Kind::Double).unwrap(),
            b"/dev/null"
        );
        assert_eq!(
            unescape(b"/dev/null\\\r\n", Kind::Double).unwrap(),
            b"/dev/null"
        );
        assert_eq!(
            unescape(
                b"/dev/null\\\n",
                Kind::Single {
                    open: 39,
                    close: 39
                }
            )
            .unwrap(),
            b"/dev/null\\\n"
        );
    }
}
