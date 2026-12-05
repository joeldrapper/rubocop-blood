//! `Style/PercentLiteralDelimiters`, matched directly on Prism's AST.
//!
//! [`percent_literal`] (the `PercentLiteral` mixin, below, for
//! `Style/PercentQLiterals` too) maps each Prism literal to the Parser node
//! upstream (rubocop 1.92.3) inspects. What else depends on the Parser AST
//! is `contains_delimiter?`, which looks at the node's children:
//!
//! * a `str` or `sym` has its *value* as its only child, so escapes count
//!   as what they denote (`%(\x5b)` contains `[`);
//! * a `dstr`, `regexp` or `xstr` has `str` children whose *source* counts
//!   (`#{}` and `#@var` parts do not); this includes a `%()` string split
//!   into lines, so `%(\x5b` + newline + `)` does not contain `[`;
//! * an `array`'s `str`/`sym` elements count by source, its `dstr`/`dsym`
//!   (interpolated) elements not at all.
//!
//! A `dsym` (`%s()` split into lines, or empty) is never inspected: the cop
//! has no `on_dsym`.
//!
//! The correction replaces `loc.begin` and `loc.end`, nothing else.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use percent_literal::{Kind, PercentLiteral, percent_literal};
use ruby_prism::{Node, NodeList, Visit};
use std::borrow::Cow;
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/PercentLiteralDelimiters";

/// `PreferredDelimiters::PERCENT_LITERAL_TYPES`.
const TYPES: [&str; 10] = ["%", "%i", "%I", "%q", "%Q", "%r", "%s", "%w", "%W", "%x"];

/// The resolved `PreferredDelimiters`, as `PreferredDelimiters#delimiters`
/// gives them (`chars` of the configured string), per type in [`TYPES`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    delimiters: Vec<Vec<u8>>,
}

impl Config {
    /// `PreferredDelimiters#preferred_delimiters` on the cop's own section
    /// (`config.for_cop`, not merged with the department).
    ///
    /// `Err` where upstream raises once it meets a literal (an invalid key,
    /// a type with no delimiters, a non-string value; a string of under two
    /// characters makes the message or the correction use `nil`), and for
    /// non-ASCII delimiters, which make upstream's regexp match raise on
    /// binary sources (never valid Ruby delimiters anyway).
    pub fn from_value(v: Option<&Value>) -> Result<Config, String> {
        let Some(Value::Hash(h)) = v else {
            return Err("PreferredDelimiters is not a hash".into());
        };
        for key in h.keys() {
            match key {
                Value::Str(k) if k == "default" || TYPES.contains(&k.as_str()) => {}
                _ => return Err(format!("Invalid preferred delimiter config key: {key:?}")),
            }
        }
        let get = |k: &str| h.get(&Value::Str(k.to_string()));
        let default = get("default");
        let mut delimiters = vec![];
        for ty in TYPES {
            let v = match default {
                // `config[type] || config['default']`
                Some(d) => match get(ty) {
                    Some(v) if v.truthy() => v,
                    _ => d,
                },
                None => get(ty).unwrap_or(&Value::Nil),
            };
            let Value::Str(s) = v else {
                return Err(format!("PreferredDelimiters for {ty} is not a string"));
            };
            if !s.is_ascii() || s.len() < 2 {
                return Err(format!("unsupported PreferredDelimiters {s:?} for {ty}"));
            }
            delimiters.push(s.as_bytes().to_vec());
        }
        Ok(Config { delimiters })
    }

    /// `preferred_delimiters_for(type)`.
    fn for_type(&self, ty: &[u8]) -> &[u8] {
        let i = TYPES
            .iter()
            .position(|t| t.as_bytes() == ty)
            .expect("percent literal type");
        &self.delimiters[i]
    }
}

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PercentLiteralDelimiters),
    notes: "verified 2026-12-05: 0 diffs on spec corpus, 5 repos x src/default config, full spec suite; -a/-A 0 diffs on repos and mini corpus; 17 config stress variants (Ruby 2.7/3.4, parser_prism, CRLF, Shift_JIS, binary, Latin-1) incl. bridge fallbacks; non-ASCII or under-two-character delimiters, invalid keys or missing types go to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct PercentLiteralDelimiters;

impl super::NativeCop for PercentLiteralDelimiters {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let own = config.for_cop_owned(COP_NAME);
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Config::from_value(
            own.get("PreferredDelimiters"),
        )?))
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
        cfg,
        offenses: vec![],
        seen: HashSet::new(),
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    offenses: Vec<Offense>,
    /// RuboCop drops a second offense at an already reported range.
    seen: HashSet<(usize, usize)>,
}

/// `matchpairs(begin_delimiter)`.
fn matchpairs(open: u8) -> Vec<u8> {
    match open {
        b'(' => b"()".to_vec(),
        b'[' => b"[]".to_vec(),
        b'{' => b"{}".to_vec(),
        b'<' => b"<>".to_vec(),
        c => vec![c],
    }
}

impl Checker<'_> {
    fn src(&self) -> &[u8] {
        &self.source.raw
    }

    /// `Range#source` of a byte range: UTF-8, CRLF as LF.
    fn text(&self, begin: usize, end: usize) -> Cow<'_, str> {
        self.source.text(begin, end)
    }

    /// A `str`/`sym` value, as searched by `contains_delimiter?`. Parser's
    /// value is UTF-8 (the buffer is re-encoded); Prism's is in the file's
    /// encoding. The two agree byte for byte on ASCII except in multi-byte
    /// encodings, where a trailing byte can be ASCII (Shift_JIS `ー` is
    /// `81 5B`): there the literal's decoded source is parsed again, as
    /// Parser lexes it.
    fn value(&self, unescaped: &[u8], expression: (usize, usize)) -> Vec<u8> {
        let enc = self.source.encoding().name;
        if matches!(enc, "UTF-8" | "ASCII-8BIT" | "US-ASCII") || unescaped.is_ascii() {
            return unescaped.to_vec();
        }
        let text = self.text_bytes(expression.0, expression.1);
        let result = ruby_prism::parse(&text);
        let first = result
            .node()
            .as_program_node()
            .and_then(|p| p.statements().body().iter().next());
        match first {
            Some(n) if n.as_string_node().is_some() => {
                n.as_string_node().unwrap().unescaped().to_vec()
            }
            Some(n) if n.as_symbol_node().is_some() => {
                n.as_symbol_node().unwrap().unescaped().to_vec()
            }
            _ => text.clone(),
        }
    }

    fn text_bytes(&self, begin: usize, end: usize) -> Vec<u8> {
        self.text(begin, end).into_owned().into_bytes()
    }

    fn node_text(&self, n: &Node<'_>) -> Vec<u8> {
        let loc = n.location();
        self.text_bytes(loc.start() as usize, loc.end() as usize)
    }

    /// The `str` parts of an interpolated node, by source.
    fn str_parts(&self, list: NodeList<'_>) -> Vec<Vec<u8>> {
        list.iter()
            .filter(|p| p.as_string_node().is_some())
            .map(|p| self.node_text(&p))
            .collect()
    }

    /// `node.children.filter_map { |n| string_source(n) }` (as byte strings).
    fn string_sources(&self, node: &Node<'_>, kind: Kind) -> Vec<Vec<u8>> {
        let range = |l: ruby_prism::Location<'_>| (l.start() as usize, l.end() as usize);
        match kind {
            Kind::Str => {
                let s = node.as_string_node().expect("str");
                vec![self.value(s.unescaped(), range(s.location()))]
            }
            Kind::Sym => {
                let s = node.as_symbol_node().expect("sym");
                vec![self.value(s.unescaped(), range(s.location()))]
            }
            Kind::Array => {
                let a = node.as_array_node().expect("array");
                a.elements()
                    .iter()
                    .filter(|e| e.as_string_node().is_some() || e.as_symbol_node().is_some())
                    .map(|e| self.node_text(&e))
                    .collect()
            }
            Kind::Dstr | Kind::Regexp | Kind::Xstr => {
                if let Some(n) = node.as_interpolated_string_node() {
                    return self.str_parts(n.parts());
                }
                if let Some(n) = node.as_interpolated_regular_expression_node() {
                    return self.str_parts(n.parts());
                }
                if let Some(n) = node.as_interpolated_match_last_line_node() {
                    return self.str_parts(n.parts());
                }
                if let Some(n) = node.as_interpolated_x_string_node() {
                    return self.str_parts(n.parts());
                }
                let (b, e) = if let Some(n) = node.as_string_node() {
                    // A childless dstr: `%()`, `%(\` + newline + `)`.
                    if n.unescaped().is_empty() {
                        return vec![];
                    }
                    range(n.content_loc())
                } else if let Some(n) = node.as_regular_expression_node() {
                    range(n.content_loc())
                } else if let Some(n) = node.as_match_last_line_node() {
                    range(n.content_loc())
                } else if let Some(n) = node.as_x_string_node() {
                    range(n.content_loc())
                } else {
                    return vec![];
                };
                // One `str` per line; a delimiter is one character, so the
                // content contains it iff one of its lines does.
                vec![self.text_bytes(b, e)]
            }
            Kind::Dsym => vec![],
        }
    }

    /// `contains_delimiter?(node, delimiters)`.
    fn contains_delimiter(&self, node: &Node<'_>, kind: Kind, delimiters: &[u8]) -> bool {
        self.string_sources(node, kind)
            .iter()
            .any(|s| s.iter().any(|b| delimiters.contains(b)))
    }

    /// `contains_escaped_delimiter?`: `body.scan(/\\./m)` finds an escape of
    /// one of `delimiters`.
    fn contains_escaped_delimiter(&self, lit: &PercentLiteral, delimiters: &[u8]) -> bool {
        let body = self.text(lit.begin.end, lit.end.start);
        let mut chars = body.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some(e) if e.is_ascii() && delimiters.contains(&(e as u8)) => return true,
                    _ => {}
                }
            }
        }
        false
    }

    fn on_percent_literal(&mut self, node: &Node<'_>) {
        let Some(lit) = percent_literal(node, self.src()) else {
            return;
        };
        if lit.kind == Kind::Dsym {
            return;
        }
        let ty = lit.percent_type(self.src()).to_vec();
        let preferred = self.cfg.for_type(&ty);
        let open = lit.opening_delimiter(self.src());
        // uses_preferred_delimiter?
        if preferred[0] == open {
            return;
        }
        // contains_preferred_delimiter?
        if self.contains_delimiter(node, lit.kind, preferred) {
            return;
        }
        // include_same_character_as_used_for_delimiter?
        let used = matchpairs(open);
        let same = match ty.as_slice() {
            b"%w" | b"%i" => self.contains_delimiter(node, lit.kind, &used),
            b"%q" | b"%s" | b"%r" => self.contains_escaped_delimiter(&lit, &used),
            _ => false,
        };
        if same {
            return;
        }
        let (o, c) = (preferred[0], preferred[1]);
        let ty_s = String::from_utf8_lossy(&ty);
        let message = format!(
            "`{ty_s}`-literals should be delimited by `{}` and `{}`.",
            o as char, c as char
        );
        let mut opening = ty.clone();
        opening.push(o);
        let edits = vec![
            Edit {
                begin: lit.begin.start,
                end: lit.begin.end,
                replacement: opening,
                replacement_json: None,
            },
            Edit {
                begin: lit.end.start,
                end: lit.end.end,
                replacement: vec![c],
                replacement_json: None,
            },
        ];
        let (begin, end) = (lit.expression.start, lit.expression.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        self.on_percent_literal(&node.as_node());
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.on_percent_literal(&node.as_node());
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.on_percent_literal(&node.as_node());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
        self.on_percent_literal(&node.as_node());
    }

    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.on_percent_literal(&node.as_node());
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.on_percent_literal(&node.as_node());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.on_percent_literal(&node.as_node());
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.on_percent_literal(&node.as_node());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.on_percent_literal(&node.as_node());
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.on_percent_literal(&node.as_node());
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

pub mod percent_literal {
    //! Upstream's `PercentLiteral` mixin (`percent_literal?`, `begin_source`,
    //! `type`), on Prism's AST.
    //!
    //! The mixin asks for the Parser node's `loc.begin`; this module works out
    //! which Parser node a Prism literal becomes and where its `begin` and `end`
    //! are. Checked against rubocop 1.92.3 with both `parser_whitequark` and
    //! `parser_prism` (which agree on everything here):
    //!
    //! * `%w() %W() %i() %I()` are an `array`; its elements have no `begin`.
    //! * `%() %Q() %q()` are a `str`, except that a literal whose content spans
    //!   several physical lines is a `dstr` with one `str` child per line (a
    //!   `\`-newline continuation in an interpolating literal does not split),
    //!   and a literal whose value is empty (`%()`, `%(\`-newline`)`) is a
    //!   childless `dstr`. With interpolation it is a `dstr`.
    //! * `%s()` is a `sym`, or, split into lines or empty, a `dsym` (with
    //!   `%s(`).
    //! * `%r()` is a `regexp` whose `loc.end` is the closing delimiter alone;
    //!   Prism's closing location also covers the options. A regexp in a
    //!   condition (Prism's `MatchLastLineNode`) is still a `regexp` in Parser
    //!   (inside a `match_current_line`).
    //! * `%x()` is an `xstr`.
    //!
    //! A `%` literal cannot follow another literal in an implicit
    //! concatenation (`"a" %(b)` is a modulo), so it is always the first part
    //! of such a `dstr` and keeps its own `begin`.

    use ruby_prism::{Location, Node};
    use std::ops::Range;

    /// The Parser node type of a `%` literal.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Kind {
        Array,
        Str,
        Dstr,
        Sym,
        Dsym,
        Regexp,
        Xstr,
    }

    /// A Parser node whose `loc.begin` starts with `%` (`percent_literal?`).
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct PercentLiteral {
        pub kind: Kind,
        /// `loc.expression` (for a regexp, options included).
        pub expression: Range<usize>,
        /// `loc.begin`, e.g. `%w(`.
        pub begin: Range<usize>,
        /// `loc.end`: the closing delimiter.
        pub end: Range<usize>,
    }

    impl PercentLiteral {
        /// `PercentLiteral#type`: `loc.begin.source[0..-2]`, e.g. `%w`.
        pub fn percent_type<'s>(&self, src: &'s [u8]) -> &'s [u8] {
            // Percent-literal delimiters are ASCII: the last character is a byte.
            &src[self.begin.start..self.begin.end - 1]
        }

        /// `begin_source(node)[-1]`: the opening delimiter.
        pub fn opening_delimiter(&self, src: &[u8]) -> u8 {
            src[self.begin.end - 1]
        }
    }

    fn range(loc: &Location<'_>) -> Range<usize> {
        loc.start() as usize..loc.end() as usize
    }

    /// The `%` literal `node` is in Parser's AST, if it is one.
    pub fn percent_literal(node: &Node<'_>, src: &[u8]) -> Option<PercentLiteral> {
        let lit = |kind, open: Location<'_>, close: Range<usize>| {
            let begin = range(&open);
            src[begin.clone()]
                .starts_with(b"%")
                .then(|| PercentLiteral {
                    kind,
                    expression: range(&node.location()),
                    begin,
                    end: close,
                })
        };
        // The closing delimiter alone (a regexp's closing location has options).
        let first_byte = |loc: Location<'_>| loc.start() as usize..loc.start() as usize + 1;
        if let Some(n) = node.as_array_node() {
            return lit(Kind::Array, n.opening_loc()?, range(&n.closing_loc()?));
        }
        if let Some(n) = node.as_string_node() {
            let open = n.opening_loc()?;
            let interpolating = !open.as_slice().starts_with(b"%q");
            let content = range(&n.content_loc());
            let split = line_chunks(src, content.start, content.end, interpolating).len() > 1;
            let kind = if split || n.unescaped().is_empty() {
                Kind::Dstr
            } else {
                Kind::Str
            };
            return lit(kind, open, range(&n.closing_loc()?));
        }
        if let Some(n) = node.as_interpolated_string_node() {
            return lit(Kind::Dstr, n.opening_loc()?, range(&n.closing_loc()?));
        }
        if let Some(n) = node.as_symbol_node() {
            let content = range(&n.content_loc());
            let split = line_chunks(src, content.start, content.end, false).len() > 1;
            let kind = if split || n.unescaped().is_empty() {
                Kind::Dsym
            } else {
                Kind::Sym
            };
            return lit(kind, n.opening_loc()?, range(&n.closing_loc()?));
        }
        if let Some(n) = node.as_interpolated_symbol_node() {
            return lit(Kind::Dsym, n.opening_loc()?, range(&n.closing_loc()?));
        }
        if let Some(n) = node.as_regular_expression_node() {
            return lit(Kind::Regexp, n.opening_loc(), first_byte(n.closing_loc()));
        }
        if let Some(n) = node.as_interpolated_regular_expression_node() {
            return lit(Kind::Regexp, n.opening_loc(), first_byte(n.closing_loc()));
        }
        if let Some(n) = node.as_match_last_line_node() {
            return lit(Kind::Regexp, n.opening_loc(), first_byte(n.closing_loc()));
        }
        if let Some(n) = node.as_interpolated_match_last_line_node() {
            return lit(Kind::Regexp, n.opening_loc(), first_byte(n.closing_loc()));
        }
        if let Some(n) = node.as_x_string_node() {
            return lit(Kind::Xstr, n.opening_loc(), range(&n.closing_loc()));
        }
        if let Some(n) = node.as_interpolated_x_string_node() {
            return lit(Kind::Xstr, n.opening_loc(), range(&n.closing_loc()));
        }
        None
    }

    /// Splits literal content `begin..end` the way Parser splits a non-heredoc
    /// literal into `tSTRING_CONTENT` tokens: after every newline, except a
    /// newline escaped by an odd number of backslashes in an interpolating
    /// literal (a line continuation). Returns byte ranges.
    pub fn line_chunks(
        src: &[u8],
        begin: usize,
        end: usize,
        interpolating: bool,
    ) -> Vec<(usize, usize)> {
        let mut chunks = vec![];
        let mut start = begin;
        for i in begin..end {
            if src[i] != b'\n' {
                continue;
            }
            if interpolating {
                let mut j = i;
                if j > begin && src[j - 1] == b'\r' {
                    j -= 1;
                }
                let backslashes = src[begin..j]
                    .iter()
                    .rev()
                    .take_while(|b| **b == b'\\')
                    .count();
                if backslashes % 2 == 1 {
                    continue;
                }
            }
            chunks.push((start, i + 1));
            start = i + 1;
        }
        if start < end || chunks.is_empty() {
            chunks.push((start, end));
        }
        chunks
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Hash;
    use std::path::PathBuf;

    fn pd(pairs: &[(&str, Value)]) -> Option<Value> {
        let mut h = Hash::new();
        for (k, v) in pairs {
            h.insert(Value::str(*k), v.clone());
        }
        Some(Value::hash(h))
    }

    fn cfg(pairs: &[(&str, &str)]) -> Config {
        let v: Vec<(&str, Value)> = pairs.iter().map(|(k, v)| (*k, Value::str(*v))).collect();
        Config::from_value(pd(&v).as_ref()).unwrap()
    }

    /// (source, message) of each offense, and the corrected source.
    fn run(src: &str, cfg: &Config) -> (Vec<(String, String)>, String) {
        let file = SourceFile::from_bytes(PathBuf::from("x.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &result.node(), cfg);
        offs.sort_by_key(|o| o.begin);
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = offs.iter().flat_map(|o| o.edits.clone()).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        let offs = offs
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect();
        (offs, out)
    }

    fn sources(src: &str, cfg: &Config) -> Vec<String> {
        run(src, cfg).0.into_iter().map(|o| o.0).collect()
    }

    #[test]
    fn config_resolution() {
        let c = cfg(&[("default", "[]"), ("%", "()")]);
        assert_eq!(c.for_type(b"%w"), b"[]");
        assert_eq!(c.for_type(b"%"), b"()");
        // `config[type] || config['default']`
        let v = pd(&[("default", Value::str("{}")), ("%w", Value::Nil)]);
        assert_eq!(
            Config::from_value(v.as_ref()).unwrap().for_type(b"%w"),
            b"{}"
        );
        for bad in [
            pd(&[("foobar", Value::str("()"))]),
            pd(&[("%w", Value::str("[]"))]),
            pd(&[("default", Value::str("["))]),
            pd(&[("default", Value::str("«»"))]),
            pd(&[("default", Value::Int(1))]),
            None,
        ] {
            assert!(Config::from_value(bad.as_ref()).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn offenses_and_corrections() {
        let c = cfg(&[("default", "[]")]);
        let (offs, out) = run("%w(a b)\n%r(.*)i\n%(#{[1].first})\n", &c);
        let msg = |t: &str| format!("`{t}`-literals should be delimited by `[` and `]`.");
        assert_eq!(
            offs,
            vec![
                ("%w(a b)".into(), msg("%w")),
                ("%r(.*)i".into(), msg("%r")),
                ("%(#{[1].first})".into(), msg("%")),
            ]
        );
        assert_eq!(out, "%w[a b]\n%r[.*]i\n%[#{[1].first}]\n");
    }

    #[test]
    fn parser_ast_corner_cases() {
        let c = cfg(&[("default", "[]")]);
        let none: Vec<String> = vec![];
        // A str value counts escapes; a dstr's lines count by source.
        // (A trailing newline alone does not split.)
        assert_eq!(sources("%(\\x5b)\n%(\\x5b\n)\n", &c), none);
        assert_eq!(sources("%(\\x5b\na)\n", &c), vec!["%(\\x5b\na)"]);
        // Multi-line or empty %s is a dsym, never inspected.
        assert_eq!(sources("%s(a\nb)\n%s()\n%s(a)\n", &c), vec!["%s(a)"]);
        // Interpolated %W elements (dstr) do not count.
        assert_eq!(sources("%W([x]#{1})\n%W([x] y)\n", &c), vec!["%W([x]#{1})"]);
        // Escaped delimiters: only %q, %s, %r keep theirs; %i checks children.
        assert_eq!(
            sources("%q!a\\!b!\n%!a\\!b!\n%i(\\(\\) a)\n%I(\\(\\) a)\n", &c),
            vec!["%!a\\!b!", "%I(\\(\\) a)"]
        );
        // A regexp in a condition is still a regexp.
        assert_eq!(sources("if %r(a)\nend\n", &c), vec!["%r(a)"]);
    }
}
