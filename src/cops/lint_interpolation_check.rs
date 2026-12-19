//! `Lint/InterpolationCheck`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every single-quoted `str` (and the
//! `dstr` Parser makes of a multi-line single-quoted string) that is not
//! inside a heredoc and whose source matches `/(?<!\\)#\{.*\}/`. It swaps the
//! quotes (`"…"`, or `%{…}` when the content has a `"`, or `"…"` with the
//! `"`s escaped when the string continues an earlier part of a juxtaposed
//! string), re-parses that with `parse` (the file's target Ruby and parser
//! engine) and reports only when the result is valid and its root is a
//! `dstr`, unless it holds a `yield` and the string is outside any `def`.
//! The correction replaces the string with the swapped source.
//!
//! Parser shapes over Prism:
//!
//! * Both `str` and the multi-line `dstr` are a `StringNode` opened by `'`
//!   (its lines, Parser's child `str`s, have no `begin`). A juxtaposed part
//!   (Parser's `dstr` parent with a left sibling) is a part of an
//!   `InterpolatedStringNode` other than its first. Heredocs are the string
//!   and xstring nodes opened by `<<`; anything inside one is skipped.
//! * The source is upstream's `node.source` (UTF-8, CRLF as LF).
//!
//! Re-parsing the swapped source:
//!
//! * Prism engines (`parser_prism`, `prism`): Prism with the target's
//!   version and `partial_script` (as the translation parser and
//!   `PrismParser` call it); valid means no errors, plus the regexp check
//!   below. The root is a `dstr` when the program is one
//!   `InterpolatedStringNode`.
//! * `parser_whitequark` (target 2.7 to 3.4; others go to the bridge):
//!   Prism (3.3, or 3.4 for a 3.4 target) emulating Parser: Prism-only
//!   errors Parser does not report are ignored (`retry` placement,
//!   numbered-parameter / `it` nesting, captures in alternative patterns,
//!   `_1` names below 3.0), and syntax newer than the target that Prism 3.3
//!   accepts is rejected (endless defs, rightward assignment and find
//!   patterns below 3.0; hash shorthand, anonymous `&`, pinned expressions
//!   and non-local pinned variables, command-bodied endless defs below 3.1;
//!   anonymous `*`/`**` arguments below 3.2; `not` endless bodies below
//!   3.3), and Parser 3.4's circular argument reference is an error.
//! * Every engine compiles static regexps with Ruby's `Regexp.new` (the
//!   builder's `static_regexp`; Parser builders also fold interpolated
//!   string literals into it, `PrismParser` does not): checked with
//!   Oniguruma in Ruby syntax.

use super::nodes::{Id, Kind, NodeIndex};
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Version, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/InterpolationCheck";

const MSG: &str = "Interpolation in single quoted string detected. \
                   Use double quoted strings if you need interpolation.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InterpolationCheck),
    notes: "0 diffs: spec corpus, 10 corpus runs (own/default config), \
            edge cases (quotes, juxtaposed parts, heredocs, CRLF, \
            version-gated syntax) on targets 2.7-3.4 (parser) and 3.4/4.0 \
            (parser_prism, prism); autocorrect -a/-A on rails, mastodon, \
            discourse and -A on the rubocop specs; the re-parse emulates \
            Parser below Ruby 3.3 on Prism",
};

pub struct InterpolationCheck;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Engine {
    /// The parser gem (`parser_whitequark`).
    Parser,
    /// `Prism::Translation::Parser` (`parser_prism`).
    PrismTranslation,
    /// RuboCop AST's own `PrismParser` (`prism`).
    Prism,
}

pub struct Cfg {
    engine: Engine,
    /// The target Ruby version.
    target: f64,
}

impl super::NativeCop for InterpolationCheck {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let target = config.target_ruby_version();
        let engine = match config.parser_engine().as_str() {
            "parser_whitequark" => Engine::Parser,
            "parser_prism" => Engine::PrismTranslation,
            "prism" => Engine::Prism,
            e => return Err(format!("parser engine {e}")),
        };
        let cfg = Cfg { engine, target };
        // Only the versions upstream can parse snippets for, and that we can
        // emulate.
        let supported = match engine {
            Engine::Parser => (2.7..3.45).contains(&target),
            _ => cfg.prism_version().is_some(),
        };
        if !supported {
            return Err(format!("target Ruby {target} with this parser engine"));
        }
        Ok(Box::new(cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl Cfg {
    fn at_least(&self, v: f64) -> bool {
        self.target > v - 0.05
    }

    fn prism_version(&self) -> Option<Version> {
        let t = (self.target * 10.0).round() as i64;
        Some(match (self.engine, t) {
            (Engine::Parser, 34) => Version::CRuby3_4,
            (Engine::Parser, _) => Version::CRuby3_3,
            (_, 33) => Version::CRuby3_3,
            (_, 34) => Version::CRuby3_4,
            (_, 35 | 40) => Version::CRuby4_0,
            (_, 41) => Version::CRuby4_1,
            _ => return None,
        })
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !file.source.raw.windows(2).any(|w| w == b"#{") {
            return vec![];
        }
        let mut w = Walker {
            cfg: self,
            file,
            defs: 0,
            heredocs: 0,
            continued: HashSet::new(),
            offenses: vec![],
        };
        w.walk(file.nodes());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    defs: usize,
    heredocs: usize,
    /// Start offsets of juxtaposed string parts after the first.
    continued: HashSet<usize>,
    offenses: Vec<Offense>,
}

fn heredoc_opening(opening: Option<ruby_prism::Location<'_>>) -> bool {
    opening.is_some_and(|l| l.as_slice().starts_with(b"<<"))
}

impl Walker<'_, '_> {
    /// Upstream's `node.source`: UTF-8 (raw bytes in a binary source), CRLF
    /// as LF.
    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        let src = self.file.source;
        if src.encoding().is_binary() {
            let raw = &src.raw[begin..end];
            let mut out = Vec::with_capacity(raw.len());
            for (i, &b) in raw.iter().enumerate() {
                if !(b == b'\r' && raw.get(i + 1) == Some(&b'\n')) {
                    out.push(b);
                }
            }
            out
        } else {
            src.text(begin, end).into_owned().into_bytes()
        }
    }

    fn check(&mut self, node: &ruby_prism::StringNode<'_>) {
        if self.heredocs > 0 {
            return;
        }
        let Some(opening) = node.opening_loc() else {
            return;
        };
        if opening.as_slice() != b"'" || node.closing_loc().is_none() {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let source = self.source(begin, end);
        if !has_interpolation_like(&source) {
            return;
        }
        let continued = self.continued.contains(&begin);
        let interpolated = interpolated_source(&source, continued);
        if !self.valid_syntax(&interpolated) {
            return;
        }
        let edit = Edit {
            begin,
            end,
            replacement: interpolated,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// `valid_syntax?`: the swapped source parses, its root is a `dstr`,
    /// and it holds no `yield` unless the string is inside a `def`.
    fn valid_syntax(&self, snippet: &[u8]) -> bool {
        let Some(version) = self.cfg.prism_version() else {
            return false;
        };
        let options = ruby_prism::Options::default()
            .version(version)
            .partial_script(true)
            .build();
        let result = ruby_prism::parse_with_options(snippet, &options);
        let parser = self.cfg.engine == Engine::Parser;
        for e in result.errors() {
            if !(parser && self.parser_ignores(e.message())) {
                return false;
            }
        }
        let root = result.node();
        let Some(program) = root.as_program_node() else {
            return false;
        };
        let body = program.statements().body();
        if body.iter().count() != 1
            || !body
                .iter()
                .next()
                .is_some_and(|n| n.as_interpolated_string_node().is_some())
        {
            return false;
        }
        let mut s = Snippet {
            cfg: self.cfg,
            invalid: false,
            yields: false,
        };
        s.visit(&root);
        !s.invalid && !(s.yields && self.defs == 0)
    }

    /// Prism errors the parser gem does not report.
    fn parser_ignores(&self, message: &[u8]) -> bool {
        const PREFIXES: [&[u8]; 5] = [
            b"Invalid retry ",
            b"numbered parameter is already used in ",
            b"'it' is not allowed when ",
            b"numbered parameters are not allowed when 'it' is already used",
            b"variable capture in alternative pattern",
        ];
        PREFIXES.iter().any(|p| message.starts_with(p))
            || (!self.cfg.at_least(3.0)
                && message.ends_with(b" is reserved for numbered parameters"))
    }
}

/// `/(?<!\\)#\{.*\}/`: a `#{` not after a backslash, then a `}` on the same
/// line.
fn has_interpolation_like(src: &[u8]) -> bool {
    (0..src.len().saturating_sub(1)).any(|i| {
        src[i] == b'#'
            && src[i + 1] == b'{'
            && (i == 0 || src[i - 1] != b'\\')
            && src[i + 2..]
                .iter()
                .take_while(|&&b| b != b'\n')
                .any(|&b| b == b'}')
    })
}

/// Upstream's `interpolated_source`.
fn interpolated_source(source: &[u8], continued: bool) -> Vec<u8> {
    let content = &source[1..source.len() - 1];
    let mut out = Vec::with_capacity(content.len() + 4);
    if !content.contains(&b'"') {
        out.push(b'"');
        out.extend_from_slice(content);
        out.push(b'"');
    } else if !continued {
        out.extend_from_slice(b"%{");
        out.extend_from_slice(content);
        out.push(b'}');
    } else {
        // `gsub(/\\.|"/)`: keep each backslash escape (`.` is not a
        // newline), escape every other `"`.
        out.push(b'"');
        let mut i = 0;
        while i < content.len() {
            match content[i] {
                b'\\' if content.get(i + 1).is_some_and(|&b| b != b'\n') => {
                    out.extend_from_slice(&content[i..i + 2]);
                    i += 2;
                    continue;
                }
                b'"' => out.extend_from_slice(b"\\\""),
                b => out.push(b),
            }
            i += 1;
        }
        out.push(b'"');
    }
    out
}

impl Walker<'_, '_> {
    /// The callbacks in walk order, with `defs` and `heredocs` counting the
    /// enclosing defs and heredocs.
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        // The enclosing defs and heredocs: (subtree end, is a def).
        let mut open: Vec<(Id, bool)> = vec![];
        for id in nodes.ids_of_any(&[
            Kind::DefNode,
            Kind::StringNode,
            Kind::InterpolatedStringNode,
            Kind::InterpolatedXStringNode,
        ]) {
            while open.last().is_some_and(|&(end, _)| id >= end) {
                let (_, def) = open.pop().unwrap();
                if def {
                    self.defs -= 1;
                } else {
                    self.heredocs -= 1;
                }
            }
            let node = nodes.node(id);
            let end = nodes.subtree(id).end;
            match nodes.kind(id) {
                Kind::DefNode => {
                    self.defs += 1;
                    open.push((end, true));
                }
                Kind::StringNode => {
                    let node = node.as_string_node().unwrap();
                    if !heredoc_opening(node.opening_loc()) {
                        self.check(&node);
                    }
                }
                Kind::InterpolatedStringNode => {
                    let node = node.as_interpolated_string_node().unwrap();
                    for part in node.parts().iter().skip(1) {
                        if part.as_string_node().is_some() {
                            self.continued.insert(part.location().start() as usize);
                        }
                    }
                    if heredoc_opening(node.opening_loc()) {
                        self.heredocs += 1;
                        open.push((end, false));
                    }
                }
                Kind::InterpolatedXStringNode => {
                    let node = node.as_interpolated_x_string_node().unwrap();
                    if heredoc_opening(Some(node.opening_loc())) {
                        self.heredocs += 1;
                        open.push((end, false));
                    }
                }
                _ => {}
            }
        }
    }
}

/// Walks the re-parsed source for `yield`, invalid regexps and, for the
/// parser gem, syntax it rejects.
struct Snippet<'a> {
    cfg: &'a Cfg,
    invalid: bool,
    yields: bool,
}

impl Snippet<'_> {
    fn parser_below(&self, v: f64) -> bool {
        self.cfg.engine == Engine::Parser && !self.cfg.at_least(v)
    }

    /// `static_regexp`: `Regexp.new(source, EXTENDED if x)` after the
    /// encoding flag's `encode`.
    fn check_regexp(&mut self, source: Option<Vec<u8>>, extended: bool, binary: bool) {
        let Some(source) = source else {
            return;
        };
        if binary && !source.is_ascii() {
            // `encode(Encoding::BINARY)` raises `UndefinedConversionError`.
            self.invalid = true;
            return;
        }
        let Ok(text) = std::str::from_utf8(&source) else {
            self.invalid = true;
            return;
        };
        if inverted_interval(&source)
            || crate::config::regex::compile(text, if extended { 2 } else { 0 }).is_err()
        {
            self.invalid = true;
        }
    }

    /// Parser's `static_string` over a regexp's parts (`None` when a part is
    /// not a string literal or an interpolation of only those).
    fn static_string<'n>(&self, nodes: impl Iterator<Item = Node<'n>>, out: &mut Vec<u8>) -> bool {
        for node in nodes {
            if let Some(s) = node.as_string_node() {
                out.extend_from_slice(s.unescaped());
            } else if let Some(e) = node.as_embedded_statements_node() {
                if self.cfg.engine == Engine::Prism {
                    return false;
                }
                if let Some(st) = e.statements()
                    && !self.static_string(st.body().iter(), out)
                {
                    return false;
                }
            } else if let Some(p) = node.as_parentheses_node() {
                let ok = match p.body() {
                    None => true,
                    Some(b) => match b.as_statements_node() {
                        Some(st) => self.static_string(st.body().iter(), out),
                        None => self.static_string(std::iter::once(b), out),
                    },
                };
                if !ok {
                    return false;
                }
            } else {
                return false;
            }
        }
        true
    }

    fn interpolated_regexp(
        &mut self,
        parts: ruby_prism::NodeList<'_>,
        extended: bool,
        binary: bool,
    ) {
        let mut out = vec![];
        let source = self.static_string(parts.iter(), &mut out).then_some(out);
        self.check_regexp(source, extended, binary);
    }
}

/// A `{n,m}` quantifier with `n > m` outside a character class, which
/// Onigmo rejects ("upper is smaller than lower in repeat range") and
/// Oniguruma accepts.
pub(crate) fn inverted_interval(re: &[u8]) -> bool {
    fn number(re: &[u8], i: &mut usize) -> Option<u64> {
        let start = *i;
        while *i < re.len() && re[*i].is_ascii_digit() {
            *i += 1;
        }
        (*i > start).then(|| {
            re[start..*i].iter().fold(0u64, |n, &d| {
                n.saturating_mul(10).saturating_add(u64::from(d - b'0'))
            })
        })
    }
    let (mut i, mut class) = (0, 0usize);
    while i < re.len() {
        match re[i] {
            b'\\' => i += 1,
            b'[' => class += 1,
            b']' if class > 0 => class -= 1,
            b'{' if class == 0 => {
                let mut j = i + 1;
                if let Some(low) = number(re, &mut j)
                    && re.get(j) == Some(&b',')
                {
                    j += 1;
                    if let Some(up) = number(re, &mut j)
                        && re.get(j) == Some(&b'}')
                        && low > up
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// A command call (arguments without parentheses), which Ruby 3.0 does not
/// allow as an endless method body.
fn command_call(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return c.arguments().is_some()
            && c.opening_loc().is_none()
            && !c.is_attribute_write()
            && c.message_loc().is_some_and(|m| {
                m.as_slice()
                    .first()
                    .is_some_and(|&b| b == b'_' || b.is_ascii_alphabetic() || b >= 0x80)
            });
    }
    if let Some(y) = node.as_yield_node() {
        return y.arguments().is_some() && y.lparen_loc().is_none();
    }
    if let Some(s) = node.as_super_node() {
        return s.arguments().is_some() && s.lparen_loc().is_none();
    }
    false
}

fn not_call(node: &Node<'_>) -> bool {
    node.as_call_node()
        .is_some_and(|c| c.message_loc().is_some_and(|m| m.as_slice() == b"not"))
}

/// Whether `node` reads the local variable `name`.
fn reads_local(node: &Node<'_>, name: &[u8]) -> bool {
    struct Find<'n> {
        name: &'n [u8],
        found: bool,
    }
    impl<'pr> Visit<'pr> for Find<'_> {
        fn visit_local_variable_read_node(
            &mut self,
            node: &ruby_prism::LocalVariableReadNode<'pr>,
        ) {
            if node.name().as_slice() == self.name {
                self.found = true;
            }
        }
        fn visit_def_node(&mut self, _node: &ruby_prism::DefNode<'pr>) {}
    }
    let mut f = Find { name, found: false };
    f.visit(node);
    f.found
}

impl<'pr> Visit<'pr> for Snippet<'_> {
    fn visit_yield_node(&mut self, node: &ruby_prism::YieldNode<'pr>) {
        self.yields = true;
        ruby_prism::visit_yield_node(self, node);
    }

    fn visit_regular_expression_node(&mut self, node: &ruby_prism::RegularExpressionNode<'pr>) {
        self.check_regexp(
            Some(node.unescaped().to_vec()),
            node.is_extended(),
            node.is_ascii_8bit(),
        );
    }

    fn visit_match_last_line_node(&mut self, node: &ruby_prism::MatchLastLineNode<'pr>) {
        self.check_regexp(
            Some(node.unescaped().to_vec()),
            node.is_extended(),
            node.is_ascii_8bit(),
        );
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &ruby_prism::InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.interpolated_regexp(node.parts(), node.is_extended(), node.is_ascii_8bit());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &ruby_prism::InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.interpolated_regexp(node.parts(), node.is_extended(), node.is_ascii_8bit());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if node.equal_loc().is_some() {
            let body = node.body().map(|b| match b.as_statements_node() {
                Some(st) if st.body().iter().count() == 1 => st.body().iter().next().unwrap(),
                _ => b,
            });
            if self.parser_below(3.0)
                || (self.parser_below(3.1) && body.as_ref().is_some_and(command_call))
                || (self.parser_below(3.3) && body.as_ref().is_some_and(not_call))
            {
                self.invalid = true;
            }
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        if self.parser_below(3.0) {
            self.invalid = true;
        }
        ruby_prism::visit_match_required_node(self, node);
    }

    fn visit_find_pattern_node(&mut self, node: &ruby_prism::FindPatternNode<'pr>) {
        if self.parser_below(3.0) {
            self.invalid = true;
        }
        ruby_prism::visit_find_pattern_node(self, node);
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        if self.parser_below(3.1) {
            self.invalid = true;
        }
        ruby_prism::visit_pinned_expression_node(self, node);
    }

    fn visit_pinned_variable_node(&mut self, node: &ruby_prism::PinnedVariableNode<'pr>) {
        if self.parser_below(3.1) && node.variable().as_local_variable_read_node().is_none() {
            self.invalid = true;
        }
        ruby_prism::visit_pinned_variable_node(self, node);
    }

    fn visit_block_argument_node(&mut self, node: &ruby_prism::BlockArgumentNode<'pr>) {
        if node.expression().is_none() && self.parser_below(3.1) {
            self.invalid = true;
        }
        ruby_prism::visit_block_argument_node(self, node);
    }

    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        if node.name().is_none() && self.parser_below(3.1) {
            self.invalid = true;
        }
        ruby_prism::visit_block_parameter_node(self, node);
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        if self.parser_below(3.2)
            && node
                .arguments()
                .iter()
                .any(|a| a.as_splat_node().is_some_and(|s| s.expression().is_none()))
        {
            self.invalid = true;
        }
        ruby_prism::visit_arguments_node(self, node);
    }

    fn visit_array_node(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        if self.parser_below(3.2)
            && node
                .elements()
                .iter()
                .any(|a| a.as_splat_node().is_some_and(|s| s.expression().is_none()))
        {
            self.invalid = true;
        }
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.hash_elements(node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.hash_elements(node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }

    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.circular(node.name().as_slice(), &node.value());
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.circular(node.name().as_slice(), &node.value());
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }
}

impl Snippet<'_> {
    fn hash_elements(&mut self, elements: ruby_prism::NodeList<'_>) {
        for e in elements.iter() {
            if e.as_assoc_splat_node().is_some_and(|s| s.value().is_none())
                && self.parser_below(3.2)
            {
                self.invalid = true;
            }
            if e.as_assoc_node()
                .is_some_and(|a| a.value().as_implicit_node().is_some())
                && self.parser_below(3.1)
            {
                self.invalid = true;
            }
        }
    }

    /// Parser 3.4 still reports a default value that reads its own
    /// parameter (Ruby 3.4 allows it).
    fn circular(&mut self, name: &[u8], value: &Node<'_>) {
        if self.cfg.engine == Engine::Parser && self.cfg.at_least(3.4) && reads_local(value, name) {
            self.invalid = true;
        }
    }
}
