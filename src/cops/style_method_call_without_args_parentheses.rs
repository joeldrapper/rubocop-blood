//! `Style/MethodCallWithoutArgsParentheses`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) collects every parenthesized call without
//! arguments that passes its filters and then keeps only those whose
//! correction (removing `()`) is verified by reparsing
//! (`ReparsedEquivalence`, ported here as [`reparsed_equivalence`]).
//!
//! Parser node shapes this relies on:
//!
//! * The cop sees `send`/`csend` nodes: Prism `CallNode`s other than index
//!   calls (`a[]` is an `index` node; its closing is `]` anyway). A
//!   block-pass (`foo(&b)`) is an argument in Parser, Prism's `block`.
//! * A call with a literal block is the `send_node` of a `block` node: that
//!   block is the call's parent, and an ancestor of the call's receiver and
//!   arguments (in Prism it is the call's child). The same holds for `super`
//!   and `zsuper`, and `-> {}` is a `block` around a `lambda`.
//! * `numblock`/`itblock` are Prism blocks with `NumberedParametersNode` /
//!   `ItParametersNode` parameters; a block's `args` have a source range
//!   exactly when Prism has a `BlockParametersNode` (`||`, `()` or params).
//! * Assignment ancestors (`lvasgn`... `masgn`, `op_asgn`, `or_asgn`,
//!   `and_asgn`) are Prism's `*WriteNode`s. Their `loc.name` is the
//!   variable's name (the last segment of a constant path). `Call*Write` and
//!   `Index*Write` have a call-type lhs and are skipped. In a `masgn`,
//!   `CallTargetNode`/`IndexTargetNode` are `send`s (rejected); an anonymous
//!   splat reached before a match makes upstream's `on_send` raise
//!   `NoMethodError` (`splat.name`): the call gets no offense and we report
//!   the same cop error at it.
//! * `processed_source.contains_comment?` is line based: any comment
//!   starting on a line of the `()` range.

use super::nodes::NodeIndex;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, MultiTargetNode, MultiWriteNode, Node, NodeList};

pub const COP_NAME: &str = "Style/MethodCallWithoutArgsParentheses";

const MSG: &str = "Do not use parentheses for method calls with no arguments.";

pub const COP: super::Cop = super::Cop {
    native: Some(&MethodCallWithoutArgsParentheses),
    status: super::Status::Verified,
    notes: "Verified 0 diffs: spec corpus (87), 5 default repos (151), AllowedMethods/AllowedPatterns/TargetRuby 2.7/3.4 variants (1383), acdiff -a/-A spec+rails/mastodon/sinatra + 2 variants, edge files (CRLF, BOM, multibyte, tabs, heredoc, comments, &., it/numbered blocks, masgn splat, Ruby 2.7/3.4); re-checked on Shift_JIS/Windows-31J/EUC-JP/ISO-8859-1/binary/UTF-8 fixtures (LF/CRLF, def/class/sclass/endless/top-level, escapes, __LINE__), copdiff + acdiff -a/-A 0 diffs after matching binary files' UTF-8 fragment reparse",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MethodCallWithoutArgsParentheses;

enum Pattern {
    Owned(onig::Regex),
    Shared(std::sync::Arc<crate::config::value::Regexp>),
}

impl Pattern {
    fn is_match(&self, text: &str) -> bool {
        match self {
            Pattern::Owned(re) => re.find(text).is_some(),
            Pattern::Shared(re) => re.is_match(text),
        }
    }
}

struct Configured {
    allowed_methods: Vec<String>,
    patterns: Vec<Pattern>,
    safe: bool,
    parser: reparsed_equivalence::Parser,
}

impl super::NativeCop for MethodCallWithoutArgsParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // `Array(cop_config.fetch(key, []))`.
        let arr = |k: &str| cop_config.get(k).map(Value::to_array).unwrap_or_default();
        let mut deprecated = arr("IgnoredMethods");
        deprecated.extend(arr("ExcludedMethods"));
        let deprecated_regexp = deprecated.iter().any(|v| matches!(v, Value::Regexp(_)));
        // AllowedMethods#allowed_methods; `include?(name.to_s)` only ever
        // matches strings.
        let mut methods = arr("AllowedMethods");
        if !deprecated_regexp {
            methods.extend(deprecated.iter().cloned());
        }
        let allowed_methods = methods
            .iter()
            .filter_map(|v| v.as_str().map(str::to_string))
            .collect();
        // AllowedPattern#allowed_patterns, then `Regexp.new(pattern)`, which
        // raises for anything but a string or regexp (left to upstream).
        let mut pats = arr("AllowedPatterns");
        pats.extend(arr("IgnoredPatterns"));
        if deprecated_regexp {
            pats.extend(deprecated);
        }
        let mut patterns = vec![];
        for p in pats {
            patterns.push(match p {
                Value::Str(s) => Pattern::Owned(
                    crate::config::regex::compile(&s, 0)
                        .map_err(|e| format!("invalid AllowedPatterns entry {s}: {e}"))?,
                ),
                Value::Regexp(r) => {
                    if r.compiled().is_none() {
                        return Err(format!("invalid regexp {}", r.source));
                    }
                    Pattern::Shared(r)
                }
                v => return Err(format!("unsupported AllowedPatterns entry {}", v.inspect())),
            });
        }
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            allowed_methods,
            patterns,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            parser: reparsed_equivalence::Parser::for_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let mut comment_lines = std::collections::HashSet::new();
        for c in file.parse.comments() {
            comment_lines.insert(index.line_of(c.location().start() as usize));
        }
        let mut finder = Finder {
            cfg: self,
            index,
            comment_lines: &comment_lines,
            stack: vec![],
            items: vec![],
            errors: vec![],
        };
        finder.run(file.nodes());
        for at in finder.errors {
            let (line, column) = index.line_col(at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `name' for an instance of RuboCop::AST::Node".into(),
            });
        }
        let items = finder.items;
        if items.is_empty() {
            return vec![];
        }
        let verified = reparsed_equivalence::verified_by_reparse(file.source, self.parser, &items);
        verified
            .into_iter()
            .map(|it| {
                let mut o = super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.to_string(),
                    it.begin,
                    it.end,
                    Some(vec![Edit {
                        begin: it.begin,
                        end: it.end,
                        replacement: vec![],
                        replacement_json: None,
                    }]),
                );
                o.correction_safe = self.safe;
                o
            })
            .collect()
    }
}

/// Walks the file in Parser's `on_send` order, collecting the candidates
/// (`@pending_ranges`).
struct Finder<'a, 'pr> {
    cfg: &'a Configured,
    index: &'a crate::source::LineIndex,
    comment_lines: &'a std::collections::HashSet<usize>,
    /// The Prism ancestors of the node being visited, itself included.
    stack: Vec<&'a Node<'pr>>,
    items: Vec<reparsed_equivalence::Item>,
    /// Byte starts of the calls whose `on_send` raises upstream.
    errors: Vec<usize>,
}

/// What `same_name_assignment?` does for a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Hit {
    No,
    Yes,
    /// `variable_in_mass_assignment?` reaches an anonymous splat, whose
    /// `name` raises `NoMethodError`.
    Raise,
}

fn same_loc(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start()
        && la.end() == lb.end()
        && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// The literal block of a call-like node (`send`/`super`/`zsuper` wrapped
/// in a Parser `block`).
fn literal_block<'pr>(node: &Node<'pr>) -> Option<ruby_prism::BlockNode<'pr>> {
    if let Some(c) = node.as_call_node() {
        return c.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = node.as_super_node() {
        return s.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = node.as_forwarding_super_node() {
        return s.block();
    }
    None
}

impl<'pr> Finder<'_, 'pr> {
    fn check(&mut self, call: &CallNode<'pr>) {
        // `!node.arguments? && node.parenthesized?`
        let (Some(open), Some(close)) = (call.opening_loc(), call.closing_loc()) else {
            return;
        };
        if close.as_slice() != b")" || call.arguments().is_some() {
            return;
        }
        let own_block = call.block();
        if own_block
            .as_ref()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let has_literal_block = own_block.is_some();
        let name = call.name().as_slice();
        // ineligible_node?
        if name.first().is_some_and(u8::is_ascii_uppercase) {
            return;
        }
        if name == b"call" && call.message_loc().is_none() {
            return;
        }
        if name == b"!" && call.message_loc().is_some_and(|m| m.as_slice() == b"not") {
            return;
        }
        // default_argument?: the Parser parent is an `optarg` (with a literal
        // block, the parent is the `block`).
        let n = self.stack.len();
        if !has_literal_block && n >= 2 && self.stack[n - 2].as_optional_parameter_node().is_some()
        {
            return;
        }
        let name_s = String::from_utf8_lossy(name);
        if self.cfg.allowed_methods.iter().any(|m| *m == name_s)
            || self.cfg.patterns.iter().any(|p| p.is_match(&name_s))
        {
            return;
        }
        if call.receiver().is_none() {
            match self.same_name_assignment(name) {
                Hit::No => {}
                Hit::Yes => return,
                Hit::Raise => {
                    // `node.loc.line`/`column` of the (receiverless) call.
                    self.errors.push(call.location().start() as usize);
                    return;
                }
            }
        }
        if name == b"it" && !has_literal_block && self.parenthesized_it_method_in_block(call) {
            return;
        }
        // register_offense
        let begin = open.start() as usize;
        let end = close.end() as usize;
        let (l0, l1) = (self.index.line_of(begin), self.index.line_of(end));
        if (l0..=l1).any(|l| self.comment_lines.contains(&l)) {
            return;
        }
        let scope = self.reparse_scope(begin, end);
        self.items
            .push(reparsed_equivalence::Item { begin, end, scope });
    }

    /// `same_name_assignment?` for a receiverless call.
    fn same_name_assignment(&self, name: &[u8]) -> Hit {
        let n = self.stack.len();
        for anc in self.stack[..n - 1].iter().rev() {
            if let Some(m) = anc.as_multi_write_node() {
                match masgn_matches(&m, name) {
                    Hit::No => continue,
                    hit => return hit,
                }
            }
            if let Some(var) = asgn_name(anc)
                && var == name
            {
                return Hit::Yes;
            }
        }
        Hit::No
    }

    /// `parenthesized_it_method_in_block?` for a receiverless `it()` without
    /// a literal block of its own.
    fn parenthesized_it_method_in_block(&self, call: &CallNode<'pr>) -> bool {
        if call.receiver().is_some() {
            return false;
        }
        let n = self.stack.len();
        // The nearest Parser `any_block` ancestor.
        let mut params: Option<Option<Node<'pr>>> = None;
        for i in (0..n - 1).rev() {
            let anc = &self.stack[i];
            if let Some(b) = anc.as_block_node() {
                params = Some(b.parameters());
                break;
            }
            if let Some(l) = anc.as_lambda_node() {
                params = Some(l.parameters());
                break;
            }
            if let Some(b) = literal_block(anc)
                && !same_loc(&b.as_node(), &self.stack[i + 1])
            {
                params = Some(b.parameters());
                break;
            }
        }
        let Some(params) = params else {
            return false;
        };
        // `block_type? && !arguments.empty_and_without_delimiters?`
        if params.is_some_and(|p| p.as_block_parameters_node().is_some()) {
            return false;
        }
        true
    }

    /// `reparse_scope`: the innermost `def`/`defs`/`class`/`module`/`sclass`
    /// met descending from the root through the nodes containing the range.
    fn reparse_scope(&self, begin: usize, end: usize) -> Option<(usize, usize)> {
        let mut scope = None;
        for anc in &self.stack {
            let l = anc.location();
            if (l.start() as usize) > begin || (l.end() as usize) < end {
                break;
            }
            if anc.as_def_node().is_some()
                || anc.as_class_node().is_some()
                || anc.as_module_node().is_some()
                || anc.as_singleton_class_node().is_some()
            {
                scope = Some((l.start() as usize, l.end() as usize));
            }
        }
        scope
    }
}

/// `loc.name.source` of a non-`masgn` assignment node, `None` for anything
/// else (and for the shorthand assignments to a call, which upstream
/// skips).
fn asgn_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    macro_rules! named {
        ($($as:ident),*) => {
            $(if let Some(x) = node.$as() { return Some(x.name().as_slice()); })*
        };
    }
    named!(
        as_local_variable_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node
    );
    macro_rules! path {
        ($($as:ident),*) => {
            $(if let Some(x) = node.$as() { return x.target().name().map(|n| n.as_slice()); })*
        };
    }
    path!(
        as_constant_path_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node
    );
    None
}

/// `variable_in_mass_assignment?`: walks `masgn.assignments` (flattened,
/// `send`s rejected) in order (`any?` stops at the first match); an
/// anonymous splat reached first raises upstream.
fn masgn_matches(m: &MultiWriteNode<'_>, name: &[u8]) -> Hit {
    targets_match(m.lefts(), m.rest(), m.rights(), name)
}

fn targets_match(
    lefts: NodeList<'_>,
    rest: Option<Node<'_>>,
    rights: NodeList<'_>,
    name: &[u8],
) -> Hit {
    let mut all: Vec<Node<'_>> = lefts.iter().collect();
    all.extend(rest);
    all.extend(rights.iter());
    for t in all {
        match target_matches(&t, name) {
            Hit::No => {}
            hit => return hit,
        }
    }
    Hit::No
}

fn target_matches(t: &Node<'_>, name: &[u8]) -> Hit {
    if let Some(mt) = t.as_multi_target_node() {
        return multi_target_matches(&mt, name);
    }
    if let Some(s) = t.as_splat_node() {
        return match s.expression() {
            // `node.child_nodes.first || node`: the splat itself, whose
            // `name` raises.
            None => Hit::Raise,
            Some(e) => target_matches(&e, name),
        };
    }
    if t.as_implicit_rest_node().is_some()
        || t.as_call_target_node().is_some()
        || t.as_index_target_node().is_some()
    {
        return Hit::No;
    }
    let n = if let Some(x) = t.as_local_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_instance_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_class_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_global_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_constant_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_constant_path_target_node() {
        x.name().map(|n| n.as_slice())
    } else {
        None
    };
    if n == Some(name) { Hit::Yes } else { Hit::No }
}

fn multi_target_matches(m: &MultiTargetNode<'_>, name: &[u8]) -> Hit {
    targets_match(m.lefts(), m.rest(), m.rights(), name)
}

impl<'a, 'pr> Finder<'a, 'pr> {
    /// Checks every call, in the old walk's `visit_call_node` order.
    fn run(&mut self, nodes: &'a NodeIndex<'pr>) {
        for (id, call) in nodes.calls() {
            // `check`'s first test, before the stack is built.
            if call.opening_loc().is_none()
                || call.closing_loc().is_none_or(|c| c.as_slice() != b")")
                || call.arguments().is_some()
            {
                continue;
            }
            // The old walk's stack: the nodes its enter hooks saw (a call
            // reached through a typed field is not on it).
            self.stack.clear();
            self.stack.extend(
                std::iter::once(id)
                    .chain(nodes.ancestors(id))
                    .filter(|&a| nodes.entered(a))
                    .map(|a| nodes.node(a)),
            );
            self.stack.reverse();
            self.check(&call);
        }
    }
}

/// `ReparsedEquivalence`, shared with other cops in [`super::mixins::reparsed_equivalence`].
pub use super::mixins::reparsed_equivalence;

#[cfg(test)]
mod tests {
    use super::reparsed_equivalence::{Parser, signature};

    const P34: Parser = Parser {
        version: ruby_prism::Version::CRuby3_4,
        whitequark: false,
        target: 3.4,
    };

    fn same(a: &str, b: &str) -> bool {
        let (x, y) = (
            signature(a.as_bytes(), P34, false, false),
            signature(b.as_bytes(), P34, false, false),
        );
        x.is_some() && x == y
    }

    #[test]
    fn signatures_ignore_call_parentheses() {
        assert!(same("top.test()\n", "top.test\n"));
        assert!(same("foo(  ) {}\n", "foo {}\n"));
        assert!(same("obj.do(\n) do\nend\n", "obj.do do\nend\n"));
        assert!(same(
            "x = <<~X\n  #{foo()}\nX\ny\n",
            "x = <<~X\n  #{foo}\nX\ny\n"
        ));
        assert!(same("a # c1\nb\n", "a # c2\nb\n"));
    }

    #[test]
    fn signatures_see_reparse_changes() {
        assert!(!same("foo = 1\nfoo()\n", "foo = 1\nfoo\n"));
        assert!(!same("p test() -1\n", "p test -1\n"));
        assert!(!same("p test() [1]\n", "p test [1]\n"));
        assert!(!same("foo(\n)\nx = __LINE__\n", "foo\nx = __LINE__\n"));
        assert!(!same(
            "foo { bar { |y| it() } }\n",
            "foo { bar { |y| it } }\n"
        ));
        assert!(!same("a = 1\n", "a = 2\n"));
        assert!(!same("a.b\n", "a&.b\n"));
    }

    /// parser_whitequark at 3.4 (`Parser::for_config`: Prism's 3.3 syntax):
    /// `it` is a method call in any block, so dropping `it()`'s
    /// parentheses keeps the tree.
    #[test]
    fn signatures_under_whitequark_34() {
        let wq = Parser {
            version: ruby_prism::Version::CRuby3_3,
            whitequark: true,
            target: 3.4,
        };
        let sig = |s: &str| signature(s.as_bytes(), wq, false, false);
        for (a, b) in [
            ("0.times { |_n|\n  it()\n}\n", "0.times { |_n|\n  it\n}\n"),
            ("0.times { ||\n  it()\n}\n", "0.times { ||\n  it\n}\n"),
        ] {
            assert!(sig(a).is_some() && sig(a) == sig(b), "{a:?}");
        }
    }

    /// Whether removing the `()` of the first `foo()` in `raw` verifies,
    /// with its scope the `def` around it (or the whole file without one).
    fn verifies(raw: &[u8]) -> bool {
        use super::reparsed_equivalence::{Item, verified_by_reparse};
        let find = |pat: &[u8]| raw.windows(pat.len()).position(|w| w == pat);
        let call = find(b"foo()").unwrap() + 3;
        let scope = find(b"def ").map(|b| (b, find(b"\nend").unwrap() + 4));
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), raw.to_vec());
        let item = Item {
            begin: call,
            end: call + 2,
            scope,
        };
        verified_by_reparse(&file, P34, &[item]) == [item]
    }

    /// `text` in Shift_JIS (ASCII plus two kanji).
    fn sjis(text: &str) -> Vec<u8> {
        let mut out = vec![];
        for c in text.chars() {
            match c as u32 {
                0x65e5 => out.extend_from_slice(&[0x93, 0xfa]),
                0x672c => out.extend_from_slice(&[0x96, 0x7b]),
                n if n < 0x80 => out.push(n as u8),
                _ => panic!("{c:?}"),
            }
        }
        out
    }

    /// Upstream reparses a scope's fragment as UTF-8 text, and the whole
    /// file with its magic comment applied to that text again.
    #[test]
    fn reparse_follows_parser_encodings() {
        let bin = |body: &[u8]| {
            let mut v = b"# encoding: binary\ndef m(x)\n  foo()\n  ".to_vec();
            v.extend_from_slice(body);
            v.extend_from_slice(b"\nend\n");
            verifies(&v)
        };
        let bs = '\\';
        // Binary strings and symbols never equal the fragment's UTF-8 ones.
        assert!(!bin("\"\u{3042}\"".as_bytes()));
        assert!(!bin("\u{3042} = 1".as_bytes()));
        assert!(!bin(format!("\"{bs}xE3\"").as_bytes()));
        assert!(!bin(format!("?{bs}M-a").as_bytes()));
        assert!(!bin(format!(":\"{bs}u3042\"").as_bytes()));
        assert!(!bin(format!("\"#{{x}}{bs}u{{3042}}\"").as_bytes()));
        assert!(bin(format!("'{bs}xE3'").as_bytes()));
        assert!(bin(format!("%q({bs}xE3)").as_bytes()));
        assert!(bin(format!("\"{bs}x41\"").as_bytes()));
        assert!(bin(format!("/{bs}u3042/").as_bytes()));
        assert!(bin(format!("/#{{x}}{bs}u3042/").as_bytes()));
        assert!(bin("1 # \u{3042}".as_bytes()));
        // Invalid UTF-8 anywhere in the fragment raises `EncodingError`.
        assert!(!bin(b"1 # \xE3\x81"));
        // With `__LINE__` the original side is reparsed as UTF-8 too.
        assert!(bin("\"\u{3042}\"; __LINE__".as_bytes()));
        assert!(!bin(b"\"\xE3\"; __LINE__"));
        // Outside the scope (top level), the magic comment applies again.
        assert!(verifies(
            "# encoding: binary\nx = '\u{3042}'\nfoo()\n".as_bytes()
        ));

        // Shift_JIS: the buffer and the fragment are UTF-8.
        let head = "# encoding: Shift_JIS\n";
        assert!(verifies(&sjis(&format!(
            "{head}def m\n  x = '\u{65e5}\u{672c}'\n  foo()\nend\n"
        ))));
        // CRLF: the cut fragment loses a character per CR (`en`).
        assert!(!verifies(&sjis(&format!(
            "{head}def m\r\n  x = '\u{65e5}'\r\n  foo()\r\nend\r\n"
        ))));
        // At top level the UTF-8 text is decoded as Shift_JIS once more.
        assert!(!verifies(&sjis(&format!(
            "{head}x = '\u{65e5}\u{672c}'\nfoo()\n"
        ))));
        assert!(verifies(&sjis(&format!(
            "{head}# \u{65e5}\u{672c}\nfoo()\n"
        ))));
    }

    /// (candidate starts, raising call starts) for `src`.
    fn candidates(src: &str) -> (Vec<usize>, Vec<usize>) {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let index = crate::source::LineIndex::new(src.as_bytes());
        let cfg = super::Configured {
            allowed_methods: vec![],
            patterns: vec![],
            safe: true,
            parser: P34,
        };
        let comment_lines = std::collections::HashSet::new();
        let mut f = super::Finder {
            cfg: &cfg,
            index: &index,
            comment_lines: &comment_lines,
            stack: vec![],
            items: vec![],
            errors: vec![],
        };
        let root = result.node();
        let nodes = crate::cops::nodes::NodeIndex::build(&root);
        f.run(&nodes);
        (f.items.iter().map(|i| i.begin).collect(), f.errors)
    }

    /// `variable_in_mass_assignment?` raises on an anonymous splat it
    /// reaches before a match (`any?` stops at the first one).
    #[test]
    fn anonymous_splat_in_masgn_raises() {
        for (src, items, errors) in [
            ("a, * = b()\n", vec![], vec![7]),
            ("b, * = b()\n", vec![], vec![]),
            ("*, b = b()\n", vec![], vec![7]),
            ("x, (y, *) = b()\n", vec![], vec![12]),
            ("(a, *), c = c()\n", vec![], vec![12]),
            ("a, (*) = b()\n", vec![], vec![9]),
            ("a[0], * = b()\n", vec![], vec![10]),
            ("A::B, * = b()\n", vec![], vec![10]),
            ("a, * = [b(), c()]\n", vec![], vec![8, 13]),
            ("b = (a, * = b())\n", vec![], vec![12]),
            ("a, * = (b = b())\n", vec![], vec![]),
            ("a, * = x.b()\n", vec![10], vec![]),
            ("a, * = Foo()\n", vec![], vec![]),
            ("a, *b = c()\n", vec![9], vec![]),
            ("a, = b()\n", vec![6], vec![]),
        ] {
            assert_eq!(candidates(src), (items, errors), "{src}");
        }
    }
}
