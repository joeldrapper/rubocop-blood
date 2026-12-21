//! `Style/RedundantInterpolation`, matched on Prism's AST.
//!
//! Upstream's `on_dstr` looks at every Parser `dstr` whose only child is an
//! interpolation. In Prism that is an `InterpolatedStringNode` with one
//! `EmbeddedStatementsNode` (Parser `begin`) or `EmbeddedVariableNode`
//! (`ivar`/`cvar`/`gvar`/`nth_ref`/`back_ref`) part, once the content parts
//! Parser does not emit are left out: a part that is only line
//! continuations (`"#{a}\` + newline + `"`) is an empty `StringNode` in
//! Prism and nothing in Parser. A heredoc always ends with a newline part,
//! so it never qualifies.
//!
//! `implicit_concatenation?` (parent `dstr`) is a part of another
//! `InterpolatedStringNode` (`"#{a}" "b"`), and `embedded_in_percent_array?`
//! an element of a `%W[]` `ArrayNode`. An interpolated string nested in an
//! interpolation has a `begin` parent and is checked.
//!
//! `void_value?` walks Parser's shapes rebuilt from Prism's:
//! `ParenthesesNode` and a statements list are `begin` (its last child),
//! `BeginNode` is `kwbegin` holding an `ensure` and/or `rescue`,
//! `RescueModifierNode` a `rescue` with one `resbody`, `IfNode`/`UnlessNode`
//! an `if`. `match_pattern_type?` is only `=>` (`MatchRequiredNode`); `in`
//! (`match_pattern_p`) is never void.
//!
//! The corrections are upstream's replacements, including its quirks:
//! a setter (`"#{a.b = 1}"`) becomes `a.b(1).to_s`, and a comment or
//! whitespace inside `#{ }` of a single variable or call is removed.
//! Safe-navigation and block calls (`"#{a&.b 1}"`, `"#{a.b { }}"`) are not
//! Parser `send`s, so they get the `(...).to_s` correction, not the
//! single-call one.
//! The copied variable name (`"#@ä"`) goes through
//! [`SourceFile::buffer_bytes`], so a non-UTF-8 source is transcoded like
//! Parser's range source.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ArrayNode, CallNode, ElseNode, EmbeddedStatementsNode, InterpolatedStringNode, Location, Node,
    RescueNode, StatementsNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/RedundantInterpolation";

const MSG: &str = "Prefer `to_s` over string interpolation.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantInterpolation),
    notes: "0 diffs: spec corpus (31), 10 real-world runs (1090), SafeAutoCorrect/AutoCorrect/Safe variants, TargetRubyVersion 2.7/3.4 edge cases (void values, setters, line continuations, `%W`, concatenation, heredocs), ISO-8859-1/Shift_JIS/UTF-8 LF+CRLF; difftest -a/-A and spec -A byte-identical",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantInterpolation;

impl super::NativeCop for RedundantInterpolation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Offense#correction_safe` is `safe_autocorrect?`:
        // `cop_config.fetch('Safe', true) && cop_config.fetch('SafeAutoCorrect', true)`
        // (`SafeAutoCorrect: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            ruby30: config.target_ruby_version() >= 3.0,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    /// `target_ruby_version >= 3.0`: `=>` is a void value.
    ruby30: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(file.source, file.nodes(), self.ruby30);
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

fn check(source: &SourceFile, nodes: &super::nodes::NodeIndex<'_>, ruby30: bool) -> Vec<Offense> {
    let mut checker = Checker {
        source,
        ruby30,
        skip: HashSet::new(),
        offenses: vec![],
    };
    use super::nodes::Kind;
    for id in nodes.ids_of_any(&[Kind::InterpolatedStringNode, Kind::ArrayNode]) {
        let node = nodes.node(id);
        if let Some(n) = node.as_interpolated_string_node() {
            checker.on_interpolated_string_node(&n);
        } else if let Some(n) = node.as_array_node() {
            checker.on_array_node(&n);
        }
    }
    checker.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    ruby30: bool,
    /// `InterpolatedStringNode`s whose Parser parent is a `dstr` or a
    /// `%W` array, by range.
    skip: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn edit(begin: usize, end: usize, replacement: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: replacement.as_bytes().to_vec(),
        replacement_json: None,
    }
}

/// `MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// The one Parser child of the string, if it has exactly one. An empty
/// content part with a line continuation in it is not a child (Parser
/// emits no `str` for `"#{a}\` + newline + `"`, nor for `\u{}` next to a
/// line continuation), while one that is only empty escapes (`"#{a}\u{}"`)
/// is.
fn single_part<'pr>(node: &InterpolatedStringNode<'pr>) -> Option<Node<'pr>> {
    let mut parts = node.parts().iter().filter(|p| {
        p.as_string_node().is_none_or(|s| {
            s.opening_loc().is_some()
                || !s.unescaped().is_empty()
                || !line_continuation(s.content_loc().as_slice())
        })
    });
    let first = parts.next()?;
    parts.next().is_none().then_some(first)
}

/// Whether `content` holds a backslash-newline (in an empty value, always a
/// line continuation).
fn line_continuation(content: &[u8]) -> bool {
    content
        .windows(2)
        .enumerate()
        .any(|(i, w)| w[0] == b'\\' && (w[1] == b'\n' || content[i + 1..].starts_with(b"\r\n")))
}

/// A Parser `variable?` or `reference?` node.
fn variable(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableReadNode { .. }
            | Node::ItLocalVariableReadNode { .. }
            | Node::InstanceVariableReadNode { .. }
            | Node::ClassVariableReadNode { .. }
            | Node::GlobalVariableReadNode { .. }
            | Node::BackReferenceReadNode { .. }
            | Node::NumberedReferenceReadNode { .. }
    )
}

/// A Parser `send` (not `csend`, not a call with a block literal).
fn send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(call)
}

/// Parser's first argument of a `send`: Prism's arguments, then a block
/// argument.
fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(arg) = call.arguments().and_then(|a| a.arguments().iter().next()) {
        return Some(arg);
    }
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
}

impl Checker<'_> {
    // ---- void_value? ----------------------------------------------------

    fn void_value(&self, node: Option<&Node<'_>>) -> bool {
        let Some(node) = node else {
            return false;
        };
        match node {
            Node::ReturnNode { .. }
            | Node::BreakNode { .. }
            | Node::NextNode { .. }
            | Node::RedoNode { .. }
            | Node::RetryNode { .. } => true,
            Node::MatchRequiredNode { .. } => self.ruby30,
            // `begin`: its last child.
            Node::ParenthesesNode { .. } => match node.as_parentheses_node().unwrap().body() {
                None => false,
                Some(body) => match body.as_statements_node() {
                    Some(s) => self.void_body(Some(s)),
                    None => self.void_value(Some(&body)),
                },
            },
            Node::StatementsNode { .. } => self.void_body(node.as_statements_node()),
            Node::BeginNode { .. } => self.void_kwbegin(&node.as_begin_node().unwrap()),
            Node::IfNode { .. } => {
                let n = node.as_if_node().unwrap();
                let else_branch = match n.subsequent() {
                    None => false,
                    Some(s) => match s.as_else_node() {
                        Some(e) => self.void_else(Some(e)),
                        None => self.void_value(Some(&s)),
                    },
                };
                self.void_body(n.statements()) && else_branch
            }
            Node::UnlessNode { .. } => {
                let n = node.as_unless_node().unwrap();
                self.void_body(n.statements()) && self.void_else(n.else_clause())
            }
            Node::RescueModifierNode { .. } => {
                let n = node.as_rescue_modifier_node().unwrap();
                self.void_value(Some(&n.expression()))
                    && self.void_value(Some(&n.rescue_expression()))
            }
            _ => false,
        }
    }

    /// A body as Parser builds it (nil, the node, or a `begin`); all three
    /// come down to its last statement.
    fn void_body(&self, body: Option<StatementsNode<'_>>) -> bool {
        let last = body.and_then(|s| s.body().iter().last());
        self.void_value(last.as_ref())
    }

    fn void_else(&self, e: Option<ElseNode<'_>>) -> bool {
        self.void_body(e.and_then(|e| e.statements()))
    }

    /// `kwbegin`: its last child is the `ensure`, else the `rescue`, else
    /// the last statement.
    fn void_kwbegin(&self, n: &ruby_prism::BeginNode<'_>) -> bool {
        if let Some(ensure) = n.ensure_clause() {
            // `void_value?(node.children.first) || void_value?(node.branch)`
            let first = match n.rescue_clause() {
                Some(r) => self.void_rescue(n, r),
                None => self.void_body(n.statements()),
            };
            return first || self.void_body(ensure.statements());
        }
        match n.rescue_clause() {
            Some(r) => self.void_rescue(n, r),
            None => self.void_body(n.statements()),
        }
    }

    /// `rescue_void_value?`.
    fn void_rescue(&self, n: &ruby_prism::BeginNode<'_>, first: RescueNode<'_>) -> bool {
        if !self.void_body(n.statements()) {
            return false;
        }
        if let Some(e) = n.else_clause() {
            return self.void_else(Some(e));
        }
        let mut resbody = Some(first);
        while let Some(r) = resbody {
            if !self.void_body(r.statements()) {
                return false;
            }
            resbody = r.subsequent();
        }
        true
    }

    // ---- the cop --------------------------------------------------------

    fn on_dstr(&mut self, node: &InterpolatedStringNode<'_>) {
        let (begin, end) = range(&node.location());
        if self.skip.contains(&(begin, end)) {
            return;
        }
        let Some(part) = single_part(node) else {
            return;
        };
        let edits = if let Some(var) = part.as_embedded_variable_node() {
            // `autocorrect_variable_interpolation`
            let (vb, ve) = range(&var.variable().location());
            let mut replacement = vec![];
            self.source.buffer_bytes(vb, ve, &mut replacement);
            replacement.extend_from_slice(b".to_s");
            vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]
        } else if let Some(emb) = part.as_embedded_statements_node() {
            let stmts = emb.statements();
            let last = stmts.as_ref().and_then(|s| s.body().iter().last());
            if self.void_value(last.as_ref()) {
                return;
            }
            let only = stmts.as_ref().and_then(|s| {
                let body = s.body();
                (body.len() == 1).then(|| body.iter().next()).flatten()
            });
            match only.filter(|c| {
                variable(c)
                    || send(c).is_some_and(|s| !OPERATOR_METHODS.contains(&s.name().as_slice()))
            }) {
                Some(var) => single_variable_edits(node, &var),
                None => other_edits(node, &emb),
            }
        } else {
            return;
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: true,
            edits,
            ..Default::default()
        });
    }
}

/// `autocorrect_single_variable_interpolation`.
fn single_variable_edits(node: &InterpolatedStringNode<'_>, var: &Node<'_>) -> Vec<Edit> {
    let (begin, end) = range(&node.location());
    let (vb, ve) = range(&var.location());
    let mut edits = vec![edit(begin, vb, "")];
    let mut suffix = ".to_s";
    // `require_parentheses?`: a `send` with arguments, not parenthesized.
    if let Some(call) = send(var)
        && let Some(arg) = first_argument(&call)
        && !call.opening_loc().is_some_and(|o| o.as_slice() == b"(")
        && let Some(selector) = call.message_loc()
    {
        edits.push(edit(
            selector.end() as usize,
            arg.location().start() as usize,
            "(",
        ));
        suffix = ").to_s";
    }
    edits.push(edit(ve, end, suffix));
    edits
}

/// `autocorrect_other`.
fn other_edits(node: &InterpolatedStringNode<'_>, emb: &EmbeddedStatementsNode<'_>) -> Vec<Edit> {
    // Only a heredoc, a `%W` element or a concatenated string lacks
    // `loc.begin`/`loc.end`, and none of them gets here.
    let (Some(open), Some(close)) = (node.opening_loc(), node.closing_loc()) else {
        return vec![];
    };
    let (ob, oe) = range(&open);
    let (cb, ce) = range(&close);
    let (eob, eoe) = range(&emb.opening_loc());
    let (ecb, ece) = range(&emb.closing_loc());
    vec![
        edit(ob, oe, ""),
        edit(eob, eoe, "("),
        edit(ecb, ece, ").to_s"),
        edit(cb, ce, ""),
    ]
}

impl Checker<'_> {
    fn on_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'_>) {
        self.on_dstr(node);
        for part in node.parts().iter() {
            if let Some(s) = part.as_interpolated_string_node() {
                self.skip.insert(range(&s.location()));
            }
        }
    }

    fn on_array_node(&mut self, node: &ArrayNode<'_>) {
        if node
            .opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"%"))
        {
            for element in node.elements().iter() {
                if let Some(s) = element.as_interpolated_string_node() {
                    self.skip.insert(range(&s.location()));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cops::NativeCop;

    fn run(src: &str, ruby30: bool) -> Vec<Offense> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(
            &file,
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            ruby30,
        );
        crate::offense::sort(&mut offs);
        offs
    }

    /// The offending sources, with `src` inside a `rescue` in a loop in a
    /// method (where every jump is valid).
    fn offenses(src: &str) -> Vec<String> {
        let src = &format!("def m\nloop do\nbegin\nrescue\n{src}end\nend\nend\n");
        run(src, true)
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    fn corrected(src: &str) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src, true).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    #[test]
    fn name() {
        assert_eq!(RedundantInterpolation.name(), COP_NAME);
    }

    #[test]
    fn corrections() {
        for (src, fixed) in [
            ("\"#{1 + 1}\"\n", "(1 + 1).to_s\n"),
            ("%Q(#{1 + 1; 2})\n", "(1 + 1; 2).to_s\n"),
            ("\"#@var\"\n", "@var.to_s\n"),
            ("\"#$1\"\n", "$1.to_s\n"),
            ("\"#{@var}\"\n", "@var.to_s\n"),
            ("\"#{ foo }\"\n", "foo.to_s\n"),
            ("\"#{foo.bar 1, 2}\"\n", "foo.bar(1, 2).to_s\n"),
            ("\"#{foo &b}\"\n", "foo(&b).to_s\n"),
            ("\"#{foo(1)}\"\n", "foo(1).to_s\n"),
            ("\"#{a.b = 1}\"\n", "a.b(1).to_s\n"),
            ("\"#{a&.b 1}\"\n", "(a&.b 1).to_s\n"),
            ("\"#{!a}\"\n", "(!a).to_s\n"),
            ("\"#{}\"\n", "().to_s\n"),
            ("\"#{a}\\\n\"\n", "a.to_s\n"),
            ("\"#{a}\\\r\n\"\r\n", "a.to_s\r\n"),
            ("\"#{a}\\u{}\\\n\"\n", "a.to_s\n"),
        ] {
            assert_eq!(corrected(src), fixed, "{src:?}");
        }
    }

    #[test]
    fn skipped() {
        for src in [
            "\"#{a}\" \"b\"\n",
            "%W[#{a}]\n",
            "\"a#{b}\"\n",
            "\"#{a}#{b}\"\n",
            "\"#{a}\\u{}\"\n",
            "\"\\u{ }#{a}\"\n",
            "<<~X\n  #{a}\nX\n",
            "\"#{return}\"\n",
            "\"#{a; break}\"\n",
            "\"#{(next)}\"\n",
            "\"#{c ? redo : retry}\"\n",
            "\"#{if c then return elsif d then break else next end}\"\n",
            "\"#{unless c then return else break end}\"\n",
            "\"#{begin; return; rescue; next; end}\"\n",
            "\"#{begin; return; rescue; a; else; next; end}\"\n",
            "\"#{begin; a; ensure; return; end}\"\n",
            "\"#{return rescue next}\"\n",
            "\"#{a => b}\"\n",
        ] {
            assert_eq!(offenses(src), Vec::<String>::new(), "{src:?}");
        }
    }

    #[test]
    fn not_void() {
        for src in [
            "\"#{return if c}\"\n",
            "\"#{begin; return; rescue; a; end}\"\n",
            "\"#{begin; return; rescue; next; else; end}\"\n",
            "\"#{a in b}\"\n",
            "\"#{(return; a)}\"\n",
            "[\"#{a}\"]\n",
            "\"#{\"#{a}\"}\"\n",
        ] {
            assert!(!offenses(src).is_empty(), "{src:?}");
        }
        assert_eq!(run("\"#{a => b}\"\n", false).len(), 1);
        assert_eq!(run("\"#{a => b}\"\n", true).len(), 0);
        assert_eq!(offenses("\"#{\"#{a}\"}\"\n").len(), 2);
    }
}
