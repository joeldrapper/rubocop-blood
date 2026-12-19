//! `Style/ClassEqualityComparison`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) for `==`,
//! `equal?` and `eql?`, skips sends whose nearest `def`/`defs` ancestor's
//! name is allowed (`AllowedMethods`/`AllowedPatterns`), and matches
//!
//! ```text
//! (send
//!   {$(send _ :class) (send $(send _ :class) #class_name_method?)}
//!   {:== :equal? :eql?} $_)
//! ```
//!
//! Parser-vs-Prism mapping:
//!
//! * A Parser `send` is a `CallNode` without `&.` (that is a `csend`, which
//!   neither the outer pattern nor its inner `send`s match). A call with a
//!   literal block is a Parser `block` wrapping the send, so as the receiver
//!   it is no `send`; the outer send itself still matches, and its
//!   `source_range` ends before the block ([`util::send_range`]).
//! * Parser's arguments include a `&blk` block pass (Prism's
//!   `CallNode#block`): `(send _ :class)` needs no arguments at all, and
//!   `$_` is exactly one argument, which may be the block pass.
//! * `each_ancestor(:any_def)` is the innermost enclosing `DefNode`;
//!   `each_ancestor(:class, :module)` counts `ClassNode`/`ModuleNode` (not
//!   `SingletonClassNode`, Parser's `sclass`), including a class's constant
//!   path and superclass.
//! * `dstr_type?`: an `InterpolatedStringNode`, except a `<<~` heredoc
//!   without interpolation whose lines continuations join into one (Prism
//!   splits it there, Parser lexes one `str`); or a `StringNode` that Parser
//!   splits into one `str` per source line (multi-line literals and
//!   heredocs) or, empty (`%q()`, an empty heredoc), makes an empty `dstr`
//!   ([`multiline_literal`]). `str_type?`: any other string node, or
//!   `__FILE__` (`SourceFileNode`, a `str` literal in Parser).
//! * `class_node.receiver` is rubocop-ast's: a send's/csend's receiver, a
//!   `block`/`numblock`/`itblock`'s call receiver (not a lambda's or
//!   `super`'s), a `defs`'s receiver; `method_name` is then the call's or the
//!   def's name. `variable?` is `lvar`/`ivar`/`cvar`/`gvar` (Prism's
//!   local/instance/class/global variable reads; `$1`/`$&` are not), and
//!   `call_type?` a `CallNode`, except that under parser_whitequark `- 1`
//!   (sign, space, numeric) is one numeric literal.
//! * `source` is Parser's buffer text: UTF-8, CRLF as LF.
//!
//! The correction is one `replace` of the offense range, made only when a
//! class name is known; an empty name (`x.class.name == ''`) is truthy and
//! gives `instance_of?()`, as upstream does.

use super::mixins::allowed_methods::AllowedMethods;
use super::nodes::{Kind, NodeIndex};
use super::util;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, InterpolatedStringNode, Node, StringNode};

pub const COP_NAME: &str = "Style/ClassEqualityComparison";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassEqualityComparison),
    notes: "0 diffs on the spec corpus, 10 real-world trees, AllowedMethods/AllowedPatterns/IgnoredMethods variants and adversarial inputs (Ruby 2.7 and 3.4, CRLF, heredocs, empty and multi-line literals, block-pass, literal blocks, csend); -a/-A autocorrect 0 diffs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ClassEqualityComparison;

const CLASS_NAME_METHODS: &[&[u8]] = &[b"name", b"to_s", b"inspect"];

pub struct Config {
    allowed: AllowedMethods,
    /// parser_whitequark folds `- 1` into a numeric literal.
    whitequark: bool,
}

impl super::NativeCop for ClassEqualityComparison {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Config {
            allowed: AllowedMethods::from_config(cop_config)?,
            whitequark: config.parser_engine() != "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, nodes: &NodeIndex<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        source,
        cfg,
        defs: vec![],
        class_depth: 0,
        offenses: vec![],
    };
    for (id, node) in nodes.calls() {
        if !matches!(node.name().as_slice(), b"==" | b"equal?" | b"eql?") {
            continue;
        }
        // The innermost enclosing `def` and whether any `class`/`module`
        // encloses the call, as the old walk's stack held them.
        v.defs.clear();
        v.class_depth = 0;
        for a in nodes.ancestors(id) {
            match nodes.kind(a) {
                Kind::DefNode if v.defs.is_empty() => {
                    let def = nodes.node(a).as_def_node().expect("a DefNode");
                    let name = String::from_utf8_lossy(def.name().as_slice());
                    v.defs.push(cfg.allowed.allowed(&name));
                }
                Kind::ClassNode | Kind::ModuleNode => v.class_depth += 1,
                _ => {}
            }
        }
        v.on_send(&node);
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    /// The innermost enclosing `def`, if any: whether its name is allowed.
    defs: Vec<bool>,
    /// Enclosing `class`/`module` nodes.
    class_depth: usize,
    offenses: Vec<Offense>,
}

/// A Parser `send` (no `&.`, no literal block).
fn is_send(call: &CallNode<'_>) -> bool {
    !call
        .call_operator_loc()
        .is_some_and(|l| l.as_slice() == b"&.")
        && util::literal_block(call).is_none()
}

/// `(send _ :class)`.
fn class_send<'pr>(node: Option<Node<'pr>>) -> Option<CallNode<'pr>> {
    let call = node?.as_call_node()?;
    (is_send(&call)
        && call.name().as_slice() == b"class"
        && util::parser_args(call.arguments(), call.block()).is_empty())
    .then_some(call)
}

/// Whether Parser splits a string literal into a `dstr` of one `str` per
/// source line, on the raw source: as `util::parser_sexp` decides it, except
/// that a backslash before a CRLF is a line continuation too (Parser reads
/// the CRLF-normalized buffer) and an empty literal other than `''`/`""` is
/// an empty `dstr`.
fn multiline_literal(n: &StringNode<'_>) -> bool {
    let opening = n.opening_loc().map(|l| l.as_slice());
    let content = n.content_loc().as_slice();
    // An empty `%q()`/`%()`/heredoc has no content token: `(dstr)`.
    if content.is_empty() {
        return !matches!(opening, Some(b"'" | b"\""));
    }
    let heredoc = opening.and_then(|o| o.strip_prefix(b"<<"));
    if heredoc.is_some_and(|o| o.first() == Some(&b'~')) {
        let lines = |s: &[u8]| s.split_inclusive(|&b| b == b'\n').count();
        return lines(content) > 1 && lines(content) == lines(n.unescaped());
    }
    let plain = match heredoc {
        Some(o) => o.contains(&b'\''),
        None => opening.is_some_and(|o| o.starts_with(b"'") || o.starts_with(b"%q")),
    };
    let mut backslashes = 0;
    for (i, &b) in content.iter().enumerate() {
        if b == b'\n' && i + 1 < content.len() && (plain || backslashes % 2 == 0) {
            return true;
        }
        if b == b'\r' && content.get(i + 1) == Some(&b'\n') {
            continue;
        }
        backslashes = if b == b'\\' { backslashes + 1 } else { 0 };
    }
    false
}

/// A `<<~` heredoc without interpolation that Prism splits into parts but
/// whose lines are all joined by line continuations: Parser lexes one
/// `str` for it (`string_compose` collapses a single part).
fn joined_squiggly_heredoc(src: &[u8], n: &InterpolatedStringNode<'_>) -> bool {
    // `<<~'X'` has no line continuations.
    if !n
        .opening_loc()
        .is_some_and(|l| l.as_slice().starts_with(b"<<~") && !l.as_slice().contains(&b'\''))
    {
        return false;
    }
    let parts: Vec<Node<'_>> = n.parts().iter().collect();
    if parts.iter().any(|p| p.as_string_node().is_none()) {
        return false;
    }
    let (Some(first), Some(last)) = (parts.first(), parts.last()) else {
        return false;
    };
    let content = &src[first.location().start() as usize..last.location().end() as usize];
    let mut backslashes = 0;
    for (i, &b) in content.iter().enumerate() {
        if b == b'\n' && i + 1 < content.len() && backslashes % 2 == 0 {
            return false;
        }
        if b == b'\r' && content.get(i + 1) == Some(&b'\n') {
            continue;
        }
        backslashes = if b == b'\\' { backslashes + 1 } else { 0 };
    }
    true
}

/// Whether the outer send's receiver is the `name`/`to_s`/`inspect` form
/// (`class_name_method?(node.children.first.method_name)`).
fn class_name_method(name: &[u8]) -> bool {
    CLASS_NAME_METHODS.contains(&name)
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if !matches!(node.name().as_slice(), b"==" | b"equal?" | b"eql?") {
            return;
        }
        if self.defs.last() == Some(&true) {
            return;
        }
        // The outer send may carry a literal block (Parser wraps it).
        if node
            .call_operator_loc()
            .is_some_and(|l| l.as_slice() == b"&.")
        {
            return;
        }
        let args = util::parser_args(node.arguments(), node.block());
        let [class_node] = &args[..] else {
            return;
        };
        let Some(outer_receiver) = node.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        let (receiver_node, name_form) = if let Some(c) = class_send(node.receiver()) {
            (c, false)
        } else if is_send(&outer_receiver)
            && class_name_method(outer_receiver.name().as_slice())
            && util::parser_args(outer_receiver.arguments(), outer_receiver.block()).is_empty()
        {
            match class_send(outer_receiver.receiver()) {
                Some(c) => (c, true),
                None => return,
            }
        } else {
            return;
        };
        if self.dstr(class_node) {
            return;
        }

        let begin = receiver_node
            .message_loc()
            .expect("`class` selector")
            .start() as usize;
        let end = util::send_range(node).1;
        let class_name = self.class_name(class_node, name_form);
        let class_argument = class_name
            .as_ref()
            .map_or(String::new(), |n| format!("({n})"));
        let message = format!("Use `instance_of?{class_argument}` instead of comparing classes.");
        let edits = class_name.map(|_| {
            vec![Edit {
                begin,
                end,
                replacement: format!("instance_of?{class_argument}").into_bytes(),
                replacement_json: None,
            }]
        });
        self.offenses.push(util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            edits,
        ));
    }

    /// `node.source`.
    fn text(&self, node: &Node<'_>) -> String {
        let loc = node.location();
        self.source
            .text(loc.start() as usize, loc.end() as usize)
            .into_owned()
    }

    /// `dstr_type?`.
    fn dstr(&self, node: &Node<'_>) -> bool {
        node.as_interpolated_string_node()
            .is_some_and(|n| !joined_squiggly_heredoc(&self.source.raw, &n))
            || node.as_string_node().is_some_and(|n| multiline_literal(&n))
    }

    /// `str_type?` (after `dstr_type?` was ruled out).
    fn str(&self, node: &Node<'_>) -> bool {
        node.as_string_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_interpolated_string_node().is_some()
    }

    fn class_name(&self, class_node: &Node<'_>, name_form: bool) -> Option<String> {
        if !name_form {
            // `var.class == 'Foo'` has no valid `instance_of?` rewrite.
            if self.str(class_node) {
                return None;
            }
            return Some(self.text(class_node));
        }

        if let Some((receiver, method)) = self.receiver_and_method(class_node)
            && class_name_method(&method)
        {
            return Some(self.text(&receiver));
        }

        if self.str(class_node) {
            return Some(self.string_class_name(class_node));
        }
        if self.unable_to_determine_type(class_node) {
            return None;
        }
        Some(self.text(class_node))
    }

    /// rubocop-ast's `receiver` (when non-nil) with the node's `method_name`.
    fn receiver_and_method<'pr>(&self, node: &Node<'pr>) -> Option<(Node<'pr>, Vec<u8>)> {
        if let Some(call) = node.as_call_node() {
            if self.cfg.whitequark && util::signed_numeric(&call).is_some() {
                return None;
            }
            // A csend's receiver too; a call with a literal block is a Parser
            // `block`, whose receiver is its call's.
            return call
                .receiver()
                .map(|r| (r, call.name().as_slice().to_vec()));
        }
        if let Some(def) = node.as_def_node() {
            return def.receiver().map(|r| (r, def.name().as_slice().to_vec()));
        }
        None
    }

    fn string_class_name(&self, class_node: &Node<'_>) -> String {
        let mut value: String = self
            .text(class_node)
            .chars()
            .filter(|&c| c != '"' && c != '\'')
            .collect();
        // Avoid `::::Foo` when the name is already fully qualified.
        if self.class_depth > 0 && !value.starts_with("::") {
            value.insert_str(0, "::");
        }
        value
    }

    /// `class_node.variable? || class_node.call_type?`.
    fn unable_to_determine_type(&self, node: &Node<'_>) -> bool {
        node.as_local_variable_read_node().is_some()
            || node.as_instance_variable_read_node().is_some()
            || node.as_class_variable_read_node().is_some()
            || node.as_global_variable_read_node().is_some()
            || node.as_it_local_variable_read_node().is_some()
            || node.as_call_node().is_some_and(|c| {
                !(self.cfg.whitequark && util::signed_numeric(&c).is_some())
                    && util::literal_block(&c).is_none()
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg() -> Config {
        Config {
            allowed: AllowedMethods::default(),
            whitequark: true,
        }
    }

    /// (offense source, message, correction) for each offense.
    fn run(src: &str) -> Vec<(String, String, Option<String>)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(&file, &NodeIndex::build(&result.node()), &cfg());
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let fix = o.correctable.then(|| {
                    let mut out = src.as_bytes().to_vec();
                    for e in o.edits.iter().rev() {
                        out.splice(e.begin..e.end, e.replacement.iter().copied());
                    }
                    String::from_utf8(out).unwrap()
                });
                (src[o.begin..o.end].to_string(), o.message.clone(), fix)
            })
            .collect()
    }

    #[test]
    fn registers_and_corrects() {
        assert_eq!(
            run("var.class == Date\n"),
            [(
                "class == Date".into(),
                "Use `instance_of?(Date)` instead of comparing classes.".into(),
                Some("var.instance_of?(Date)\n".into())
            )]
        );
        assert_eq!(
            run("module Foo\n  bar.class.name == 'Bar'\nend\n")[0].2,
            Some("module Foo\n  bar.instance_of?(::Bar)\nend\n".into())
        );
        assert_eq!(
            run("var.class.name == Date.name\n")[0].1,
            "Use `instance_of?(Date)` instead of comparing classes."
        );
        assert_eq!(run("var.class.eql?(Date) { }\n")[0].0, "class.eql?(Date)");
        // An empty name is truthy upstream.
        assert_eq!(
            run("var.class.name == ''\n")[0].1,
            "Use `instance_of?()` instead of comparing classes."
        );
    }

    #[test]
    fn uncorrectable() {
        for src in [
            "var.class == 'Date'\n",
            "var.class.name == class_name\n",
            "var.class.name == @class_name\n",
            "var.class.name == obj&.class_name\n",
        ] {
            let offs = run(src);
            assert_eq!(offs.len(), 1, "{src}");
            assert_eq!(offs[0].2, None, "{src}");
            assert_eq!(
                offs[0].1,
                "Use `instance_of?` instead of comparing classes."
            );
        }
    }

    #[test]
    fn no_offense() {
        for src in [
            "var.instance_of?(Date)\n",
            "var.class.name == \"S#{x}\"\n",
            "var.class.name == \"a\nb\"\n",
            "var&.class == Date\n",
            "var.class&.==(Date)\n",
            "var.class { } == Date\n",
            "var.class.eql?(A, B)\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn crlf_continuation_is_str() {
        assert_eq!(run("var.class.name == \"a\\\r\nb\"\r\n").len(), 1);
        assert!(run("var.class.name == 'a\r\nb'\r\n").is_empty());
    }
}
