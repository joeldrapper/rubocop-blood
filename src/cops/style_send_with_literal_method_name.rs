//! `Style/SendWithLiteralMethodName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` named
//! `public_send`, `send` or `__send__` (the last two only when `AllowSend`
//! is falsy) whose first argument is a `sym` or `str` whose value is a
//! plain method name (`/\A[a-zA-Z_][a-zA-Z0-9_]*[!?]?\z/`, not a reserved
//! word). Parser-vs-Prism mapping:
//!
//! * `sym` = Prism `SymbolNode` (`:foo`, `:"foo"`, `%s(foo)`); `str` =
//!   Prism `StringNode` (`'foo'`, `"foo"`, `%q()`, `?a`, a `\`-newline
//!   continuation). Adjacent literals, interpolation and multi-line
//!   single-quoted strings are `dstr`/`dsym` in Parser and interpolated
//!   nodes in Prism. Heredocs and `__FILE__` never match the pattern.
//! * The value is the unescaped literal; the pattern only admits ASCII, so
//!   the `valid_encoding?` guard reduces to "matches the pattern".
//! * Quirk reproduced: `RESERVED_WORDS` are symbols, so only a *symbol*
//!   reserved word is skipped: `obj.public_send('end')` is reported.
//! * Parser's arguments include a block-pass, which Prism keeps in `block`;
//!   it counts for `arguments.one?` and can be the second argument.
//! * The offense runs from the selector to the end of the `send` node
//!   (without a literal block, with a block-pass).
//!
//! Autocorrection: with one argument, the offense range becomes the method
//! name; otherwise the selector does, and the range from the first
//! argument to the second is removed.

use super::util::{offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/SendWithLiteralMethodName";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SendWithLiteralMethodName),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (corpus + spec mini corpus + fixtures); fixtures for AllowSend true/false/nil/0/\"false\"/absent, TargetRubyVersion 2.6/3.4, csend, cbase receiver, block-pass/anonymous &/.../splat/kwargs args, literal/_1/it blocks, sym/dsym/str/%s/%q/?a/escaped/continued/adjacent/heredoc/__FILE__ args, reserved words as sym vs str (str reported, upstream quirk), non-ASCII names, directives, CRLF, encoding binary/iso-8859-1.",
};

pub struct SendWithLiteralMethodName;

struct Configured {
    allow_send: bool,
}

const RESERVED_WORDS: &[&[u8]] = &[
    b"BEGIN",
    b"END",
    b"alias",
    b"and",
    b"begin",
    b"break",
    b"case",
    b"class",
    b"def",
    b"defined?",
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

impl super::NativeCop for SendWithLiteralMethodName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `!!cop_config['AllowSend']`
        let allow_send = cop_config.get("AllowSend").is_some_and(|v| v.truthy());
        Ok(Box::new(Configured { allow_send }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), self.allow_send, file.source.raw.len())
    }
}

fn check(root: &Node<'_>, allow_send: bool, len: usize) -> Vec<Offense> {
    let mut v = Checker {
        allow_send,
        len,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker {
    allow_send: bool,
    /// The source's length, for correctors.
    len: usize,
    offenses: Vec<Offense>,
}

/// `METHOD_NAME_PATTERN.match?`.
fn matches_pattern(name: &[u8]) -> bool {
    let body = match name.last() {
        Some(b'!' | b'?') => &name[..name.len() - 1],
        _ => name,
    };
    match body.split_first() {
        Some((first, rest)) => {
            (first.is_ascii_alphabetic() || *first == b'_')
                && rest.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        }
        None => false,
    }
}

impl Checker {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        if !matches!(name, b"public_send" | b"send" | b"__send__") {
            return;
        }
        if self.allow_send && name != b"public_send" {
            return;
        }
        // Parser's arguments: Prism's arguments, then a block-pass.
        let mut args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        let Some(first) = args.first() else { return };
        let (value, is_sym) = if let Some(s) = first.as_symbol_node() {
            (s.unescaped().to_vec(), true)
        } else if let Some(s) = first.as_string_node() {
            (s.unescaped().to_vec(), false)
        } else {
            return;
        };
        let Some(selector) = node.message_loc() else {
            return;
        };
        if !matches_pattern(&value) || (is_sym && RESERVED_WORDS.contains(&value.as_slice())) {
            return;
        }
        let begin = selector.start() as usize;
        let end = send_range(node).1;
        let edits = if args.len() == 1 {
            vec![Edit {
                begin,
                end,
                replacement: value.clone(),
                replacement_json: None,
            }]
        } else {
            vec![
                Edit {
                    begin,
                    end: selector.end() as usize,
                    replacement: value.clone(),
                    replacement_json: None,
                },
                Edit {
                    begin: first.location().start() as usize,
                    end: args[1].location().start() as usize,
                    replacement: vec![],
                    replacement_json: None,
                },
            ]
        };
        // `first_argument.value`: a `sym`'s is a Symbol, which upstream
        // passes to `corrector.replace` as it is.
        let corrector = is_sym
            .then(|| super::util::symbol_corrector(self.len, &edits, |e| !e.replacement.is_empty()))
            .flatten();
        let method_name = String::from_utf8(value).expect("ASCII method name");
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `{method_name}` method call directly instead."),
            begin,
            end,
            Some(edits),
        );
        o.corrector = corrector;
        self.offenses.push(o);
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, allow_send: bool) -> Vec<(usize, usize, String)> {
        let parse = ruby_prism::parse(src.as_bytes());
        check(&parse.node(), allow_send, src.len())
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect()
    }

    #[test]
    fn registers() {
        assert_eq!(
            run("obj.public_send(:foo, &b) { }", true),
            vec![(4, 25, "Use `foo` method call directly instead.".into())]
        );
        assert_eq!(run("obj.public_send('end')", true).len(), 1);
        assert_eq!(run("obj.send(?a)", false).len(), 1);
    }

    #[test]
    fn ignores() {
        for src in [
            "obj.public_send(:end)",
            "obj.public_send(:foo=)",
            "obj.public_send(\"a b\")",
            "obj.public_send(\"#{x}\")",
            "obj.public_send",
            "obj.send(:foo)",
            "obj.public_send(\"\\xF8\")",
        ] {
            assert!(run(src, true).is_empty(), "{src:?}");
        }
    }
}
