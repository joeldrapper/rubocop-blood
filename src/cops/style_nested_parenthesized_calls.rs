//! `Style/NestedParenthesizedCalls`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send`/`on_csend` on every Parser
//! `send`/`csend` whose `loc.end` is `)` and inspects its direct `send`/`csend`
//! children (receiver and arguments). In Prism terms:
//!
//! * A Parser `send`/`csend` is a `CallNode`; `parenthesized?` is a
//!   `closing_loc` of `)` (an index call's closing `]` does not count).
//! * Parser's argument list includes the `block_pass` (`&blk`), which Prism
//!   keeps in `CallNode#block` as a `BlockArgumentNode`: it counts for
//!   `arguments?`, `arguments.one?` and `first_argument`/`last_argument`.
//! * A `CallNode` whose `block` is a `BlockNode` is a Parser `block` node
//!   wrapping the `send`, so as a child it is not a `call` and is skipped.
//! * `setter_method?` (`loc.operator`) is Prism's attribute write (`a.b = 1`,
//!   `a[i] = 1`, `a&.b = 1`).
//! * The offense message quotes `node.source`, which Parser takes from the
//!   CRLF-normalized buffer: `\r\n` becomes `\n` there.
//! * The correction replaces the whitespace left of the first argument
//!   (`range_with_surrounding_space(side: :left, whitespace: true,
//!   continuations: true)`) with `(` and inserts `)` after the last one
//!   (`insert_after` on its range), as a [`Corrector`].

use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/NestedParenthesizedCalls";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NestedParenthesizedCalls),
    notes: "0 diffs: spec corpus, 9 default/src trees, AllowedMethods (custom/empty) and deprecated IgnoredMethods/ExcludedMethods \
            (incl. regexp) scratch dirs, each at default and TargetRubyVersion 3.4, with adversarial inputs (CRLF, multibyte, continuations, heredocs, &., block-pass, \
            numbered/it blocks); native autocorrect -a/-A on specs, full corpus and scratch dirs",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct NestedParenthesizedCalls;

/// `RuboCop::AST::MethodIdentifierPredicates::OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

#[derive(Debug, Clone, Default)]
pub struct Config {
    /// `AllowedMethods#allowed_methods`, keeping only the strings: the mixin
    /// compares each entry with `name.to_s`, so nothing else ever matches.
    pub allowed_methods: Vec<Vec<u8>>,
}

impl Config {
    /// Reads `cop_config` as `AllowedMethods#allowed_methods` does.
    pub fn from_cop_config(cop_config: &crate::config::CopConfig) -> Config {
        use crate::config::Value;
        // `Array(cop_config.fetch(key, []))`.
        let array = |key: &str| cop_config.get(key).map(Value::to_array).unwrap_or_default();
        let allowed = array("AllowedMethods");
        let mut deprecated = array("IgnoredMethods");
        deprecated.extend(array("ExcludedMethods"));
        let mut all = allowed;
        if !deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
            all.extend(deprecated);
        }
        Config {
            allowed_methods: all
                .iter()
                .filter_map(|v| v.as_str().map(|s| s.as_bytes().to_vec()))
                .collect(),
        }
    }
}

impl super::NativeCop for NestedParenthesizedCalls {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Config::from_cop_config(cop_config)))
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
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// `parenthesized?`: `loc.end` is `)`.
fn parenthesized(call: &CallNode<'_>) -> bool {
    call.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

/// The `block_pass` Parser keeps among the arguments.
fn block_pass<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
}

/// Parser's `arguments`: Prism's arguments, then the block pass.
fn arguments<'pr>(call: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(block_pass(call));
    args
}

impl Checker<'_> {
    fn on_send(&mut self, node: &CallNode<'_>) {
        if !parenthesized(node) {
            return;
        }
        let parent_count = arguments(node).len();
        // `each_child_node(:call)`: the receiver, then the arguments.
        let children = node.receiver().into_iter().chain(arguments(node));
        for child in children {
            let Some(nested) = child.as_call_node() else {
                continue;
            };
            // A call with a literal block is a Parser `block` node.
            if nested.block().is_some_and(|b| b.as_block_node().is_some()) {
                continue;
            }
            let args = arguments(&nested);
            if self.allowed_omission(&nested, &args, parent_count) {
                continue;
            }
            self.add_offense(&nested, &args);
        }
    }

    fn allowed_omission(
        &self,
        nested: &CallNode<'_>,
        args: &[Node<'_>],
        parent_args: usize,
    ) -> bool {
        let name = nested.name().as_slice();
        args.is_empty()
            || parenthesized(nested)
            || nested.is_attribute_write()
            || nested.equal_loc().is_some()
            || OPERATOR_METHODS.contains(&name)
            || (parent_args == 1
                && self.cfg.allowed_methods.iter().any(|m| m == name)
                && args.len() == 1)
    }

    fn add_offense(&mut self, nested: &CallNode<'_>, args: &[Node<'_>]) {
        let loc = nested.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        // `node.source`: re-encoded to UTF-8, CRLF as LF.
        let source = self.source.text(begin, end);
        let message = format!("Add parentheses to nested method call `{source}`.");

        let first = args[0].location().start() as usize;
        let last_loc = args[args.len() - 1].location();
        let (last_arg_begin, last) = (last_loc.start() as usize, last_loc.end() as usize);
        let leading = leading_space_begin(&self.source.raw, first);
        // `corrector.replace(leading_space, '(')`, then
        // `corrector.insert_after(last_arg, ')')`.
        let mut corrector = Corrector::new(self.source.raw.len());
        corrector
            .replace(leading, first, "(")
            .expect("replacing the space before the first argument");
        corrector
            .insert_after(last_arg_begin, last, ")")
            .expect("inserting after the last argument");
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

/// The begin of `range_with_surrounding_space(pos, side: :left,
/// whitespace: true, continuations: true)`, on the raw bytes. Upstream walks
/// the CRLF-normalized source: `[ \t]*`, then `\\\n` repeatedly, then `\n*`
/// and `\s*` (the last subsumes the `\n` step). A raw `\\\r\n` is a
/// normalized `\\\n`.
fn leading_space_begin(src: &[u8], mut pos: usize) -> usize {
    while pos > 0 && matches!(src[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    loop {
        if pos >= 2 && &src[pos - 2..pos] == b"\\\n" {
            pos -= 2;
        } else if pos >= 3 && &src[pos - 3..pos] == b"\\\r\n" {
            pos -= 3;
        } else {
            break;
        }
    }
    while pos > 0
        && matches!(
            src[pos - 1],
            b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r'
        )
    {
        pos -= 1;
    }
    pos
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cfg(allowed: &[&str]) -> Config {
        Config {
            allowed_methods: allowed.iter().map(|s| s.as_bytes().to_vec()).collect(),
        }
    }

    /// (offense source, corrected source) for each offense.
    fn run(src: &str, cfg: &Config) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(&file, &result.node(), cfg);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let out = o.corrector.as_ref().unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn registers_and_corrects() {
        let c = cfg(&["be"]);
        assert_eq!(
            run("puts(compute something)\n", &c),
            [(
                "compute something".into(),
                "puts(compute(something))\n".into()
            )]
        );
        assert_eq!(
            run("puts(receiver&.compute something)\n", &c),
            [(
                "receiver&.compute something".into(),
                "puts(receiver&.compute(something))\n".into()
            )]
        );
        assert_eq!(
            run("puts(nex \\\n     5)\n", &c),
            [("nex \\\n     5".into(), "puts(nex(5))\n".into())]
        );
        assert_eq!(
            run("foo(bar x, &b)\n", &c),
            [("bar x, &b".into(), "foo(bar(x, &b))\n".into())]
        );
        assert_eq!(
            run("foo(bar\"x\")\n", &c),
            [("bar\"x\"".into(), "foo(bar(\"x\"))\n".into())]
        );
    }

    #[test]
    fn allowed_cases() {
        let c = cfg(&["be"]);
        for src in [
            "puts 1, 2",
            "puts",
            "puts(compute(something))",
            "puts(compute)",
            "method(obj[1])",
            "method(block_taker { another_method 1 })",
            "expect(obj).to(be true)",
            "expect(object1.attr = 1).to eq 1",
            "foo[bar baz]",
            "foo(a + b)",
        ] {
            assert!(run(src, &c).is_empty(), "{src}");
        }
        // Not allowed: the parent or the nested call has two arguments.
        assert_eq!(run("expect(obj).to(be x, y)", &c).len(), 1);
        assert_eq!(run("expect(obj).to(be x, &b)", &c).len(), 1);
    }

    #[test]
    fn crlf_continuation() {
        let src = "puts(nex \\\r\n  5)\r\n";
        let result = ruby_prism::parse(src.as_bytes());
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let offs = check(&file, &result.node(), &cfg(&[]));
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].message,
            "Add parentheses to nested method call `nex \\\n  5`."
        );
        let reps = offs[0].corrector.as_ref().unwrap().as_replacements();
        assert_eq!(reps[0], (8, 14, b"(".to_vec()));
        assert_eq!(reps[1], (15, 15, b")".to_vec()));
    }
}
