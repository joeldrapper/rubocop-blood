//! `Style/StabbyLambdaParentheses`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send` for `lambda`: a lambda literal
//! (`->`, a legacy-mode `(send nil :lambda)` whose block's `args` is not
//! empty) is checked against `EnforcedStyle`:
//!
//! * `require_parentheses`: `args` without `loc.begin` is the offense,
//!   corrected with `corrector.wrap(args, '(', ')')`.
//! * `require_no_parentheses`: `args` with `loc.begin` is the offense unless
//!   the first child is an `mlhs`, a child is a `shadowarg`, a descendant
//!   is a block (any flavour) or a braced hash, or the text between `(` and
//!   the first child or between the last child and `)` is not blank
//!   (`strip`). The correction removes `(` through the leading padding and
//!   the trailing padding through `)`, two `remove` calls.
//!
//! Parser-vs-Prism mapping:
//!
//! * The lambda literal = a Prism LambdaNode; `lambda { }` / `o.lambda` are
//!   CallNodes and never checked. Numbered and `it` parameters
//!   (`numblock`/`itblock`, whose `arguments` is empty) are not a
//!   BlockParametersNode and are skipped.
//! * Parser `args` = the BlockParametersNode: its location is `(`..`)`
//!   with parentheses and the parameters' span without; `loc.begin` =
//!   `opening_loc`. Its children are the ParametersNode's parameters (in
//!   source order) followed by the block locals (`shadowarg`), so an empty
//!   `args` (`-> () {}`) has neither.
//! * The first child is an `mlhs` iff `requireds` starts with a
//!   MultiTargetNode (an `mlhs` can only be first as a required
//!   parameter). When there are no block locals, the first and last
//!   children span exactly the ParametersNode's location.
//! * `each_descendant(:any_block, :hash)` with `!hash || braces?` = a
//!   BlockNode, LambdaNode or HashNode below the BlockParametersNode
//!   (Parser's brace-less hash is Prism's KeywordHashNode).
//! * `strip` removes ASCII whitespace and NUL, so padding of only those is
//!   blank.

use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockNode, BlockParametersNode, HashNode, LambdaNode, Node, Visit};

pub const COP_NAME: &str = "Style/StabbyLambdaParentheses";
const MSG_REQUIRE: &str = "Wrap stabby lambda arguments with parentheses.";
const MSG_NO_REQUIRE: &str = "Do not wrap stabby lambda arguments with parentheses.";

pub const COP: super::Cop = super::Cop {
    native: Some(&StabbyLambdaParentheses),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (g01-g02), 10 corpus variants (copdiff + difftest), -a/-A (corpus + spec mini corpus); fixtures for EnforcedStyle require_parentheses/require_no_parentheses/invalid at TargetRubyVersion 2.6/2.7/3.4 incl. -a/-A: anonymous */**/&/**nil params, comment/backslash/tab padding, braced vs brace-less hashes, blocks/numblock/itblock/lambdas in defaults, mlhs first vs later, block locals, heredoc/dstr/xstr/%w defaults, multiline, nested lambdas, `_1`/`it` lambdas, directives, CRLF, Shift_JIS",
};

pub struct StabbyLambdaParentheses;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    RequireParentheses,
    RequireNoParentheses,
}

struct Cfg {
    style: Style,
}

impl super::NativeCop for StabbyLambdaParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: `EnforcedStyle.to_sym`, which
        // must be one of `SupportedStyles` (mapped `to_sym`); anything else
        // raises upstream, so the bridge reproduces it.
        let style_name = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) => s.as_str(),
            v => return Err(format!("unsupported EnforcedStyle {v:?}")),
        };
        match cop_config.get("SupportedStyles") {
            Some(Value::Array(items))
                if items.iter().all(|i| matches!(i, Value::Str(_)))
                    && items.iter().any(|i| i.as_str() == Some(style_name)) => {}
            v => return Err(format!("unsupported SupportedStyles {v:?}")),
        }
        let style = match style_name {
            "require_parentheses" => Style::RequireParentheses,
            "require_no_parentheses" => Style::RequireNoParentheses,
            s => return Err(format!("unsupported EnforcedStyle {s}")),
        };
        Ok(Box::new(Cfg { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), &file.source.raw, self.style)
    }
}

fn check(root: &Node<'_>, src: &[u8], style: Style) -> Vec<Offense> {
    let mut v = Visitor {
        src,
        style,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Visitor<'s> {
    src: &'s [u8],
    style: Style,
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    fn check_lambda(&mut self, node: &LambdaNode<'_>) {
        let Some(args) = node.parameters().and_then(|p| p.as_block_parameters_node()) else {
            return;
        };
        let params = args.parameters();
        // `block_node.arguments?`.
        if params.is_none() && args.locals().is_empty() {
            return;
        }
        let loc = args.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let parens = args.opening_loc().is_some();
        let mut corrector = Corrector::new(self.src.len());
        let message = match self.style {
            Style::RequireParentheses => {
                if parens {
                    return;
                }
                let _ = corrector.wrap(begin, end, "(", ")");
                MSG_REQUIRE
            }
            Style::RequireNoParentheses => {
                if !parens || arguments_require_parentheses(&args) {
                    return;
                }
                // Without block locals the children are the parameters.
                let Some(params) = params else { return };
                let first = params.location().start() as usize;
                let last = params.location().end() as usize;
                let open_end = begin + 1;
                let close_begin = end - 1;
                if !blank(&self.src[open_end..first]) || !blank(&self.src[last..close_begin]) {
                    return;
                }
                let _ = corrector.remove(begin, first);
                let _ = corrector.remove(last, end);
                MSG_NO_REQUIRE
            }
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

/// `arguments_require_parentheses?`.
fn arguments_require_parentheses(args: &BlockParametersNode<'_>) -> bool {
    if !args.locals().is_empty() {
        return true;
    }
    if let Some(params) = args.parameters()
        && params
            .requireds()
            .iter()
            .next()
            .is_some_and(|n| n.as_multi_target_node().is_some())
    {
        return true;
    }
    let mut finder = BlockOrBracedHash { found: false };
    finder.visit_block_parameters_node(args);
    finder.found
}

/// `String#strip` leaves nothing: only whitespace and NUL.
fn blank(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .all(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | 0))
}

struct BlockOrBracedHash {
    found: bool,
}

impl<'pr> Visit<'pr> for BlockOrBracedHash {
    fn visit_block_node(&mut self, _node: &BlockNode<'pr>) {
        self.found = true;
    }

    fn visit_lambda_node(&mut self, _node: &LambdaNode<'pr>) {
        self.found = true;
    }

    fn visit_hash_node(&mut self, _node: &HashNode<'pr>) {
        self.found = true;
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.check_lambda(node);
        ruby_prism::visit_lambda_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs: Vec<_> = check(&result.node(), src.as_bytes(), style)
            .into_iter()
            .map(|o| {
                let out = o.corrector.unwrap().rewrite(src.as_bytes());
                (o.begin, o.end, String::from_utf8(out).unwrap())
            })
            .collect();
        offs.sort();
        offs
    }

    use Style::{RequireNoParentheses as No, RequireParentheses as Req};

    #[test]
    fn require_parentheses() {
        assert_eq!(
            run("->a,b,c { a + b + c }", Req),
            vec![(2, 7, "->(a,b,c) { a + b + c }".into())]
        );
        assert!(run("->(a,b,c) { a + b + c }", Req).is_empty());
        assert!(run("-> { true }", Req).is_empty());
        assert!(run("-> () { true }", Req).is_empty());
        assert!(run("-> { _1 }", Req).is_empty());
        assert!(run("lambda { |a| a }", Req).is_empty());
        assert!(run("o.lambda", Req).is_empty());
    }

    #[test]
    fn require_no_parentheses() {
        assert_eq!(
            run("->(a,b,c) { a + b + c }", No),
            vec![(2, 9, "->a,b,c { a + b + c }".into())]
        );
        assert_eq!(
            run("->( a,\n  b ) { }", No),
            vec![(2, 12, "->a,\n  b { }".into())]
        );
        assert_eq!(
            run("->(a = foo(b: 1)) { a }", No),
            vec![(2, 17, "->a = foo(b: 1) { a }".into())]
        );
        assert!(run("->a { a }", No).is_empty());
        assert!(run("->((a, b)) { a }", No).is_empty());
        assert!(run("->(a; b) { a }", No).is_empty());
        assert!(run("->(a = {}) { a }", No).is_empty());
        assert!(run("->(a = foo { 1 }) { a }", No).is_empty());
        assert!(run("->(a = -> {}) { a }", No).is_empty());
        assert!(run("->( # c\n a) { a }", No).is_empty());
        assert!(run("->(a # c\n ) { a }", No).is_empty());
    }
}
