//! `Style/ArrayCoercion`, matched on Prism's AST.
//!
//! `on_array`: a square-bracketed Parser `array` whose only child is a
//! `splat` with an operand (`[*a]`, `[*a,]`; not `[*]`, which Parser reads
//! as `forwarded_restarg`). Prism: an `ArrayNode` opened by `[` with one
//! element, a `SplatNode` with an expression. The offense is the array,
//! corrected to `Array(<operand>)`, both from the buffer's source.
//!
//! `on_if`: `(if (send (lvar a) :is_a? (const nil? :Array)) nil? (lvasgn b
//! (array (lvar c))))` with `a == b == c`. Parser's `if` covers Prism's
//! `IfNode` (`if`, `elsif`, modifier, ternary) and `UnlessNode` (whose body
//! is Parser's else branch). The Parser then-branch must be absent (an empty
//! body; a literal `nil` does not match), the else branch exactly one
//! `x = [x]` (any array delimiters, no parentheses). The condition is a plain
//! `send` (no `&.`, no block, no block-pass) on a local variable, with
//! `Array` (not `::Array`) as its only argument. The offense is the whole
//! `if` node, replaced with `x = Array(x)` (an `elsif` included, as upstream).

use super::nodes::{Kind, NodeIndex};
use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArrayNode, Location, Node, StatementsNode};

pub const COP_NAME: &str = "Style/ArrayCoercion";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayCoercion),
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default (63 offenses), rubocop spec suite, no options beyond Enabled/Safe; edge cases (`&.`, `::Array`, block/block-pass, ternary, elsif, empty else, unless/else, pattern guards, `%w[]`, `[*]`, heredoc operands, numblock/itblock, CRLF, Latin-1, Shift_JIS, Ruby 2.7/3.4, --only and config-enabled)",
};

pub struct ArrayCoercion;

struct Configured;

impl super::NativeCop for ArrayCoercion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, file.nodes())
    }
}

fn check(source: &SourceFile, nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[Kind::ArrayNode, Kind::IfNode, Kind::UnlessNode]) {
        v.on_node(nodes.node(id));
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

fn text(source: &SourceFile, loc: &Location<'_>) -> String {
    let mut out = Vec::new();
    source.buffer_bytes(loc.start() as usize, loc.end() as usize, &mut out);
    String::from_utf8_lossy(&out).into_owned()
}

/// The only statement of `body`, when there is exactly one.
fn single<'pr>(body: Option<StatementsNode<'pr>>) -> Option<Node<'pr>> {
    let body = body?;
    let mut it = body.body().iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

/// `(send (lvar $_) :is_a? (const nil? :Array))`: the variable's name.
fn is_a_array<'pr>(cond: &Node<'pr>) -> Option<&'pr [u8]> {
    let call = cond.as_call_node()?;
    if call.name().as_slice() != b"is_a?" || call.is_safe_navigation() || call.block().is_some() {
        return None;
    }
    let var = call.receiver()?.as_local_variable_read_node()?;
    let mut args = call.arguments()?.arguments().iter();
    let arg = args.next()?;
    if args.next().is_some() || arg.as_constant_read_node()?.name().as_slice() != b"Array" {
        return None;
    }
    Some(var.name().as_slice())
}

/// `(lvasgn $_ (array (lvar $_)))` with both names equal to `name`: the
/// name's location.
fn wraps_itself<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<Location<'pr>> {
    let asgn = node.as_local_variable_write_node()?;
    if asgn.name().as_slice() != name {
        return None;
    }
    let array = asgn.value().as_array_node()?;
    let mut elements = array.elements().iter();
    let element = elements.next()?;
    if elements.next().is_some() || element.as_local_variable_read_node()?.name().as_slice() != name
    {
        return None;
    }
    Some(asgn.name_loc())
}

impl Checker<'_> {
    fn on_array(&mut self, node: &ArrayNode<'_>) {
        if node.opening_loc().is_none_or(|l| l.as_slice() != b"[") {
            return;
        }
        let mut elements = node.elements().iter();
        let (Some(element), None) = (elements.next(), elements.next()) else {
            return;
        };
        let Some(arg) = element.as_splat_node().and_then(|s| s.expression()) else {
            return;
        };
        let arg = text(self.source, &arg.location());
        let loc = node.location();
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `Array({arg})` instead of `[*{arg}]`."),
            loc.start() as usize,
            loc.end() as usize,
            Some(vec![Edit {
                begin: loc.start() as usize,
                end: loc.end() as usize,
                replacement: format!("Array({arg})").into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// `on_if` for a Parser `if` with condition `cond`, an absent then
    /// branch (`then_empty`) and else branch `else_body`. An `elsif` node
    /// (`elsif`) ends, in Parser, where its else branch ends.
    fn on_if(
        &mut self,
        loc: Location<'_>,
        elsif: bool,
        cond: &Node<'_>,
        then_empty: bool,
        else_body: Option<Node<'_>>,
    ) {
        if !then_empty {
            return;
        }
        let Some(name) = is_a_array(cond) else {
            return;
        };
        let Some(body) = else_body else {
            return;
        };
        let Some(name_loc) = wraps_itself(&body, name) else {
            return;
        };
        let var = text(self.source, &name_loc);
        let begin = loc.start() as usize;
        let end = if elsif {
            body.location().end()
        } else {
            loc.end()
        } as usize;
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `Array({var})` instead of explicit `Array` check."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: format!("{var} = Array({var})").into_bytes(),
                replacement_json: None,
            }]),
        ));
    }
}

/// The body of an `else` clause (or `elsif`, as one node) after an `if`.
fn subsequent_body<'pr>(node: Option<Node<'pr>>) -> Option<Option<Node<'pr>>> {
    let node = node?;
    if let Some(e) = node.as_else_node() {
        Some(single(e.statements()))
    } else {
        Some(Some(node))
    }
}

impl<'pr> Checker<'_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_array_node() {
            let node = &node;
            self.on_array(node);
        } else if let Some(node) = n.as_if_node() {
            let node = &node;
            let then_empty = node
                .statements()
                .is_none_or(|s| s.body().iter().next().is_none());
            // An empty `else` is an absent branch in Parser.
            let else_body = subsequent_body(node.subsequent()).flatten();
            let elsif = node
                .if_keyword_loc()
                .is_some_and(|k| k.as_slice() == b"elsif");
            self.on_if(
                node.location(),
                elsif,
                &node.predicate(),
                then_empty,
                else_body,
            );
        } else if let Some(node) = n.as_unless_node() {
            let node = &node;
            let then_empty = node
                .else_clause()
                .and_then(|e| e.statements())
                .is_none_or(|s| s.body().iter().next().is_none());
            self.on_if(
                node.location(),
                false,
                &node.predicate(),
                then_empty,
                single(node.statements()),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str) -> Vec<(String, String, String)> {
        let source = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
        check(&source, &NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| {
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    String::from_utf8(o.edits[0].replacement.clone()).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn splat() {
        assert_eq!(
            run("[*paths].each {}"),
            vec![(
                "[*paths]".into(),
                "Use `Array(paths)` instead of `[*paths]`.".into(),
                "Array(paths)".into()
            )]
        );
        assert_eq!(run("[*a.b(1),]").len(), 1);
        assert_eq!(run("[*[*a]]").len(), 2);
        for src in ["[*a, b]", "[a]", "a = *b", "def f(*) = [*]", "%w[a]", "[]"] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }

    #[test]
    fn explicit_check() {
        let src = "x = 1\nx = [x] unless x.is_a?(Array)\n";
        assert_eq!(
            run(src),
            vec![(
                "x = [x] unless x.is_a?(Array)".into(),
                "Use `Array(x)` instead of explicit `Array` check.".into(),
                "x = Array(x)".into()
            )]
        );
        assert_eq!(
            run("x = 1\nunless x.is_a?(Array)\n  x = [x]\nelse\nend\n").len(),
            1
        );
        assert_eq!(
            run("x = 1\nif x.is_a?(Array)\nelse\n  x = [x]\nend\n").len(),
            1
        );
        assert_eq!(
            run("x = 1\nif a\n b\nelsif x.is_a?(Array)\nelse x = [x]\nend\n")[0].0,
            "elsif x.is_a?(Array)\nelse x = [x]"
        );
        for src in [
            "x = 1\nx = [y] unless x.is_a?(Array)",
            "x = 1; y = 1\ny = [x] unless x.is_a?(Array)",
            "x = 1\nx = [x] unless x&.is_a?(Array)",
            "x = 1\nx = [x] unless x.is_a?(::Array)",
            "x = 1\nx = [x] if x.is_a?(Array)",
            "x = 1\nunless x.is_a?(Array)\n  x = [x]\nelse\n  nil\nend\n",
            "x = 1\nunless x.is_a?(Array)\n  x = [x]\n  y\nend\n",
            "x = 1\n(x = [x]) unless x.is_a?(Array)",
            "x = 1\nx = [x] unless (x.is_a?(Array))",
            "unless x.is_a?(Array)\n  x = [x]\nend\n",
        ] {
            assert!(run(src).is_empty(), "{src:?}");
        }
    }
}
