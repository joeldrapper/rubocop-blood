//! `Style/PerlBackrefs`, matched on Prism's AST.
//!
//! Upstream handles three Parser node types, which map onto Prism's as:
//!
//! - `nth_ref` (`$1`) is a `NumberedReferenceReadNode`; the message's
//!   `$<n>` and `Regexp.last_match(<n>)` use the reference's digits as
//!   written (Parser keeps arbitrarily large numbers, so the source text is
//!   used rather than Prism's capped `number`);
//! - `back_ref` (`$&`, `` $` ``, `$'`, `$+`) is a `BackReferenceReadNode`;
//! - `gvar` (`$MATCH`, `$PREMATCH`, `$POSTMATCH`, any other global) is a
//!   `GlobalVariableReadNode`. Writes (`gvasgn`, Prism's `GlobalVariable*Write`
//!   and `*Target` nodes) are not reads in either AST.
//!
//! Inside a string `"#$&"` Parser may build a `gvar` instead of a `back_ref`;
//! upstream switches on the variable's name, so the node type is irrelevant.
//!
//! The parent checks:
//!
//! - `node.parent&.alias_type?`: both names of `alias $a $b`, Prism's
//!   `AliasGlobalVariableNode`, whose children are skipped.
//! - `derived_from_braceless_interpolation?` (parent is `dstr`, `regexp` or
//!   `xstr`): only a braceless interpolation (`"#$1"`) puts a variable
//!   directly under one of those; in Prism that is an `EmbeddedVariableNode`
//!   whose parent is an interpolated string (`%W` elements included),
//!   regexp, match-last-line regexp or xstring. `"#{$1}"` is a `begin` in
//!   Parser (an `EmbeddedStatementsNode`), so it gets no braces.
//!
//! Upstream quirk reproduced: a braceless interpolation in a `dsym`
//! (`:"#$1"`, `%I[#$1]`) is not in upstream's list, so the correction
//! replaces the variable without adding braces, giving `:"#Regexp.last_match(1)"`.
//!
//! `constant_prefix`: `::` when any ancestor is a Parser `class` or `module`
//! (Prism's `ClassNode`/`ModuleNode`, their name and superclass included;
//! `class << self` is an `sclass`, which does not count).

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    AliasGlobalVariableNode, BackReferenceReadNode, ClassNode, EmbeddedVariableNode,
    GlobalVariableReadNode, InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode,
    InterpolatedStringNode, InterpolatedSymbolNode, InterpolatedXStringNode, Location, ModuleNode,
    Node, NumberedReferenceReadNode, Visit,
};

pub const COP_NAME: &str = "Style/PerlBackrefs";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PerlBackrefs),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            autocorrect -a/-A (repos and specs); no options",
};

pub struct PerlBackrefs;

struct Configured;

impl super::NativeCop for PerlBackrefs {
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
        check(&file.source.raw, &file.parse.node())
    }
}

pub fn check(src: &[u8], root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        src,
        class_depth: 0,
        embed_braces: false,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    /// Depth of `class`/`module` nodes we are in.
    class_depth: u32,
    /// Whether a braceless interpolation's parent is a `dstr`/`regexp`/`xstr`
    /// (set by the innermost interpolated node, the only possible parent of
    /// an `EmbeddedVariableNode`).
    embed_braces: bool,
    offenses: Vec<Offense>,
}

/// `preferred_expression_to`: the replacement for a variable named `name`
/// (`$1`, `$&`, `$MATCH`, ...), `None` for those upstream leaves alone.
fn preferred_expression(name: &[u8]) -> Option<String> {
    Some(match name {
        b"$&" | b"$MATCH" => "Regexp.last_match(0)".to_string(),
        b"$`" | b"$PREMATCH" => "Regexp.last_match.pre_match".to_string(),
        b"$'" | b"$POSTMATCH" => "Regexp.last_match.post_match".to_string(),
        _ => return None,
    })
}

impl Checker<'_> {
    fn on_variable(&mut self, loc: &Location<'_>, numbered: bool, braceless: bool) {
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let text = &self.src[begin..end];
        let expression = if numbered {
            format!("Regexp.last_match({})", String::from_utf8_lossy(&text[1..]))
        } else {
            match preferred_expression(text) {
                Some(e) => e,
                None => return,
            }
        };
        let prefix = if self.class_depth > 0 { "::" } else { "" };
        let preferred = format!("{prefix}{expression}");
        let message = format!(
            "Prefer `{preferred}` over `{}`.",
            String::from_utf8_lossy(text)
        );
        let replacement = if braceless {
            format!("{{{preferred}}}")
        } else {
            preferred
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn with_braces(&mut self, braces: bool, f: impl FnOnce(&mut Self)) {
        let saved = std::mem::replace(&mut self.embed_braces, braces);
        f(self);
        self.embed_braces = saved;
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_numbered_reference_read_node(&mut self, node: &NumberedReferenceReadNode<'pr>) {
        self.on_variable(&node.location(), true, false);
    }

    fn visit_back_reference_read_node(&mut self, node: &BackReferenceReadNode<'pr>) {
        self.on_variable(&node.location(), false, false);
    }

    fn visit_global_variable_read_node(&mut self, node: &GlobalVariableReadNode<'pr>) {
        self.on_variable(&node.location(), false, false);
    }

    fn visit_alias_global_variable_node(&mut self, _node: &AliasGlobalVariableNode<'pr>) {
        // `alias $MATCH $&` names the variables, it does not read them.
    }

    fn visit_embedded_variable_node(&mut self, node: &EmbeddedVariableNode<'pr>) {
        let var = node.variable();
        let braces = self.embed_braces;
        if var.as_numbered_reference_read_node().is_some() {
            self.on_variable(&var.location(), true, braces);
        } else if var.as_back_reference_read_node().is_some()
            || var.as_global_variable_read_node().is_some()
        {
            self.on_variable(&var.location(), false, braces);
        } else {
            self.visit(&var);
        }
    }

    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        self.class_depth += 1;
        ruby_prism::visit_class_node(self, node);
        self.class_depth -= 1;
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        self.class_depth += 1;
        ruby_prism::visit_module_node(self, node);
        self.class_depth -= 1;
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        self.with_braces(true, |v| {
            ruby_prism::visit_interpolated_string_node(v, node)
        });
    }

    fn visit_interpolated_x_string_node(&mut self, node: &InterpolatedXStringNode<'pr>) {
        self.with_braces(true, |v| {
            ruby_prism::visit_interpolated_x_string_node(v, node)
        });
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.with_braces(true, |v| {
            ruby_prism::visit_interpolated_regular_expression_node(v, node)
        });
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.with_braces(true, |v| {
            ruby_prism::visit_interpolated_match_last_line_node(v, node)
        });
    }

    fn visit_interpolated_symbol_node(&mut self, node: &InterpolatedSymbolNode<'pr>) {
        // Upstream's list has no `dsym` (see the module docs).
        self.with_braces(false, |v| {
            ruby_prism::visit_interpolated_symbol_node(v, node)
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(src.as_bytes(), &result.node())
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

    fn repl(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(_, _, r)| r).collect()
    }

    #[test]
    fn variables() {
        assert_eq!(
            run("puts $1"),
            vec![(
                "$1".into(),
                "Prefer `Regexp.last_match(1)` over `$1`.".into(),
                "Regexp.last_match(1)".into()
            )]
        );
        assert_eq!(repl("$&"), vec!["Regexp.last_match(0)"]);
        assert_eq!(repl("$`"), vec!["Regexp.last_match.pre_match"]);
        assert_eq!(repl("$POSTMATCH"), vec!["Regexp.last_match.post_match"]);
        assert!(run("$+; $LAST_PAREN_MATCH; $0; $foo; $~").is_empty());
        assert!(run("alias $MATCH $&\nalias $x $MATCH").is_empty());
        assert!(run("$MATCH = 1; $PREMATCH ||= 2").is_empty());
    }

    #[test]
    fn interpolation() {
        assert_eq!(repl("\"#$1\""), vec!["{Regexp.last_match(1)}"]);
        assert_eq!(repl("`#$MATCH`"), vec!["{Regexp.last_match(0)}"]);
        assert_eq!(repl("/#$1/"), vec!["{Regexp.last_match(1)}"]);
        assert_eq!(repl("%W[a#$1]"), vec!["{Regexp.last_match(1)}"]);
        assert_eq!(repl("\"#{$1}\""), vec!["Regexp.last_match(1)"]);
        assert_eq!(repl(":\"#$1\""), vec!["Regexp.last_match(1)"]);
        assert_eq!(repl(":\"#{\"#$1\"}\""), vec!["{Regexp.last_match(1)}"]);
    }

    #[test]
    fn namespace() {
        assert_eq!(
            run("module A; class B; $1; end; end")[0].1,
            "Prefer `::Regexp.last_match(1)` over `$1`."
        );
        assert_eq!(repl("class << self; $1; end"), vec!["Regexp.last_match(1)"]);
    }
}
