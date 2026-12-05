//! `Style/ItAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) reports `loc.name` of every Parser `lvasgn`,
//! `arg`, `optarg`, `restarg`, `blockarg`, `kwarg`, `kwoptarg` and
//! `kwrestarg` node named `it`. No options, no autocorrection.
//! Parser-vs-Prism mapping:
//!
//! * `lvasgn` = LocalVariableWriteNode, the target of the
//!   LocalVariable{Operator,Or,And}WriteNodes (`it += 1`, `it ||= 1`), and
//!   LocalVariableTargetNode outside patterns (multiple assignment,
//!   `for it in`, `rescue => it`), all reported at their name.
//! * Not `lvasgn`: pattern captures (`in it`, `=> it`, `{it:}`, `*it`,
//!   `**it`; Parser's `match_var`) and regexp named captures
//!   (MatchWriteNode targets; Parser's `match_with_lvasgn` has no
//!   `lvasgn` child). Pinned expressions and guards inside a pattern are
//!   ordinary code again.
//! * `arg`/`optarg`/`restarg`/`blockarg`/`kwarg`/`kwoptarg`/`kwrestarg` =
//!   Required/Optional/Rest/Block/RequiredKeyword/OptionalKeyword/
//!   KeywordRest ParameterNodes (method, block and lambda parameters,
//!   destructured ones included). A keyword's `name_loc` includes the
//!   colon, Parser's `loc.name` does not. Block-local variables
//!   (`|x; it|`, Parser's `shadowarg`) are not reported.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Visit};

pub const COP_NAME: &str = "Style/ItAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ItAssignment),
    notes: "0 diffs: spec corpus (g01-g03), 10 corpus variants (copdiff + difftest --only), fixtures at TargetRubyVersion 2.6/2.7/3.0/3.3/3.4/3.5 (emacs output incl. errors): lvasgn incl. op/or/and-assign, masgn (nested, splat, trailing comma), for, rescue =>, interpolation/heredoc/xstr/%W, BEGIN, while/if modifiers, def/defs/endless params of all kinds, block/lambda/numblock/it-block params (procarg0, destructured, shadowargs), patterns (match_var, pin, guards, =>/in), named captures, self./@/$/const/::Const/index/attr assignment, csend, disable directives, CRLF, binary/invalid UTF-8/multibyte, syntax errors; no options, no autocorrect",
};

const MSG: &str = "`it` is the default block parameter; consider another name.";

pub struct ItAssignment;

struct Cfg;

impl super::NativeCop for ItAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            offenses: vec![],
            in_pattern: false,
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
    /// Inside a pattern, where a LocalVariableTargetNode is Parser's
    /// `match_var`, not `lvasgn`.
    in_pattern: bool,
}

impl Walker {
    /// Reports the name `it` starting at `loc` (`it` alone, or `it:`).
    fn check(&mut self, name: &[u8], loc: Location<'_>) {
        if name != b"it" {
            return;
        }
        let begin = loc.start() as usize;
        let end = begin + 2;
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            None,
        ));
    }

    fn visit_pattern<'pr>(&mut self, node: &ruby_prism::Node<'pr>) {
        let outer = std::mem::replace(&mut self.in_pattern, true);
        self.visit(node);
        self.in_pattern = outer;
    }

    fn visit_code<'pr>(&mut self, node: &ruby_prism::Node<'pr>) {
        let outer = std::mem::replace(&mut self.in_pattern, false);
        self.visit(node);
        self.in_pattern = outer;
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if !self.in_pattern {
            self.check(node.name().as_slice(), node.location());
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // The named captures' targets are not Parser nodes; the call's
        // operands are ordinary code.
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.visit_pattern(&node.pattern());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.visit_pattern(&node.pattern());
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        self.visit_code(&node.expression());
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if self.in_pattern {
            // A guard (`in pat if cond`): the condition is code, the
            // statements hold the pattern.
            self.visit_code(&node.predicate());
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            ruby_prism::visit_if_node(self, node);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        if self.in_pattern {
            self.visit_code(&node.predicate());
            if let Some(s) = node.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            ruby_prism::visit_unless_node(self, node);
        }
    }

    fn visit_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        self.check(node.name().as_slice(), node.location());
    }

    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_rest_parameter_node(&mut self, node: &ruby_prism::RestParameterNode<'pr>) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check(name.as_slice(), loc);
        }
    }

    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check(name.as_slice(), loc);
        }
    }

    fn visit_required_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
        self.visit_code(&node.value());
    }

    fn visit_keyword_rest_parameter_node(
        &mut self,
        node: &ruby_prism::KeywordRestParameterNode<'pr>,
    ) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check(name.as_slice(), loc);
        }
    }
}
