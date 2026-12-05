//! `Naming/BinaryOperatorParameterName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(def [#op_method? $_] (args $(arg
//! [!:other !:_other])) _)`: an instance-method `def` of an operator-like
//! name (not in `EXCLUDED`, and either not starting with `[[:word:]]` or one
//! of `eql?`/`equal?`) whose only parameter is a required positional one not
//! named `other`/`_other`. It flags that parameter and corrects it to
//! `other`, plus every `lvar`/`lvasgn` descendant of the `def` whose name
//! source equals the parameter's, unless an enclosing `block` inside the
//! `def` redeclares the name. Parser-vs-Prism mapping:
//!
//! * `def` = a DefNode without a receiver (`defs` never matches). The
//!   `args` with a single `arg` = ParametersNode with exactly one
//!   RequiredParameterNode in `requireds` and nothing else (a
//!   MultiTargetNode there is Parser's `mlhs`).
//! * `lvar` = LocalVariableReadNode; its `loc.name` is the node's range,
//!   except under an ImplicitNode (`{x:}`, `foo(x:)`), where Prism's range
//!   includes the colon and Parser's `lvar` covers only the name.
//! * `lvasgn` = LocalVariableWriteNode / OperatorWriteNode / OrWriteNode /
//!   AndWriteNode (`name_loc`), and LocalVariableTargetNode (multiple
//!   assignment, `rescue => x`, `for x in`), except a target inside a
//!   pattern (Parser's `match_var`) or a named capture of MatchWriteNode
//!   (Parser's `match_with_lvasgn` has no `lvasgn` children).
//!   Inside a pattern, a guard (`in x if y = 1`, an IfNode / UnlessNode
//!   wrapping the pattern), a pinned expression `^(y = 1)` and a lambda are
//!   ordinary expressions again, where targets are `lvasgn`.
//! * `each_descendant` walks into nested `def`s, classes and every block;
//!   so does this port (renaming there is upstream's behaviour).
//! * Parser's `block` (not `numblock`/`itblock`) = a BlockNode with
//!   BlockParametersNode, or a LambdaNode. Parser's block node wraps its
//!   send, so the call's receiver and arguments are inside it too: the
//!   shadowing applies to the whole CallNode / SuperNode /
//!   ForwardingSuperNode carrying the block (`x.each { |x| }` keeps `x`).
//!   `redeclares?` looks at the names of `block.arguments`: every parameter
//!   kind with a name (including `|;x|` block-locals), but not `mlhs`
//!   (`|(x, y)|`, a MultiTargetNode) or anonymous ones.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, Visit};

pub const COP_NAME: &str = "Naming/BinaryOperatorParameterName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BinaryOperatorParameterName),
    notes: "0 diffs: spec corpus (7), rails/mastodon/discourse/sinatra/rubocop-rspec own and default config (36), autocorrect -a/-A on rails/mastodon/discourse and -A on the spec corpus; hand-checked renames in patterns, guards, pins, masgn, rescue, for, op-asgn, shorthand hashes, shadowing blocks/lambdas, nested defs; no options.",
};

const OP_LIKE_METHODS: &[&[u8]] = &[b"eql?", b"equal?"];
const EXCLUDED: &[&[u8]] = &[b"+@", b"-@", b"[]", b"[]=", b"<<", b"===", b"`", b"=~"];

pub struct BinaryOperatorParameterName;

pub struct Cfg;

impl super::NativeCop for BinaryOperatorParameterName {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            source: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s [u8],
    /// Decodes names from the source encoding, as Parser's buffer does.
    source: &'s crate::source::SourceFile,
    offenses: Vec<Offense>,
}

/// `op_method?`.
fn op_method(name: &[u8], decoded: &str) -> bool {
    if EXCLUDED.contains(&name) {
        return false;
    }
    let first_word = decoded
        .chars()
        .next()
        .is_some_and(crate::unicode::is_word);
    !first_word || OP_LIKE_METHODS.contains(&name)
}

/// The sole required parameter of the `def`, as the pattern captures it.
fn sole_arg<'pr>(def: &ruby_prism::DefNode<'pr>) -> Option<ruby_prism::RequiredParameterNode<'pr>> {
    let p = def.parameters()?;
    if p.optionals().iter().next().is_some()
        || p.rest().is_some()
        || p.posts().iter().next().is_some()
        || p.keywords().iter().next().is_some()
        || p.keyword_rest().is_some()
        || p.block().is_some()
    {
        return None;
    }
    let mut reqs = p.requireds().iter();
    let arg = reqs.next()?.as_required_parameter_node()?;
    if reqs.next().is_some() {
        return None;
    }
    Some(arg)
}

impl Walker<'_> {
    fn on_def(&mut self, def: &ruby_prism::DefNode<'_>) {
        if def.receiver().is_some() {
            return;
        }
        let name = def.name();
        let name = name.as_slice();
        if !op_method(name, &self.source.decode_bytes(name)) {
            return;
        }
        let Some(arg) = sole_arg(def) else { return };
        let arg_name = arg.name();
        if matches!(arg_name.as_slice(), b"other" | b"_other") {
            return;
        }
        let loc = arg.location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        let arg_src = &self.src[b..e];
        let mut edits = vec![edit(b, e)];
        if let Some(body) = def.body() {
            let mut r = Renamer {
                src: self.src,
                name: arg_src,
                shadowed: 0,
                in_pattern: false,
                edits: &mut edits,
            };
            r.visit(&body);
        }
        // Upstream's corrector (a TreeRewriter) reports its replacements in
        // source order, whatever order the walk found them in.
        edits.sort_by_key(|e| (e.begin, e.end));
        let message = format!(
            "When defining the `{}` operator, name its argument `other`.",
            self.source.decode_bytes(name)
        );
        if !self.offenses.iter().any(|o| o.begin == b && o.end == e) {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                message,
                b,
                e,
                Some(edits),
            ));
        }
    }
}

fn edit(begin: usize, end: usize) -> Edit {
    Edit {
        begin,
        end,
        replacement: b"other".to_vec(),
        replacement_json: None,
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

/// The `each_descendant(:lvar, :lvasgn)` walk of the corrector block.
struct Renamer<'s, 'e> {
    src: &'s [u8],
    name: &'s [u8],
    /// Enclosing blocks (inside the `def`) that redeclare the name.
    shadowed: usize,
    /// Inside a pattern, where targets are Parser's `match_var`.
    in_pattern: bool,
    edits: &'e mut Vec<Edit>,
}

impl Renamer<'_, '_> {
    fn reference(&mut self, begin: usize, end: usize) {
        if self.shadowed == 0 && self.src.get(begin..end) == Some(self.name) {
            self.edits.push(edit(begin, end));
        }
    }

    /// `redeclares?` for a block's parameters node, if it is a Parser
    /// `block` (a BlockParametersNode).
    fn redeclares(&self, params: Option<Node<'_>>) -> bool {
        let Some(bp) = params.and_then(|p| p.as_block_parameters_node()) else {
            return false;
        };
        let name = self.name;
        let is = |id: ruby_prism::ConstantId<'_>| id.as_slice() == name;
        let opt = |id: Option<ruby_prism::ConstantId<'_>>| id.is_some_and(is);
        if bp.locals().iter().any(|l| {
            l.as_block_local_variable_node()
                .is_some_and(|l| is(l.name()))
        }) {
            return true;
        }
        let Some(p) = bp.parameters() else {
            return false;
        };
        let positional = |n: Node<'_>| n.as_required_parameter_node().is_some_and(|r| is(r.name()));
        p.requireds().iter().any(positional)
            || p.optionals()
                .iter()
                .any(|n| n.as_optional_parameter_node().is_some_and(|o| is(o.name())))
            || p.rest()
                .and_then(|r| r.as_rest_parameter_node())
                .is_some_and(|r| opt(r.name()))
            || p.posts().iter().any(positional)
            || p.keywords().iter().any(|k| {
                k.as_required_keyword_parameter_node()
                    .is_some_and(|k| is(k.name()))
                    || k.as_optional_keyword_parameter_node()
                        .is_some_and(|k| is(k.name()))
            })
            || p.keyword_rest()
                .and_then(|k| k.as_keyword_rest_parameter_node())
                .is_some_and(|k| opt(k.name()))
            || p.block()
                .and_then(|b| b.as_block_parameter_node())
                .is_some_and(|b| opt(b.name()))
    }

    fn with_block<F: FnOnce(&mut Self)>(&mut self, block: Option<Node<'_>>, f: F) {
        let shadows = block
            .and_then(|b| b.as_block_node())
            .is_some_and(|b| self.redeclares(b.parameters()));
        if shadows {
            self.shadowed += 1;
        }
        f(self);
        if shadows {
            self.shadowed -= 1;
        }
    }

    fn pattern(&mut self, node: &Node<'_>) {
        let saved = self.in_pattern;
        self.in_pattern = true;
        self.visit(node);
        self.in_pattern = saved;
    }

    /// Visits an expression nested in a pattern (a guard, a pinned
    /// expression, a lambda), where assignments are `lvasgn` again.
    fn expression(&mut self, node: &Node<'_>) {
        let saved = self.in_pattern;
        self.in_pattern = false;
        self.visit(node);
        self.in_pattern = saved;
    }
}

impl<'pr> Visit<'pr> for Renamer<'_, '_> {
    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.with_block(node.block(), |s| ruby_prism::visit_call_node(s, node));
    }

    fn visit_super_node(&mut self, node: &ruby_prism::SuperNode<'pr>) {
        self.with_block(node.block(), |s| ruby_prism::visit_super_node(s, node));
    }

    fn visit_forwarding_super_node(&mut self, node: &ruby_prism::ForwardingSuperNode<'pr>) {
        let block = node.block().map(|b| b.as_node());
        self.with_block(block, |s| ruby_prism::visit_forwarding_super_node(s, node));
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        let shadows = self.redeclares(node.parameters());
        if shadows {
            self.shadowed += 1;
        }
        let saved = self.in_pattern;
        self.in_pattern = false;
        ruby_prism::visit_lambda_node(self, node);
        self.in_pattern = saved;
        if shadows {
            self.shadowed -= 1;
        }
    }

    fn visit_pinned_expression_node(&mut self, node: &ruby_prism::PinnedExpressionNode<'pr>) {
        self.expression(&node.expression());
    }

    /// In a pattern, an IfNode / UnlessNode is an `in pat if guard` guard:
    /// its statements hold the pattern, its predicate is an expression.
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        if !self.in_pattern {
            return ruby_prism::visit_if_node(self, node);
        }
        self.expression(&node.predicate());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        if !self.in_pattern {
            return ruby_prism::visit_unless_node(self, node);
        }
        self.expression(&node.predicate());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let loc = node.location();
        self.reference(loc.start() as usize, loc.end() as usize);
    }

    fn visit_implicit_node(&mut self, node: &ruby_prism::ImplicitNode<'pr>) {
        match node.value().as_local_variable_read_node() {
            Some(read) => {
                let start = read.location().start() as usize;
                self.reference(start, start + read.name().as_slice().len());
            }
            None => ruby_prism::visit_implicit_node(self, node),
        }
    }

    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        let loc = node.name_loc();
        self.reference(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        let loc = node.name_loc();
        self.reference(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        let loc = node.name_loc();
        self.reference(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        let loc = node.name_loc();
        self.reference(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        if !self.in_pattern {
            let loc = node.location();
            self.reference(loc.start() as usize, loc.end() as usize);
        }
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.visit_call_node(&node.call());
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        self.pattern(&node.pattern());
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_match_predicate_node(&mut self, node: &ruby_prism::MatchPredicateNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        self.visit(&node.value());
        self.pattern(&node.pattern());
    }
}
