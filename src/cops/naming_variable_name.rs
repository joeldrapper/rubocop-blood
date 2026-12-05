//! `Naming/VariableName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks the name of every `lvasgn`, `ivasgn`,
//! `cvasgn`, `lvar` and argument node (`arg`, `optarg`, `restarg`, `kwarg`,
//! `kwoptarg`, `kwrestarg`, `blockarg`; anonymous ones have no name and are
//! skipped) at `node.loc.name`: an `AllowedIdentifiers` name (sigils
//! dropped) passes; a `ForbiddenIdentifiers`/`ForbiddenPatterns` name gets
//! "`name` is forbidden"; otherwise a name that neither matches the
//! `EnforcedStyle` format nor an `AllowedPatterns` entry gets "Use <style>
//! for variable names.". A `gvasgn` is only checked for forbidden names
//! (`AllowedIdentifiers` does not apply to it). Reads of instance, class and
//! global variables, and `shadowarg`s (`|a; b|`), are not checked.
//!
//! Parser-vs-Prism mapping:
//!
//! * `lvasgn` = LocalVariable{Write,OperatorWrite,OrWrite,AndWrite}Node and
//!   LocalVariableTargetNode (multiple assignment, `for`, `rescue => e`);
//!   likewise for instance and class variables, and globals for `gvasgn`.
//! * Parser has no `lvasgn` for the variables a pattern binds (`match_var`,
//!   `match_rest`, also `=> e` captures and `{k:}`) or a regexp's named
//!   captures (`match_with_lvasgn`), so the LocalVariableTargetNodes of a
//!   pattern and of a MatchWriteNode are skipped. A pattern's guard, pinned
//!   variables (`^a` is `pin(lvar)`) and pinned expressions are ordinary code.
//! * `lvar` = LocalVariableReadNode, including numbered parameters (`_1`)
//!   and the shorthand `{a:}`/`f(a:)`, whose Prism location covers the colon
//!   that Parser's `lvar` does not. `it` (ItLocalVariableReadNode) is an
//!   `lvar` only for target Ruby >= 3.4; before that it is a `send`.
//! * Arguments = Required/Optional/Rest/RequiredKeyword/OptionalKeyword/
//!   KeywordRest/Block ParameterNode (also inside a MultiTargetNode); a
//!   keyword's Prism `name_loc` includes the colon, Parser's `loc.name`
//!   does not.
//! * Under `ParserEngine: parser_whitequark` (the default below Ruby 3.3)
//!   the Parser gem lexes a name starting with a non-ASCII letter as an
//!   identifier, where Prism makes `Ωa`/`É` a constant. So a Prism
//!   Constant{Write,OperatorWrite,OrWrite,AndWrite,Target}Node with such a
//!   name is an `lvasgn` there, and a ConstantReadNode with one is an `lvar`
//!   when Parser's static environment has the name declared: by an earlier
//!   (in source order) such assignment, or a static regexp's named capture
//!   (`match_with_lvasgn`), in the same scope or an enclosing block's (a
//!   `def`, `class`, `module` or `class <<` body starts a new one).
//!   "Earlier" is in lexing order: a heredoc body is lexed when its opener
//!   is reached, before the rest of the opener's line.

use super::mixins::allowed_identifiers::Identifiers;
use super::mixins::configurable_naming::NamingStyle;
use super::mixins::forbidden_pattern::ForbiddenPatterns;
use super::util::offense;
use crate::config::value::Regexp;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node, Visit};
use std::collections::HashSet;
use std::sync::Arc;

pub const COP_NAME: &str = "Naming/VariableName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&VariableName),
    notes: "0 diffs (2026-12-05): spec corpus, default/* and src/* copdiff, repo difftest, spec-suite difftest; option stress (snake_case/camelCase, Allowed/Forbidden Identifiers/Patterns, Ruby 2.7/3.4); edge cases (pattern captures, numbered/it params, for, op-assign, masgn, block-locals, kwargs, forwarding, CRLF, non-ASCII). Non-ASCII \"constants\" (`Ω = 1`) are lvasgn/lvar under parser_whitequark, with Parser scopes and named captures. No autocorrect upstream.",
};

pub struct VariableName;

pub struct Cfg {
    style: NamingStyle,
    allowed_identifiers: Identifiers,
    allowed_patterns: Vec<Arc<Regexp>>,
    forbidden_identifiers: Identifiers,
    forbidden_patterns: ForbiddenPatterns,
    ruby34: bool,
    /// `ParserEngine: parser_whitequark` (non-ASCII "constants" are locals).
    whitequark: bool,
}

impl super::NativeCop for VariableName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            style: NamingStyle::from_config(cop_config)?,
            allowed_identifiers: Identifiers::from_config(cop_config, "AllowedIdentifiers")?,
            allowed_patterns: super::util::allowed_patterns(cop_config)?,
            forbidden_identifiers: Identifiers::from_config(cop_config, "ForbiddenIdentifiers")?,
            forbidden_patterns: ForbiddenPatterns::from_config(cop_config)?,
            ruby34: config.target_ruby_version() >= 3.4,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
            seen: HashSet::new(),
            scopes: vec![Scope::default()],
            stack: vec![0],
            reads: vec![],
            heredocs: vec![],
        };
        w.visit(&file.parse.node());
        for (scope, name, begin, end) in std::mem::take(&mut w.reads) {
            if w.declared(scope, &name, begin) {
                w.check(&name, begin, end);
            }
        }
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
    /// Ranges already reported (`Base#add_offense` drops repeats).
    seen: HashSet<(usize, usize)>,
    /// Parser static environments, for non-ASCII names under whitequark.
    scopes: Vec<Scope>,
    /// The scope being walked, innermost last.
    stack: Vec<usize>,
    /// Non-ASCII constant reads: `(scope, name, begin, end)`, resolved once
    /// every declaration is known.
    reads: Vec<(usize, Vec<u8>, usize, usize)>,
    /// Heredocs: `(opener start, body start, body end)`.
    heredocs: Vec<(usize, usize, usize)>,
}

/// A Parser static environment (only the non-ASCII names it declares).
#[derive(Default)]
struct Scope {
    /// The enclosing scope a block sees (`None` for a `def`/`class` body).
    parent: Option<usize>,
    /// Declared names, with the source offset of each declaration.
    decls: Vec<(Vec<u8>, usize)>,
}

/// Whether Parser lexes the Prism constant `name` as an identifier.
fn non_ascii(name: &[u8]) -> bool {
    name.first().is_some_and(|b| !b.is_ascii())
}

/// `Regexp.new(source, x ? EXTENDED : nil).names`, as Parser's
/// `static_regexp` computes them (Oniguruma with Ruby syntax, so `x`-mode
/// comments, `(?#...)`, escapes and inline `(?x)` are honoured). A source
/// that does not compile here, or is not UTF-8, declares nothing.
fn regexp_names(src: &[u8], extended: bool) -> Vec<Vec<u8>> {
    let Ok(src) = std::str::from_utf8(src) else {
        return vec![];
    };
    let Ok(re) = crate::config::regex::compile(src, if extended { 2 } else { 0 }) else {
        return vec![];
    };
    let mut names = vec![];
    re.foreach_name(|name, _| {
        names.push(name.as_bytes().to_vec());
        true
    });
    names
}

impl Walker<'_> {
    /// Walks `f` in a new scope (`soft`: a block's, seeing the current one).
    fn scoped(&mut self, soft: bool, f: impl FnOnce(&mut Self)) {
        let parent = soft.then(|| *self.stack.last().unwrap());
        self.scopes.push(Scope {
            parent,
            decls: vec![],
        });
        self.stack.push(self.scopes.len() - 1);
        f(self);
        self.stack.pop();
    }

    fn declare(&mut self, name: &[u8], at: usize) {
        let scope = *self.stack.last().unwrap();
        self.scopes[scope].decls.push((name.to_vec(), at));
    }

    /// Whether `name` is declared before `at` in `scope` or a scope it sees.
    fn declared(&self, scope: usize, name: &[u8], at: usize) -> bool {
        let mut cur = Some(scope);
        while let Some(s) = cur {
            let s = &self.scopes[s];
            if s.decls
                .iter()
                .any(|(n, off)| n == name && self.lex_key(*off) < self.lex_key(at))
            {
                return true;
            }
            cur = s.parent;
        }
        false
    }

    /// Where Parser's lexer reaches offset `p`, as a key ordered like its
    /// tokens: a heredoc body is lexed when its opener is, before the rest
    /// of the opener's line, so a body position sorts right after the
    /// opener's own key.
    fn lex_key(&self, p: usize) -> Vec<usize> {
        let body = self
            .heredocs
            .iter()
            .filter(|&&(_, b, e)| b <= p && p < e)
            .min_by_key(|&&(_, b, e)| e - b);
        match body {
            Some(&(opener, _, _)) => {
                let mut key = self.lex_key(opener);
                key.push(p);
                key
            }
            None => vec![p],
        }
    }

    /// Records a heredoc whose body starts at `body` (`None`: empty).
    fn heredoc(
        &mut self,
        opening: &Location<'_>,
        body: Option<usize>,
        closing: Option<Location<'_>>,
    ) {
        if !self.cfg.whitequark || !opening.as_slice().starts_with(b"<<") {
            return;
        }
        if let Some(c) = closing {
            let end = c.end() as usize;
            let start = body.unwrap_or(c.start() as usize);
            self.heredocs.push((opening.start() as usize, start, end));
        }
    }

    /// A Prism constant assignment that Parser reads as an `lvasgn`.
    fn constant_asgn(&mut self, name: &[u8], loc: &Location<'_>) {
        if self.cfg.whitequark && non_ascii(name) {
            self.declare(name, loc.start() as usize);
            self.check_loc(name, loc);
        }
    }

    fn forbidden(&self, name: &str) -> bool {
        self.cfg.forbidden_identifiers.include(name) || self.cfg.forbidden_patterns.matches(name)
    }

    fn add(&mut self, message: String, begin: usize, end: usize) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            None,
        ));
    }

    fn forbidden_offense(&mut self, name: &str, begin: usize, end: usize) {
        self.add(
            format!("`{name}` is forbidden, use another name instead."),
            begin,
            end,
        );
    }

    /// `on_lvasgn` and its aliases, for the name at `begin..end`.
    fn check(&mut self, name: &[u8], begin: usize, end: usize) {
        let name = String::from_utf8_lossy(name);
        if self.cfg.allowed_identifiers.include(&name) {
            return;
        }
        if self.forbidden(&name) {
            self.forbidden_offense(&name, begin, end);
        } else if !self.cfg.style.matches(&name)
            && !self
                .cfg
                .allowed_patterns
                .iter()
                .any(|re| re.is_match(&name))
        {
            let msg = format!("Use {} for variable names.", self.cfg.style.name());
            self.add(msg, begin, end);
        }
    }

    fn check_loc(&mut self, name: &[u8], loc: &Location<'_>) {
        self.check(name, loc.start() as usize, loc.end() as usize);
    }

    /// A keyword parameter's (or shorthand hash value's) name without the
    /// colon Prism includes.
    fn check_label(&mut self, name: &[u8], loc: &Location<'_>) {
        let mut end = loc.end() as usize;
        if loc.as_slice().ends_with(b":") {
            end -= 1;
        }
        self.check(name, loc.start() as usize, end);
    }

    /// `on_gvasgn`.
    fn check_global(&mut self, name: &[u8], loc: &Location<'_>) {
        let name = String::from_utf8_lossy(name);
        if self.forbidden(&name) {
            self.forbidden_offense(&name, loc.start() as usize, loc.end() as usize);
        }
    }

    /// Walks a pattern: the variables it binds are Parser `match_var`s, not
    /// checked; anything that is not pattern structure is ordinary code.
    fn visit_pattern(&mut self, node: &Node<'_>) {
        match node {
            Node::LocalVariableTargetNode { .. } => {}
            Node::IfNode { .. } | Node::UnlessNode { .. } => {
                // `in pattern if guard`: the guard is code, the pattern sits
                // in the statements.
                let (predicate, statements) = match node {
                    Node::IfNode { .. } => {
                        let n = node.as_if_node().unwrap();
                        (n.predicate(), n.statements())
                    }
                    _ => {
                        let n = node.as_unless_node().unwrap();
                        (n.predicate(), n.statements())
                    }
                };
                self.visit(&predicate);
                if let Some(s) = statements {
                    for n in s.body().iter() {
                        self.visit_pattern(&n);
                    }
                }
            }
            Node::StatementsNode { .. } => {
                for n in node.as_statements_node().unwrap().body().iter() {
                    self.visit_pattern(&n);
                }
            }
            Node::ParenthesesNode { .. } => {
                if let Some(b) = node.as_parentheses_node().unwrap().body() {
                    self.visit_pattern(&b);
                }
            }
            Node::ArrayPatternNode { .. } => {
                let n = node.as_array_pattern_node().unwrap();
                if let Some(c) = n.constant() {
                    self.visit(&c);
                }
                for e in n.requireds().iter() {
                    self.visit_pattern(&e);
                }
                if let Some(r) = n.rest() {
                    self.visit_pattern(&r);
                }
                for e in n.posts().iter() {
                    self.visit_pattern(&e);
                }
            }
            Node::FindPatternNode { .. } => {
                let n = node.as_find_pattern_node().unwrap();
                if let Some(c) = n.constant() {
                    self.visit(&c);
                }
                self.visit_pattern(&n.left().as_node());
                for e in n.requireds().iter() {
                    self.visit_pattern(&e);
                }
                self.visit_pattern(&n.right().as_node());
            }
            Node::HashPatternNode { .. } => {
                let n = node.as_hash_pattern_node().unwrap();
                if let Some(c) = n.constant() {
                    self.visit(&c);
                }
                for e in n.elements().iter() {
                    self.visit_pattern(&e);
                }
                if let Some(r) = n.rest() {
                    self.visit_pattern(&r);
                }
            }
            Node::AssocNode { .. } => {
                let n = node.as_assoc_node().unwrap();
                self.visit(&n.key());
                self.visit_pattern(&n.value());
            }
            Node::ImplicitNode { .. } => {
                self.visit_pattern(&node.as_implicit_node().unwrap().value());
            }
            Node::AssocSplatNode { .. } => {
                if let Some(v) = node.as_assoc_splat_node().unwrap().value() {
                    self.visit_pattern(&v);
                }
            }
            Node::SplatNode { .. } => {
                if let Some(v) = node.as_splat_node().unwrap().expression() {
                    self.visit_pattern(&v);
                }
            }
            Node::CapturePatternNode { .. } => {
                let n = node.as_capture_pattern_node().unwrap();
                self.visit_pattern(&n.value());
                // The target is the `match_var` of `=> name`.
            }
            Node::AlternationPatternNode { .. } => {
                let n = node.as_alternation_pattern_node().unwrap();
                self.visit_pattern(&n.left());
                self.visit_pattern(&n.right());
            }
            _ => self.visit(node),
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    // lvasgn
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'pr>) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_local_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOperatorWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_local_variable_operator_write_node(self, node);
    }

    fn visit_local_variable_or_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableOrWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_local_variable_or_write_node(self, node);
    }

    fn visit_local_variable_and_write_node(
        &mut self,
        node: &ruby_prism::LocalVariableAndWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_local_variable_and_write_node(self, node);
    }

    fn visit_local_variable_target_node(
        &mut self,
        node: &ruby_prism::LocalVariableTargetNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.location());
    }

    // ivasgn
    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_instance_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOperatorWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_instance_variable_operator_write_node(self, node);
    }

    fn visit_instance_variable_or_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableOrWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_instance_variable_or_write_node(self, node);
    }

    fn visit_instance_variable_and_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableAndWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_instance_variable_and_write_node(self, node);
    }

    fn visit_instance_variable_target_node(
        &mut self,
        node: &ruby_prism::InstanceVariableTargetNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.location());
    }

    // cvasgn
    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'pr>) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_class_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOperatorWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_class_variable_operator_write_node(self, node);
    }

    fn visit_class_variable_or_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableOrWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_class_variable_or_write_node(self, node);
    }

    fn visit_class_variable_and_write_node(
        &mut self,
        node: &ruby_prism::ClassVariableAndWriteNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_class_variable_and_write_node(self, node);
    }

    fn visit_class_variable_target_node(
        &mut self,
        node: &ruby_prism::ClassVariableTargetNode<'pr>,
    ) {
        self.check_loc(node.name().as_slice(), &node.location());
    }

    // gvasgn
    fn visit_global_variable_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableWriteNode<'pr>,
    ) {
        self.check_global(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.check_global(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_global_variable_operator_write_node(self, node);
    }

    fn visit_global_variable_or_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableOrWriteNode<'pr>,
    ) {
        self.check_global(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_global_variable_or_write_node(self, node);
    }

    fn visit_global_variable_and_write_node(
        &mut self,
        node: &ruby_prism::GlobalVariableAndWriteNode<'pr>,
    ) {
        self.check_global(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_global_variable_and_write_node(self, node);
    }

    fn visit_global_variable_target_node(
        &mut self,
        node: &ruby_prism::GlobalVariableTargetNode<'pr>,
    ) {
        self.check_global(node.name().as_slice(), &node.location());
    }

    // lvar
    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        self.check_label(node.name().as_slice(), &node.location());
    }

    fn visit_it_local_variable_read_node(
        &mut self,
        node: &ruby_prism::ItLocalVariableReadNode<'pr>,
    ) {
        if self.cfg.ruby34 {
            self.check_loc(b"it", &node.location());
        }
    }

    // Arguments
    fn visit_required_parameter_node(&mut self, node: &ruby_prism::RequiredParameterNode<'pr>) {
        self.check_loc(node.name().as_slice(), &node.location());
    }

    fn visit_optional_parameter_node(&mut self, node: &ruby_prism::OptionalParameterNode<'pr>) {
        self.check_loc(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_optional_parameter_node(self, node);
    }

    fn visit_rest_parameter_node(&mut self, node: &ruby_prism::RestParameterNode<'pr>) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check_loc(name.as_slice(), &loc);
        }
    }

    fn visit_required_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::RequiredKeywordParameterNode<'pr>,
    ) {
        self.check_label(node.name().as_slice(), &node.name_loc());
    }

    fn visit_optional_keyword_parameter_node(
        &mut self,
        node: &ruby_prism::OptionalKeywordParameterNode<'pr>,
    ) {
        self.check_label(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_optional_keyword_parameter_node(self, node);
    }

    fn visit_keyword_rest_parameter_node(
        &mut self,
        node: &ruby_prism::KeywordRestParameterNode<'pr>,
    ) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check_loc(name.as_slice(), &loc);
        }
    }

    fn visit_block_parameter_node(&mut self, node: &ruby_prism::BlockParameterNode<'pr>) {
        if let (Some(name), Some(loc)) = (node.name(), node.name_loc()) {
            self.check_loc(name.as_slice(), &loc);
        }
    }

    // Patterns and named captures bind no Parser `lvasgn`.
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

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        self.visit_call_node(&node.call());
    }

    // Non-ASCII "constants" under the Parser gem.
    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'pr>) {
        self.constant_asgn(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_constant_write_node(self, node);
    }

    fn visit_constant_operator_write_node(
        &mut self,
        node: &ruby_prism::ConstantOperatorWriteNode<'pr>,
    ) {
        self.constant_asgn(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_constant_operator_write_node(self, node);
    }

    fn visit_constant_or_write_node(&mut self, node: &ruby_prism::ConstantOrWriteNode<'pr>) {
        self.constant_asgn(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_constant_or_write_node(self, node);
    }

    fn visit_constant_and_write_node(&mut self, node: &ruby_prism::ConstantAndWriteNode<'pr>) {
        self.constant_asgn(node.name().as_slice(), &node.name_loc());
        ruby_prism::visit_constant_and_write_node(self, node);
    }

    fn visit_constant_target_node(&mut self, node: &ruby_prism::ConstantTargetNode<'pr>) {
        self.constant_asgn(node.name().as_slice(), &node.location());
    }

    fn visit_constant_read_node(&mut self, node: &ruby_prism::ConstantReadNode<'pr>) {
        let name = node.name().as_slice();
        if self.cfg.whitequark && non_ascii(name) {
            let loc = node.location();
            let scope = *self.stack.last().unwrap();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            self.reads.push((scope, name.to_vec(), begin, end));
        }
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        ruby_prism::visit_call_node(self, node);
        // `match_with_lvasgn` (Parser's `match_op`): only the infix
        // `/re/ =~ x` (not `.=~`, `&.=~` or a parenthesised regexp) with a
        // regexp literal without interpolation declares its group names.
        if !self.cfg.whitequark
            || node.name().as_slice() != b"=~"
            || node.call_operator_loc().is_some()
        {
            return;
        }
        if let Some(re) = node.receiver().and_then(|r| r.as_regular_expression_node()) {
            // `n`/`e`/`s` re-encode the source (`String#encode`); not
            // modelled, so nothing is declared.
            if re.is_ascii_8bit() || re.is_euc_jp() || re.is_windows_31j() {
                return;
            }
            let at = node.location().end() as usize;
            for name in regexp_names(re.content_loc().as_slice(), re.is_extended()) {
                if non_ascii(&name) {
                    self.declare(&name, at);
                }
            }
        }
    }

    // Heredoc bodies (lexing order).
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            let body = node.content_loc().start() as usize;
            self.heredoc(&o, Some(body), node.closing_loc());
        }
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        let body = node.content_loc().start() as usize;
        self.heredoc(&node.opening_loc(), Some(body), Some(node.closing_loc()));
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if let Some(o) = node.opening_loc() {
            let body = node
                .parts()
                .iter()
                .next()
                .map(|n| n.location().start() as usize);
            self.heredoc(&o, body, node.closing_loc());
        }
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        let body = node
            .parts()
            .iter()
            .next()
            .map(|n| n.location().start() as usize);
        self.heredoc(&node.opening_loc(), body, Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }

    // Parser static environments.
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        self.scoped(false, |w| {
            if let Some(p) = node.parameters() {
                w.visit_parameters_node(&p);
            }
            if let Some(b) = node.body() {
                w.visit(&b);
            }
        });
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        self.scoped(false, |w| {
            if let Some(b) = node.body() {
                w.visit(&b);
            }
        });
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.visit(&node.constant_path());
        self.scoped(false, |w| {
            if let Some(b) = node.body() {
                w.visit(&b);
            }
        });
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        self.scoped(false, |w| {
            if let Some(b) = node.body() {
                w.visit(&b);
            }
        });
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.scoped(true, |w| ruby_prism::visit_block_node(w, node));
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.scoped(true, |w| ruby_prism::visit_lambda_node(w, node));
    }
}
