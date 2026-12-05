//! `Lint/UselessAssignment`, on the shared VariableForce port
//! (`mixins::variable_force`).
//!
//! Upstream (rubocop 1.92.3) joins `VariableForce` and, after leaving each
//! scope, walks the scope's variables (declaration order) and each
//! variable's assignments (last first), flagging every assignment that is
//! not `used?`, unless the variable starts with `_`, the assignment lies in
//! a node ignored as part of a chained assignment, or the variable is read
//! by the condition of the nearest enclosing loop.
//!
//! Parser-vs-Prism mapping: all of it lives in the force's [`Tree`], a
//! Parser-shaped mirror of Prism's AST (see `mixins/variable_force.rs`).
//! What this file relies on:
//!
//! * the offense is at `loc.name` of the `lvasgn` (`LocalVariableWriteNode`
//!   name, a `LocalVariableTargetNode`, the name of `a += 1`), or at the
//!   regexp of a `match_with_lvasgn` (`/(?<a>.)/ =~ s`, Prism's
//!   `MatchWriteNode`);
//! * `chained_assignment?`: an `lvasgn` whose value is a Parser `send`
//!   (a Prism call that is not `&.`, without a
//!   literal block) or another `lvasgn`;
//! * the autocorrections make upstream's corrector calls: `remove` of
//!   ` => e`, `replace` of the target with `_` (multiple, splat and `for`
//!   assignments), `remove` of the `=` of `+=` and `wrap` of the operand in
//!   parentheses (`operand_requires_parentheses?`, judged on Parser types),
//!   `replace` of
//!   the regexp with `(?<a>` turned into `(?:`, and `remove` of `a = `
//!   (or `replace` with `[` plus `insert_after` `]` for `a = 1, 2`);
//! * "Did you mean": `NameSimilarity.find_similar_name` over the scope's
//!   receiverless argument-less sends and its variables, with Ruby 3.3's
//!   `DidYouMean::SpellChecker` (Jaro-Winkler, then Levenshtein) below.
//!   Its `sort_by!` on the Float distances is Ruby 3.3's
//!   `rb_uniform_intro_sort_2` (not stable on more than 16 words), ported
//!   as `uniform_sort` so ties come out in Ruby's order.
//! * variable names reach messages and the named-capture correction
//!   transcoded to UTF-8 (`decode_bytes`, `buffer_bytes`), as Parser's
//!   symbols and buffer are for a Shift_JIS or other non-UTF-8 source.
//!
//! Upstream's cops share one VariableForce, so the `NoMethodError` below
//! (a `HookError`) also stops the other joined cops
//! (`Lint/UnusedBlockArgument`, ...) for the rest of the file: they find
//! where with [`abort_event`] (`VariableForce::run_joined`).

use super::mixins::variable_force::{
    AsgnId, Child, Hooks, NodeId, ScopeId, Tree, Type, VarId, VariableForce,
};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Lint/UselessAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&UselessAssignment),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), all 30k \
            rubocop spec snippets at Ruby 2.7 and 3.4 (offenses and -A), edge \
            files (2.7/3.4, CRLF, Shift_JIS, loop-assignment literal equality \
            incl. parser_whitequark's `- 1` fold), autocorrect -a/-A on rails/mastodon/\
            discourse and the spec corpus; on the shared VariableForce \
            (mixins/variable_force.rs); its HookError (a `for` with a \
            nested mlhs) stops the other VariableForce cops too, as \
            upstream's shared force does",
};

pub struct UselessAssignment;

pub struct Cfg;

impl super::NativeCop for UselessAssignment {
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
        let tree = file.variable_force_tree();
        let mut checker = Checker::new(file, &tree, false);
        VariableForce::run_joined(&tree, &mut checker, COP_NAME, file);
        checker.offenses
    }
}

/// Where this cop's hook raises on `file` (the ordinal of the
/// `after_leaving_scope` call), for the other cops sharing the force
/// (`VariableForce::run_joined`). Reports nothing.
pub fn abort_event(tree: &Tree<'_>, file: &super::FileContext<'_>) -> Option<usize> {
    let mut checker = Checker::new(file, tree, true);
    VariableForce::run(tree, &mut checker);
    checker.abort_event
}

struct Checker<'t, 'f, 'pr> {
    file: &'t super::FileContext<'f>,
    /// Upstream's hook raised: the force stopped.
    aborted: bool,
    /// Only finding where the hook raises ([`abort_event`]): no error.
    probe: bool,
    /// `after_leaving_scope` calls so far.
    leaves: usize,
    /// The `after_leaving_scope` call that raised.
    abort_event: Option<usize>,
    tree: &'t Tree<'pr>,
    offenses: Vec<Offense>,
    /// `ignored_nodes` (ranges).
    ignored: Vec<(usize, usize)>,
    /// `current_offense_locations`.
    locations: HashSet<(usize, usize)>,
    /// `collect_variable_like_names` per scope.
    names: HashMap<ScopeId, Vec<&'pr [u8]>>,
}

const MSG: &str = "Useless assignment to variable - `%s`.";

impl<'t, 'f, 'pr> Checker<'t, 'f, 'pr> {
    fn new(file: &'t super::FileContext<'f>, tree: &'t Tree<'pr>, probe: bool) -> Self {
        Checker {
            file,
            aborted: false,
            probe,
            leaves: 0,
            abort_event: None,
            tree,
            offenses: Vec::new(),
            ignored: Vec::new(),
            locations: HashSet::new(),
            names: HashMap::new(),
        }
    }
}

impl<'pr> Hooks<'pr> for Checker<'_, '_, 'pr> {
    fn after_leaving_scope(&mut self, vf: &VariableForce<'_, 'pr>, scope: ScopeId) {
        self.leaves += 1;
        for &v in &vf.scopes[scope].variables {
            if self.aborted {
                return;
            }
            self.check_for_unused_assignments(vf, v);
        }
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    fn check_for_unused_assignments(&mut self, vf: &VariableForce<'_, 'pr>, v: VarId) {
        if vf.should_be_unused(v) {
            return;
        }
        for &a in vf.variables[v].assignments.iter().rev() {
            if self.aborted {
                return;
            }
            self.check_for_unused_assignment(vf, v, a);
        }
    }

    fn check_for_unused_assignment(&mut self, vf: &VariableForce<'_, 'pr>, v: VarId, a: AsgnId) {
        let t = self.tree;
        let node = vf.assignments[a].node;
        if vf.assignment_used(a)
            || self.part_of_ignored_node(node)
            || self.variable_in_loop_condition(node, vf.variables[v].name)
        {
            return;
        }
        let message = self.message_for_useless_assignment(vf, v, a);
        let range = if vf.regexp_named_capture(a) {
            t.range(t.child_node(node, 0).unwrap())
        } else {
            t.nodes[node].name_loc.unwrap_or(t.range(node))
        };
        if self.locations.insert(range) {
            let uncorrectable = self.uncorrectable_assignment(node);
            if !uncorrectable && self.correction_raises(vf, a) {
                // `remove_local_variable_assignment_part` on an `lvasgn`
                // without a value (`for (a, b), c in x`): NoMethodError in
                // the corrector block, which `add_offense` runs only on an
                // enabled line. The force stops (`Force::HookError`).
                let line0 = crate::cops::util::line0(self.file.source, range.0);
                if self.file.enabled_line(COP_NAME, line0) {
                    if !self.probe {
                        self.file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: None,
                            column: None,
                            class: "NoMethodError".into(),
                            message: "undefined method `source_range' for nil".into(),
                        });
                    }
                    self.aborted = true;
                    self.abort_event = Some(self.leaves);
                    return;
                }
            }
            let corrector = if uncorrectable {
                None
            } else {
                self.autocorrect(vf, a)
            };
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message,
                begin: range.0,
                end: range.1,
                correctable: corrector.is_some(),
                corrector,
                ..Default::default()
            });
        }
        if self.chained_assignment(node) {
            self.ignored.push(t.range(node));
        }
    }

    fn part_of_ignored_node(&self, node: NodeId) -> bool {
        let (b, e) = self.tree.range(node);
        self.ignored.iter().any(|&(ib, ie)| ib <= b && ie >= e)
    }

    /// `variable_in_loop_condition?`.
    fn variable_in_loop_condition(&self, node: NodeId, name: &[u8]) -> bool {
        let t = self.tree;
        let Some(lp) = t
            .ancestors(node)
            .find(|&n| t.ty(n).is_loop() || t.ty(n).is_any_def())
        else {
            return false;
        };
        // `respond_to?(:condition)`: `while`/`until` (and their post forms).
        if !matches!(
            t.ty(lp),
            Type::While | Type::Until | Type::WhilePost | Type::UntilPost
        ) {
            return false;
        }
        let Some(cond) = t.child_node(lp, 0) else {
            return false;
        };
        if t.ty(cond) == Type::Lvar && t.nodes[cond].name == name {
            return true;
        }
        t.descendants(cond)
            .into_iter()
            .any(|d| t.ty(d) == Type::Lvar && t.nodes[d].name == name)
    }

    fn message_for_useless_assignment(
        &mut self,
        vf: &VariableForce<'_, 'pr>,
        v: VarId,
        a: AsgnId,
    ) -> String {
        let name = self
            .file
            .source
            .decode_bytes(vf.variables[v].name)
            .into_owned();
        let mut msg = MSG.replace("%s", &name);
        if vf.multiple_assignment(a) {
            msg.push_str(&format!(
                " Use `_` or `_{name}` as a variable name to indicate that it won't be used."
            ));
        } else if vf.operator_assignment(a) {
            let scope = vf.variables[v].scope;
            let rv = self.return_value_node_of_scope(vf, scope);
            if vf.meta_assignment_node(a) == rv && rv.is_some() {
                let op = String::from_utf8_lossy(vf.operator(a)).into_owned();
                let bare = op.strip_suffix('=').unwrap_or(&op);
                msg.push_str(&format!(" Use `{bare}` instead of `{op}`."));
            }
        } else if let Some(similar) = self.similar_name(vf, v) {
            msg.push_str(&format!(" Did you mean `{similar}`?"));
        }
        msg
    }

    fn return_value_node_of_scope(
        &self,
        vf: &VariableForce<'_, 'pr>,
        scope: ScopeId,
    ) -> Option<NodeId> {
        let t = self.tree;
        let body = vf.scope_body_node(scope)?;
        if t.ty(body) == Type::Begin {
            t.child_node(body, -1)
        } else {
            Some(body)
        }
    }

    fn similar_name(&mut self, vf: &VariableForce<'_, 'pr>, v: VarId) -> Option<String> {
        let scope = vf.variables[v].scope;
        let target = vf.variables[v].name;
        let names = self
            .names
            .entry(scope)
            .or_insert_with(|| collect_variable_like_names(vf, scope));
        let dictionary: Vec<String> = names
            .iter()
            .filter(|n| **n != target)
            .map(|n| self.file.source.decode_bytes(n).into_owned())
            .collect();
        spell::correct(&dictionary, &self.file.source.decode_bytes(target))
            .into_iter()
            .next()
    }

    /// `uncorrectable_assignment?`.
    fn uncorrectable_assignment(&self, node: NodeId) -> bool {
        let t = self.tree;
        self.sequential_assignment(node)
            || t.parent(node)
                .is_some_and(|p| matches!(t.ty(p), Type::OrAsgn | Type::AndAsgn))
    }

    fn sequential_assignment(&self, node: NodeId) -> bool {
        let t = self.tree;
        std::iter::once(node).chain(t.ancestors(node)).any(|n| {
            t.ty(n) == Type::Lvasgn
                && t.expression(n).is_some_and(|e| t.ty(e) == Type::Array)
                && t.descendants(n).iter().any(|&d| t.nodes[d].assignment)
        })
    }

    /// `chained_assignment?`.
    fn chained_assignment(&self, node: NodeId) -> bool {
        let t = self.tree;
        if t.ty(node) != Type::Lvasgn {
            return false;
        }
        t.expression(node)
            .is_some_and(|e| matches!(t.ty(e), Type::Send | Type::Lvasgn))
    }

    /// Whether `autocorrect` reaches `remove_local_variable_assignment_part`
    /// with no value to keep.
    fn correction_raises(&self, vf: &VariableForce<'_, 'pr>, a: AsgnId) -> bool {
        !(vf.exception_assignment(a)
            || vf.multiple_assignment(a)
            || vf.rest_assignment(a)
            || vf.for_assignment(a)
            || vf.operator_assignment(a)
            || vf.regexp_named_capture(a))
            && self.tree.expression(vf.assignments[a].node).is_none()
    }

    fn autocorrect(&self, vf: &VariableForce<'_, 'pr>, a: AsgnId) -> Option<Corrector> {
        let t = self.tree;
        let node = vf.assignments[a].node;
        let mut c = Corrector::new(t.src.len());
        if vf.exception_assignment(a) {
            // remove_exception_assignment_part
            let resbody = t.parent(node)?;
            let start = match t.child_node(resbody, 0) {
                Some(excs) => t.range(excs).1,
                None => t.nodes[resbody].op_loc?.1,
            };
            c.remove(start, t.range(node).1).ok()?;
        } else if vf.multiple_assignment(a) || vf.rest_assignment(a) || vf.for_assignment(a) {
            let (b, e) = t.range(node);
            c.replace(b, e, b"_".to_vec()).ok()?;
        } else if vf.operator_assignment(a) {
            let parent = t.parent(node)?;
            let op = t.nodes[parent].op_loc?;
            c.remove(op.1 - 1, op.1).ok()?;
            let value = t.expression(parent)?;
            if self.operand_requires_parentheses(value) {
                let (b, e) = t.range(value);
                c.wrap(b, e, b"(".to_vec(), b")".to_vec()).ok()?;
            }
        } else if vf.regexp_named_capture(a) {
            let re = t.child_node(node, 0)?;
            let name = vf.variables[vf.assignments[a].variable].name;
            let (b, e) = t.range(re);
            let mut src = Vec::new();
            self.file.source.buffer_bytes(b, e, &mut src);
            let mut pat = b"(?<".to_vec();
            pat.extend_from_slice(self.file.source.decode_bytes(name).as_bytes());
            pat.push(b'>');
            let mut out = src.clone();
            if let Some(i) = find(&src, &pat) {
                out.splice(i..i + pat.len(), b"(?:".iter().copied());
            }
            c.replace(b, e, out).ok()?;
        } else {
            // remove_local_variable_assignment_part
            let expr = t.expression(node)?;
            let name = t.nodes[node].name_loc?;
            let (eb, ee) = t.range(expr);
            let bracketed = t.nodes[expr]
                .prism
                .as_ref()
                .and_then(|p| p.as_array_node())
                .is_some_and(|arr| arr.opening_loc().is_some());
            if t.ty(expr) == Type::Array && !bracketed {
                c.replace(name.0, eb, b"[".to_vec()).ok()?;
                c.insert_after(eb, ee, b"]".to_vec()).ok()?;
            } else {
                c.remove(name.0, eb).ok()?;
            }
        }
        Some(c)
    }

    /// `operand_requires_parentheses?`.
    fn operand_requires_parentheses(&self, value: NodeId) -> bool {
        let t = self.tree;
        let mut node = value;
        if t.ty(node).is_any_block() {
            if !self.block_braces(node) {
                return true;
            }
            node = t.child_node(node, 0).unwrap_or(node);
        }
        match t.ty(node) {
            Type::Send | Type::Csend | Type::Yield | Type::Super => {
                return self.call_requires_parentheses(node);
            }
            _ => {}
        }
        if t.nodes[node].assignment {
            return t.ty(node) == Type::OpAsgn;
        }
        if matches!(
            t.ty(node),
            Type::Lvar | Type::Begin | Type::Kwbegin | Type::Zsuper | Type::Array | Type::Hash
        ) {
            return false;
        }
        let Some(p) = &t.nodes[node].prism else {
            return true;
        };
        use ruby_prism::Node as N;
        let ok = matches!(
            p,
            // basic literals
            N::StringNode { .. }
                | N::SourceFileNode { .. }
                | N::IntegerNode { .. }
                | N::SourceLineNode { .. }
                | N::FloatNode { .. }
                | N::SymbolNode { .. }
                | N::TrueNode { .. }
                | N::FalseNode { .. }
                | N::NilNode { .. }
                | N::ImaginaryNode { .. }
                | N::RationalNode { .. }
                // variables
                | N::InstanceVariableReadNode { .. }
                | N::GlobalVariableReadNode { .. }
                | N::ClassVariableReadNode { .. }
                | N::LocalVariableReadNode { .. }
                // const self begin kwbegin zsuper array hash dstr dsym xstr regexp
                | N::ConstantReadNode { .. }
                | N::ConstantPathNode { .. }
                | N::SourceEncodingNode { .. }
                | N::SelfNode { .. }
                | N::InterpolatedStringNode { .. }
                | N::InterpolatedSymbolNode { .. }
                | N::XStringNode { .. }
                | N::InterpolatedXStringNode { .. }
                | N::RegularExpressionNode { .. }
                | N::InterpolatedRegularExpressionNode { .. }
        );
        !ok
    }

    /// `braces?` of a block: its closing is `}`.
    fn block_braces(&self, block: NodeId) -> bool {
        let t = self.tree;
        let Some(head) = t.child_node(block, 0) else {
            return false;
        };
        let Some(p) = &t.nodes[head].prism else {
            return false;
        };
        let closing = if let Some(c) = p.as_call_node() {
            c.block()
                .and_then(|b| b.as_block_node())
                .map(|b| b.closing_loc())
        } else if let Some(l) = p.as_lambda_node() {
            Some(l.closing_loc())
        } else if let Some(s) = p.as_super_node() {
            s.block()
                .and_then(|b| b.as_block_node())
                .map(|b| b.closing_loc())
        } else if let Some(s) = p.as_forwarding_super_node() {
            s.block().map(|b| b.closing_loc())
        } else {
            None
        };
        closing.is_some_and(|c| c.as_slice() == b"}")
    }

    /// `call_requires_parentheses?`.
    fn call_requires_parentheses(&self, node: NodeId) -> bool {
        let t = self.tree;
        let n = &t.nodes[node];
        let is_call = matches!(n.ty, Type::Send | Type::Csend);
        let name = n.name;
        // prefix_not?: `not x`.
        if is_call
            && name == b"!"
            && !matches!(t.child(node, 0), Some(Child::Nil) | None)
            && n.name_loc.is_some_and(|(b, e)| &t.src[b..e] == b"not")
        {
            return true;
        }
        if is_call
            && !matches!(name, b"==" | b"===" | b"!=" | b"<=" | b">=" | b">" | b"<")
            && name.ends_with(b"=")
        {
            return false;
        }
        let (arguments, parenthesized) = match n.ty {
            Type::Send | Type::Csend => {
                let call = n.prism.as_ref().and_then(|p| p.as_call_node());
                (
                    n.children.len() > 2,
                    call.is_some_and(|c| c.closing_loc().is_some_and(|l| l.as_slice() == b")")),
                )
            }
            Type::Yield => {
                let y = n.prism.as_ref().and_then(|p| p.as_yield_node());
                (
                    !n.children.is_empty(),
                    y.is_some_and(|y| y.rparen_loc().is_some()),
                )
            }
            _ => {
                let s = n.prism.as_ref().and_then(|p| p.as_super_node());
                (
                    !n.children.is_empty(),
                    s.is_some_and(|s| s.rparen_loc().is_some()),
                )
            }
        };
        arguments && !parenthesized && !(is_call && name == b"[]")
    }
}

fn find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// `collect_variable_like_names`: receiverless sends without arguments in
/// the scope (traversal order), then the scope's variables.
fn collect_variable_like_names<'pr>(vf: &VariableForce<'_, 'pr>, scope: ScopeId) -> Vec<&'pr [u8]> {
    let t = vf.tree;
    let mut names: Vec<&'pr [u8]> = Vec::new();
    let mut seen: HashSet<&'pr [u8]> = HashSet::new();
    for n in vf.scope_each_node(scope) {
        if t.ty(n) == Type::Send
            && t.child(n, 0) == Some(Child::Nil)
            && t.nodes[n].children.len() == 2
        {
            let name = t.nodes[n].name;
            if seen.insert(name) {
                names.push(name);
            }
        }
    }
    for &v in &vf.scopes[scope].variables {
        let name = vf.variables[v].name;
        if seen.insert(name) {
            names.push(name);
        }
    }
    names
}

/// Ruby 3.3's `DidYouMean::SpellChecker#correct`.
mod spell {
    fn normalize(s: &str) -> Vec<char> {
        s.to_lowercase().chars().filter(|&c| c != '@').collect()
    }

    fn jaro(a: &[char], b: &[char]) -> f64 {
        let (s1, s2) = if a.len() > b.len() { (b, a) } else { (a, b) };
        let (len1, len2) = (s1.len(), s2.len());
        let mut m = 0.0f64;
        let mut t = 0.0f64;
        let range = (len2 / 2).saturating_sub(1);
        let mut flags1 = vec![false; len1];
        let mut flags2 = vec![false; len2 + range + 1];
        for i in 0..len1 {
            let last = i + range;
            let mut j = i.saturating_sub(range);
            while j <= last {
                if !flags2[j] && j < len2 && s1[i] == s2[j] {
                    flags2[j] = true;
                    flags1[i] = true;
                    m += 1.0;
                    break;
                }
                j += 1;
            }
        }
        let mut k = 0;
        for i in 0..len1 {
            if flags1[i] {
                let mut j = k;
                let mut index = k;
                while j < len2 {
                    index = j;
                    if flags2[j] {
                        k = j + 1;
                        break;
                    }
                    j += 1;
                }
                if s1[i] != s2[index] {
                    t += 1.0;
                }
            }
        }
        t = (t / 2.0).floor();
        if m == 0.0 {
            0.0
        } else {
            (m / len1 as f64 + m / len2 as f64 + (m - t) / m) / 3.0
        }
    }

    fn jaro_winkler(s1: &[char], s2: &[char]) -> f64 {
        let d = jaro(s1, s2);
        if d > 0.7 {
            let mut bonus = 0.0;
            for (i, c) in s1.iter().enumerate() {
                if s2.get(i) == Some(c) && i < 4 {
                    bonus += 1.0;
                } else {
                    break;
                }
            }
            d + bonus * 0.1 * (1.0 - d)
        } else {
            d
        }
    }

    fn levenshtein(s1: &[char], s2: &[char]) -> usize {
        let (n, m) = (s1.len(), s2.len());
        if n == 0 {
            return m;
        }
        if m == 0 {
            return n;
        }
        let mut d: Vec<usize> = (0..=m).collect();
        let mut x = 0;
        for (i1, c1) in s1.iter().enumerate() {
            let mut e = i1 + 1;
            for j in 0..m {
                let cost = usize::from(*c1 != s2[j]);
                x = (d[j + 1] + 1).min(e + 1).min(d[j] + cost);
                d[j] = e;
                e = x;
            }
            d[m] = x;
        }
        x
    }

    /// `enum_sort_by` with Float keys: Ruby 3.3's `rb_uniform_intro_sort_2`
    /// (enum.c), an introsort with an insertion sort for up to 16 elements.
    fn uniform_sort<T: Copy>(v: &mut [(f64, T)]) {
        let n = v.len();
        if n <= 1 || v.windows(2).all(|w| w[0].0 <= w[1].0) {
            return;
        }
        let d = (usize::BITS - n.leading_zeros() - 1) as usize;
        quicksort_intro(v, d << 1);
    }

    fn insertion_sort<T: Copy>(v: &mut [(f64, T)]) {
        for index in 1..v.len() {
            let tmp = v[index];
            let mut j = index;
            if tmp.0 < v[0].0 {
                while j > 0 {
                    v[j] = v[j - 1];
                    j -= 1;
                }
            } else {
                while tmp.0 < v[j - 1].0 {
                    v[j] = v[j - 1];
                    j -= 1;
                }
            }
            v[j] = tmp;
        }
    }

    fn heap_down<T: Copy>(v: &mut [(f64, T)], mut offset: usize, len: usize) {
        let tmp = v[offset];
        loop {
            let mut c = (offset << 1) + 1;
            if c > len {
                break;
            }
            if c < len && v[c].0 < v[c + 1].0 {
                c += 1;
            }
            // Ruby's `!(tmp < v[c])`.
            if tmp.0.partial_cmp(&v[c].0) != Some(std::cmp::Ordering::Less) {
                break;
            }
            v[offset] = v[c];
            offset = c;
        }
        v[offset] = tmp;
    }

    fn heapsort<T: Copy>(v: &mut [(f64, T)]) {
        let n = v.len();
        if n < 2 {
            return;
        }
        let mut offset = n >> 1;
        while offset > 0 {
            offset -= 1;
            heap_down(v, offset, n - 1);
        }
        let mut offset = n - 1;
        while offset > 0 {
            v.swap(0, offset);
            offset -= 1;
            heap_down(v, 0, offset);
        }
    }

    fn quicksort_intro<T: Copy>(v: &mut [(f64, T)], d: usize) {
        let n = v.len();
        if n <= 16 {
            insertion_sort(v);
            return;
        }
        if d == 0 {
            heapsort(v);
            return;
        }
        let (a, b, c) = (v[0].0, v[n >> 1].0, v[n - 1].0);
        // `med3_val`.
        let x = if a < b {
            if b < c {
                b
            } else if c < a {
                a
            } else {
                c
            }
        } else if c < b {
            b
        } else if a < c {
            a
        } else {
            c
        };
        let mut i: isize = 0;
        let mut j: isize = n as isize - 1;
        loop {
            while v[i as usize].0 < x {
                i += 1;
            }
            while x < v[j as usize].0 {
                j -= 1;
            }
            if i <= j {
                v.swap(i as usize, j as usize);
                i += 1;
                j -= 1;
            }
            if i > j {
                break;
            }
        }
        let j = (j + 1) as usize;
        let i = i as usize;
        if n - j > 1 {
            quicksort_intro(&mut v[j..], d - 1);
        }
        if i > 1 {
            quicksort_intro(&mut v[..i], d - 1);
        }
    }

    pub fn correct(dictionary: &[String], input: &str) -> Vec<String> {
        let ninput = normalize(input);
        let threshold = if ninput.len() > 3 { 0.834 } else { 0.77 };
        let words: Vec<&String> = dictionary
            .iter()
            .filter(|w| jaro_winkler(&normalize(w), &ninput) >= threshold)
            .filter(|w| w.as_str() != input)
            .collect();
        let mut keyed: Vec<(f64, &String)> = words
            .iter()
            .map(|w| (jaro_winkler(&w.chars().collect::<Vec<_>>(), &ninput), *w))
            .collect();
        uniform_sort(&mut keyed);
        let mut words: Vec<&String> = keyed.into_iter().map(|(_, w)| w).collect();
        words.reverse();
        let lthreshold = (ninput.len() as f64 * 0.25).ceil() as usize;
        let mut corrections: Vec<String> = words
            .iter()
            .filter(|c| levenshtein(&normalize(c), &ninput) <= lthreshold)
            .map(|s| s.to_string())
            .collect();
        if corrections.is_empty() {
            corrections = words
                .iter()
                .filter(|w| {
                    let w = normalize(w);
                    levenshtein(&w, &ninput) < ninput.len().min(w.len())
                })
                .take(1)
                .map(|s| s.to_string())
                .collect();
        }
        corrections
    }
}
