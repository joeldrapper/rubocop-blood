//! `Style/OrAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two patterns:
//!
//! * `ternary_assignment?`, from `on_{lv,iv,cv,gv}asgn`:
//!   `(asgn _var (if (var _var) (var _var) $_))`, skipped when the captured
//!   else branch is nil or an `if` node;
//! * `unless_assignment?`, from `on_if`:
//!   `(if (var _var) nil? (asgn _var _))`.
//!
//! `_var` unifies the names (symbols with their sigils), so the variable
//! kinds always agree. The correction replaces the offending node with
//! `"#{name} ||= #{default.source}"`.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's `if` is Prism's `IfNode` (keyword, modifier, ternary, `elsif`)
//!   and `UnlessNode`, whose branches Parser swaps: `unless c then a else b`
//!   is `(if c b a)`.
//! * A branch is nil when its `StatementsNode` is absent or empty (an
//!   `else` with no body included), the single statement when it has one,
//!   and an implicit `begin` from the first statement to the last otherwise.
//! * An `elsif` is the `IfNode` in `subsequent`: an `if` else branch.
//! * An `in pattern if guard` is not an `if` in Parser, but its body is a
//!   pattern, which is never an assignment, so it cannot match.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    ClassVariableWriteNode, ElseNode, GlobalVariableWriteNode, IfNode, InstanceVariableWriteNode,
    LocalVariableWriteNode, Node, StatementsNode, UnlessNode, Visit,
};

pub const COP_NAME: &str = "Style/OrAssignment";

const MSG: &str = "Use the double pipe equals operator `||=` instead.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OrAssignment),
    notes: "Verified 2026-12-05 against 1.92.3: 0 diffs on offenses and on autocorrect -a/-A (spec corpus and full corpus), plus adversarial inputs at TargetRubyVersion 2.7 and 3.4 (unless/else swaps, elsif, multi-statement branches, nested offenses, CRLF, heredocs, `it`). An `elsif` offense ends at its else body (Parser has no `end` there). Ruby 3.4's bare `it` counts as `(lvar :it)`. Reproduces upstream `unless` quirk: `x = unless x then 1 else x end` corrects to `x ||= x`",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct OrAssignment;

impl super::NativeCop for OrAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No cop-specific parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured;

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let it_lvar = file.config.target_ruby_version() >= 3.4;
        check(file.source, &file.parse.node(), it_lvar)
    }
}

/// Runs the cop over one parsed file.
/// `it_lvar`: Ruby 3.4+, where Parser reads a bare `it` as `(lvar :it)`.
pub fn check(source: &SourceFile, root: &Node<'_>, it_lvar: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        it_lvar,
        offenses: Vec::new(),
    };
    v.visit(root);
    v.offenses
}

/// A Parser branch reconstructed from Prism: a single node, or an implicit
/// `begin` spanning several statements.
enum Branch<'pr> {
    Node(Node<'pr>),
    Begin(usize, usize),
}

impl<'pr> Branch<'pr> {
    fn range(&self) -> (usize, usize) {
        match self {
            Branch::Node(n) => {
                let l = n.location();
                (l.start() as usize, l.end() as usize)
            }
            Branch::Begin(b, e) => (*b, *e),
        }
    }

    fn node(&self) -> Option<&Node<'pr>> {
        match self {
            Branch::Node(n) => Some(n),
            Branch::Begin(..) => None,
        }
    }
}

fn branch<'pr>(stmts: Option<StatementsNode<'pr>>) -> Option<Branch<'pr>> {
    let body: Vec<Node<'pr>> = stmts?.body().iter().collect();
    match body.len() {
        0 => None,
        1 => body.into_iter().next().map(Branch::Node),
        _ => {
            let b = body[0].location().start() as usize;
            let e = body[body.len() - 1].location().end() as usize;
            Some(Branch::Begin(b, e))
        }
    }
}

fn else_body<'pr>(e: Option<ElseNode<'pr>>) -> Option<Branch<'pr>> {
    branch(e?.statements())
}

/// Parser's `(if cond if_branch else_branch)` for a Prism conditional.
struct ParserIf<'pr> {
    cond: Node<'pr>,
    if_branch: Option<Branch<'pr>>,
    else_branch: Option<Branch<'pr>>,
    /// Whether the else branch is itself an `if` (an `elsif`).
    else_is_if: bool,
    /// `unless?`: rubocop-ast's `else_branch` is then Parser's `children[1]`.
    unless: bool,
}

fn from_if<'pr>(node: &IfNode<'pr>) -> ParserIf<'pr> {
    let if_branch = branch(node.statements());
    let (else_branch, else_is_if) = match node.subsequent() {
        None => (None, false),
        Some(sub) => {
            if sub.as_if_node().is_some() {
                (Some(Branch::Node(sub)), true)
            } else if let Some(e) = sub.as_else_node() {
                let b = else_body(Some(e));
                let is_if = b.as_ref().and_then(|b| b.node()).is_some_and(is_if_type);
                (b, is_if)
            } else {
                (None, false)
            }
        }
    };
    ParserIf {
        cond: node.predicate(),
        if_branch,
        else_branch,
        else_is_if,
        unless: false,
    }
}

fn from_unless<'pr>(node: &UnlessNode<'pr>) -> ParserIf<'pr> {
    let if_branch = else_body(node.else_clause());
    let else_branch = branch(node.statements());
    let else_is_if = else_branch
        .as_ref()
        .and_then(|b| b.node())
        .is_some_and(is_if_type);
    ParserIf {
        cond: node.predicate(),
        if_branch,
        else_branch,
        else_is_if,
        unless: true,
    }
}

fn is_if_type(n: &Node<'_>) -> bool {
    n.as_if_node().is_some() || n.as_unless_node().is_some()
}

/// The name of `{lvar ivar cvar gvar}`.
fn var_name<'pr>(n: &Node<'pr>, it_lvar: bool) -> Option<&'pr [u8]> {
    if let Some(v) = n.as_local_variable_read_node() {
        Some(v.name().as_slice())
    } else if let Some(v) = n.as_instance_variable_read_node() {
        Some(v.name().as_slice())
    } else if let Some(v) = n.as_class_variable_read_node() {
        Some(v.name().as_slice())
    } else if it_lvar && n.as_it_local_variable_read_node().is_some() {
        // Ruby 3.4's `it` is `(lvar :it)` in Parser, a `send` before.
        Some(b"it")
    } else {
        n.as_global_variable_read_node()
            .map(|v| v.name().as_slice())
    }
}

/// `{lvasgn ivasgn cvasgn gvasgn}`: name, the name's range, and the value.
fn asgn<'pr>(n: &Node<'pr>) -> Option<(&'pr [u8], (usize, usize), Node<'pr>)> {
    let r = |l: ruby_prism::Location<'_>| (l.start() as usize, l.end() as usize);
    if let Some(a) = n.as_local_variable_write_node() {
        Some((a.name().as_slice(), r(a.name_loc()), a.value()))
    } else if let Some(a) = n.as_instance_variable_write_node() {
        Some((a.name().as_slice(), r(a.name_loc()), a.value()))
    } else if let Some(a) = n.as_class_variable_write_node() {
        Some((a.name().as_slice(), r(a.name_loc()), a.value()))
    } else if let Some(a) = n.as_global_variable_write_node() {
        Some((a.name().as_slice(), r(a.name_loc()), a.value()))
    } else {
        None
    }
}

fn parser_if<'pr>(n: &Node<'pr>) -> Option<ParserIf<'pr>> {
    if let Some(i) = n.as_if_node() {
        Some(from_if(&i))
    } else {
        n.as_unless_node().map(|u| from_unless(&u))
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    it_lvar: bool,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn add(&mut self, node: &Node<'_>, end: usize, name: (usize, usize), default: (usize, usize)) {
        let begin = node.location().start() as usize;
        let replacement = format!(
            "{} ||= {}",
            self.source.text(name.0, name.1),
            self.source.text(default.0, default.1)
        );
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// `on_lvasgn` and its aliases.
    fn on_asgn(&mut self, node: &Node<'_>) {
        let Some((name, name_range, value)) = asgn(node) else {
            return;
        };
        let Some(pif) = parser_if(&value) else {
            return;
        };
        if var_name(&pif.cond, self.it_lvar) != Some(name) {
            return;
        }
        let Some(Branch::Node(ib)) = &pif.if_branch else {
            return;
        };
        if var_name(ib, self.it_lvar) != Some(name) {
            return;
        }
        let Some(else_branch) = &pif.else_branch else {
            return;
        };
        if pif.else_is_if {
            return;
        }
        // Upstream's corrector takes `node.expression.else_branch`, which for
        // `unless` is the branch holding the variable, not the captured one:
        // `x = unless x then 1 else x end` becomes `x ||= x` (a quirk).
        let default = if pif.unless {
            let l = ib.location();
            (l.start() as usize, l.end() as usize)
        } else {
            else_branch.range()
        };
        self.add(node, node.location().end() as usize, name_range, default);
    }

    /// `on_if`.
    fn on_if(&mut self, node: &Node<'_>, pif: ParserIf<'_>) {
        let Some(name) = var_name(&pif.cond, self.it_lvar) else {
            return;
        };
        if pif.if_branch.is_some() {
            return;
        }
        let Some(Branch::Node(eb)) = &pif.else_branch else {
            return;
        };
        let Some((aname, name_range, value)) = asgn(eb) else {
            return;
        };
        if aname != name {
            return;
        }
        let l = value.location();
        // Parser's `elsif` node has no `end`: its expression stops at the
        // else body (here the assignment), where Prism's runs to `end`.
        let is_elsif = node
            .as_if_node()
            .and_then(|i| i.if_keyword_loc())
            .is_some_and(|k| k.as_slice() == b"elsif");
        let end = if is_elsif {
            eb.location().end() as usize
        } else {
            node.location().end() as usize
        };
        self.add(
            node,
            end,
            name_range,
            (l.start() as usize, l.end() as usize),
        );
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_local_variable_write_node(&mut self, node: &LocalVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node());
        ruby_prism::visit_local_variable_write_node(self, node);
    }

    fn visit_instance_variable_write_node(&mut self, node: &InstanceVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node());
        ruby_prism::visit_instance_variable_write_node(self, node);
    }

    fn visit_class_variable_write_node(&mut self, node: &ClassVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node());
        ruby_prism::visit_class_variable_write_node(self, node);
    }

    fn visit_global_variable_write_node(&mut self, node: &GlobalVariableWriteNode<'pr>) {
        self.on_asgn(&node.as_node());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        self.on_if(&node.as_node(), from_if(node));
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_if(&node.as_node(), from_unless(node));
        ruby_prism::visit_unless_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String)> {
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&file, &result.node(), true);
        crate::offense::sort(&mut offs);
        offs.iter()
            .map(|o| {
                (
                    o.begin,
                    o.end,
                    String::from_utf8(o.edits[0].replacement.clone()).unwrap(),
                )
            })
            .collect()
    }

    fn corrections(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(_, _, r)| r).collect()
    }

    #[test]
    fn ternary() {
        assert_eq!(corrections("x = x ? x : 1\n"), vec!["x ||= 1"]);
        assert_eq!(corrections("@x = @x ? @x : 1\n"), vec!["@x ||= 1"]);
        assert_eq!(corrections("@@x = @@x ? @@x : 1\n"), vec!["@@x ||= 1"]);
        assert_eq!(corrections("$x = $x ? $x : 1\n"), vec!["$x ||= 1"]);
        assert!(corrections("x = y ? x : 1\n").is_empty());
        assert!(corrections("x = x ? x : (y ? 1 : 2)\n").len() == 1);
        assert!(corrections("x = x ? x : y ? 1 : 2\n").is_empty());
        assert!(corrections("x = if x then x end\n").is_empty());
        assert!(corrections("x = if x then x elsif y then 1 end\n").is_empty());
        assert_eq!(
            corrections("x = if x\n  x\nelse\n  a\n  b\nend\n"),
            vec!["x ||= a\n  b"]
        );
        assert_eq!(
            corrections("x = unless x then 1 else x end\n"),
            vec!["x ||= x"]
        );
    }

    #[test]
    fn unless() {
        assert_eq!(
            corrections("x = 1\nunless x\n  x = 2\nend\n"),
            vec!["x ||= 2"]
        );
        assert_eq!(corrections("x = 1\nx = 2 unless x\n"), vec!["x ||= 2"]);
        assert_eq!(
            corrections("x = 1\nif x\nelse\n  x = 2\nend\n"),
            vec!["x ||= 2"]
        );
        assert!(corrections("unless x\n  x = 2\nend\n").is_empty());
        assert!(corrections("x = 1\nunless x\n  y = 2\nend\n").is_empty());
        assert!(corrections("x = 1\nunless x\n  x = 2\n  y\nend\n").is_empty());
        // An `elsif` ends at its else body, not at the shared `end`.
        assert_eq!(
            run("x = 1\nif a\nelsif x\nelse\n  x = 2\nend\n"),
            vec![(11, 31, "x ||= 2".to_string())]
        );
    }
}
