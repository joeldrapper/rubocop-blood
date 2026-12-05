//! `Style/SwapValues`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_asgn` for every `lvasgn`, `ivasgn`,
//! `cvasgn`, `gvasgn` and `casgn` whose parent is neither an `mlhs` nor a
//! shorthand assignment, and looks at its next two Parser siblings
//! (`right_siblings.take(2)`): when all three are such assignments and they
//! swap two values through the first one (`tmp = x; x = y; y = tmp`,
//! compared by source text), it reports the first assignment and replaces
//! the whole lines from it to the third with `x, y = y, x`.
//!
//! Siblings are any Parser node's children, not just statements, so the
//! port enumerates every Prism shape whose Parser node can hold three
//! assignments in a row: statement lists (`begin`/`kwbegin`, two or more
//! statements), call/`super`/`yield`/`return`/`next`/`break` arguments
//! (Prism's `ArgumentsNode`, also of index writes and targets), array
//! elements, `rescue` exception lists, `when` (conditions then body), `if`
//! (`[cond, then, else]`), `unless` (`[cond, else, then]`) and `for`
//! (`[var, collection, body]`). Every other Parser node has fewer than
//! three children that can be assignments, or a non-node between them.
//!
//! `lhs` is the variable name, or for constants `'::' if absolute?` plus
//! `const_name`, which spells a non-constant scope as nothing
//! (`foo::Y` is `::Y`, `foo::Bar::Y` is `::Bar::Y`, neither absolute).
//! `rhs` is the value's source.
//!
//! A `for` whose variable is a plain target and whose collection and body
//! are assignments (`for t in x = y do y = t end`) raises upstream: the
//! variable's `lvasgn` has no value (`undefined method 'source' for nil`).
//! We report the same cop error at the variable.

use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, Visit};

pub const COP_NAME: &str = "Style/SwapValues";
pub const COP: super::Cop = super::Cop {
    native: Some(&SwapValues),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 corpus variants, -a/-A (corpus + spec mini corpus); fixtures for all assignment types, ::Const/foo::Const const_name quirk, call/super/yield/return/array/if/unless/when/rescue siblings, csend, _1/it at 2.6/3.4, for-loop NoMethodError, overlapping-correction ClobberingError, directives, heredocs, CRLF, ISO-8859-1, SafeAutoCorrect/AutoCorrect false",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct SwapValues;

impl super::NativeCop for SwapValues {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters. `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }
}

struct Configured {
    safe: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut errors = vec![];
        let mut offenses = check(file.source, &file.parse.node(), &mut errors);
        let src = file.source;
        for at in errors {
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(super::util::line0(src, at) as u64 + 1),
                column: Some(super::util::column(src, at) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source' for nil".into(),
            });
        }
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Runs the cop over one parsed file; pushes onto `errors` the start of each
/// assignment whose callback raises upstream.
pub fn check(source: &SourceFile, root: &Node<'_>, errors: &mut Vec<usize>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
        errors,
    };
    v.visit(root);
    v.offenses
}

/// A simple assignment (`SIMPLE_ASSIGNMENT_TYPES`) as the cop reads it.
struct Asgn {
    begin: usize,
    end: usize,
    /// `lhs(node)`, as UTF-8 buffer bytes.
    lhs: Vec<u8>,
    /// `rhs(node)`: the value's source; `None` for a target with no value.
    rhs: Option<Vec<u8>>,
}

struct Checker<'a> {
    source: &'a SourceFile,
    offenses: Vec<Offense>,
    errors: &'a mut Vec<usize>,
}

impl Checker<'_> {
    fn text(&self, loc: &Location<'_>) -> Vec<u8> {
        let mut out = vec![];
        self.source
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut out);
        out
    }

    /// `const_name` of a Parser `const` scope (`nil` for anything else).
    fn const_name(&self, node: &Node<'_>) -> Vec<u8> {
        if let Some(c) = node.as_constant_read_node() {
            return self.text(&c.location());
        }
        if let Some(p) = node.as_constant_path_node() {
            let name = p.name_loc();
            return self.path_name(p.parent(), &name);
        }
        vec![]
    }

    /// `const_name` of a `const`/`casgn` with this scope and name.
    fn path_name(&self, parent: Option<Node<'_>>, name: &Location<'_>) -> Vec<u8> {
        let short = self.text(name);
        match parent {
            None => short,
            Some(p) => {
                let mut out = self.const_name(&p);
                out.extend_from_slice(b"::");
                out.extend_from_slice(&short);
                out
            }
        }
    }

    /// `ConstantNode#absolute?` for a scope (`None` is `cbase`).
    fn absolute(parent: Option<&Node<'_>>) -> bool {
        let Some(last) = parent else {
            return true;
        };
        let Some(mut p) = last.as_constant_path_node() else {
            return false;
        };
        loop {
            match p.parent() {
                None => return true,
                Some(x) => match x.as_constant_path_node() {
                    Some(q) => p = q,
                    None => return false,
                },
            }
        }
    }

    fn casgn_lhs(&self, parent: Option<Node<'_>>, name: &Location<'_>) -> Vec<u8> {
        let mut out = vec![];
        if Self::absolute(parent.as_ref()) {
            out.extend_from_slice(b"::");
        }
        out.extend_from_slice(&self.path_name(parent, name));
        out
    }

    /// The assignment `node` is, if it is one of `SIMPLE_ASSIGNMENT_TYPES`
    /// with a value.
    fn asgn(&self, node: &Node<'_>) -> Option<Asgn> {
        let loc = node.location();
        let (lhs, value) = if let Some(n) = node.as_local_variable_write_node() {
            (self.text(&n.name_loc()), n.value())
        } else if let Some(n) = node.as_instance_variable_write_node() {
            (self.text(&n.name_loc()), n.value())
        } else if let Some(n) = node.as_class_variable_write_node() {
            (self.text(&n.name_loc()), n.value())
        } else if let Some(n) = node.as_global_variable_write_node() {
            (self.text(&n.name_loc()), n.value())
        } else if let Some(n) = node.as_constant_write_node() {
            (self.text(&n.name_loc()), n.value())
        } else {
            let n = node.as_constant_path_write_node()?;
            let t = n.target();
            (self.casgn_lhs(t.parent(), &t.name_loc()), n.value())
        };
        Some(Asgn {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            lhs,
            rhs: Some(self.text(&value.location())),
        })
    }

    /// A `for` variable that is a Parser assignment without a value.
    fn target(&self, node: &Node<'_>) -> Option<Asgn> {
        let simple = node.as_local_variable_target_node().is_some()
            || node.as_instance_variable_target_node().is_some()
            || node.as_class_variable_target_node().is_some()
            || node.as_global_variable_target_node().is_some()
            || node.as_constant_target_node().is_some()
            || node.as_constant_path_target_node().is_some();
        simple.then(|| {
            let loc = node.location();
            Asgn {
                begin: loc.start() as usize,
                end: loc.end() as usize,
                lhs: vec![],
                rhs: None,
            }
        })
    }

    /// A Parser body: one statement is itself, more are a `begin`.
    fn body(&self, stmts: Option<ruby_prism::StatementsNode<'_>>) -> Option<Asgn> {
        let stmts = stmts?.body();
        if stmts.len() != 1 {
            return None;
        }
        self.asgn(&stmts.iter().next()?)
    }

    fn else_body(&self, node: Option<Node<'_>>) -> Option<Asgn> {
        self.body(node?.as_else_node()?.statements())
    }

    /// `on_asgn` for every assignment of a Parser children list.
    fn siblings(&mut self, list: Vec<Option<Asgn>>) {
        for w in list.windows(3) {
            let [Some(tmp), Some(x), Some(y)] = w else {
                continue;
            };
            let Some(tmp_rhs) = &tmp.rhs else {
                self.errors.push(tmp.begin);
                continue;
            };
            let (Some(x_rhs), Some(y_rhs)) = (&x.rhs, &y.rhs) else {
                continue;
            };
            if x.lhs != *tmp_rhs || y.lhs != *x_rhs || *y_rhs != tmp.lhs {
                continue;
            }
            let mut replacement = x.lhs.clone();
            replacement.extend_from_slice(b", ");
            replacement.extend_from_slice(x_rhs);
            replacement.extend_from_slice(b" = ");
            replacement.extend_from_slice(x_rhs);
            replacement.extend_from_slice(b", ");
            replacement.extend_from_slice(&x.lhs);
            let src = self.source;
            let message = format!(
                "Replace this and assignments at lines {} and {} with `{}`.",
                super::util::line0(src, x.begin) + 1,
                super::util::line0(src, y.begin) + 1,
                String::from_utf8_lossy(&replacement)
            );
            let edit = Edit {
                begin: super::util::line_start_of(src, tmp.begin),
                end: super::util::line_end_of(&src.raw, y.end),
                replacement,
                replacement_json: None,
            };
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                begin: tmp.begin,
                end: tmp.end,
                correctable: true,
                edits: vec![edit],
                ..Default::default()
            });
        }
    }

    fn nodes<'pr>(&self, it: impl Iterator<Item = Node<'pr>>) -> Vec<Option<Asgn>> {
        it.map(|n| self.asgn(&n)).collect()
    }
}

/// Overrides the default visits of the node types that can hold three
/// Parser siblings in a row (typed fields such as a body's
/// `StatementsNode` are visited without the generic enter hook).
macro_rules! visits {
    ($($method:ident: $ty:ident),* $(,)?) => {
        impl<'pr> Visit<'pr> for Checker<'_> {
            $(
                fn $method(&mut self, node: &ruby_prism::$ty<'pr>) {
                    self.parent(node.as_node());
                    ruby_prism::$method(self, node);
                }
            )*
        }
    };
}

visits! {
    visit_statements_node: StatementsNode,
    visit_arguments_node: ArgumentsNode,
    visit_array_node: ArrayNode,
    visit_rescue_node: RescueNode,
    visit_when_node: WhenNode,
    visit_if_node: IfNode,
    visit_unless_node: UnlessNode,
    visit_for_node: ForNode,
}

impl Checker<'_> {
    /// Checks the Parser children of `node`.
    fn parent(&mut self, node: Node<'_>) {
        let list = if let Some(s) = node.as_statements_node() {
            let body = s.body();
            if body.len() < 3 {
                return;
            }
            self.nodes(body.iter())
        } else if let Some(a) = node.as_arguments_node() {
            self.nodes(a.arguments().iter())
        } else if let Some(a) = node.as_array_node() {
            self.nodes(a.elements().iter())
        } else if let Some(r) = node.as_rescue_node() {
            self.nodes(r.exceptions().iter())
        } else if let Some(w) = node.as_when_node() {
            let mut l = self.nodes(w.conditions().iter());
            l.push(self.body(w.statements()));
            l
        } else if let Some(i) = node.as_if_node() {
            vec![
                self.asgn(&i.predicate()),
                self.body(i.statements()),
                self.else_body(i.subsequent()),
            ]
        } else if let Some(u) = node.as_unless_node() {
            vec![
                self.asgn(&u.predicate()),
                u.else_clause().and_then(|e| self.body(e.statements())),
                self.body(u.statements()),
            ]
        } else if let Some(f) = node.as_for_node() {
            vec![
                self.target(&f.index()),
                self.asgn(&f.collection()),
                self.body(f.statements()),
            ]
        } else {
            return;
        };
        if list.len() >= 3 {
            self.siblings(list);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> (Vec<(String, String, String)>, Vec<usize>) {
        let source = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(src.as_bytes());
        let mut errors = vec![];
        let offs = check(&source, &parse.node(), &mut errors);
        (
            offs.iter()
                .map(|o| {
                    (
                        src[o.begin..o.end].to_string(),
                        o.message.clone(),
                        format!(
                            "{}..{}={}",
                            o.edits[0].begin,
                            o.edits[0].end,
                            String::from_utf8_lossy(&o.edits[0].replacement)
                        ),
                    )
                })
                .collect(),
            errors,
        )
    }

    #[test]
    fn top_level() {
        assert_eq!(run("a\nt = x; x = y; y = t\n").0.len(), 1);
        assert_eq!(run("t = x\nx = y\ny = t\n").0.len(), 1);
    }

    #[test]
    fn basic() {
        let (o, e) = run("  tmp = x # c\nx = y\ny = tmp # d\nz\n");
        assert!(e.is_empty());
        assert_eq!(o.len(), 1);
        assert_eq!(o[0].0, "tmp = x");
        assert_eq!(
            o[0].1,
            "Replace this and assignments at lines 2 and 3 with `x, y = y, x`."
        );
        assert_eq!(o[0].2, "0..31=x, y = y, x");
    }

    #[test]
    fn constants() {
        let (o, _) = run("t = ::X\n::X = Foo::Y\nFoo::Y = t\n");
        assert_eq!(o[0].2, "0..31=::X, Foo::Y = Foo::Y, ::X");
        let (o, _) = run("t = ::Y\n::Y = ::Y\nfoo::Y = t\n");
        assert_eq!(o.len(), 1);
    }

    #[test]
    fn contexts() {
        for s in [
            "foo(t = x, x = y, y = t)",
            "return t = x, x = y, y = t",
            "[t = x, x = y, y = t]",
            "if t = x then x = y else y = t end",
            "unless t = x then y = t else x = y end",
            "case z\nwhen t = x, x = y then y = t\nend",
            "a[t = x, x = y] = y = t",
            "begin; rescue t = x, x = y, y = t; end",
        ] {
            assert_eq!(run(s).0.len(), 1, "{s}");
        }
        for s in ["x, y = y, x", "tmp = x\nx = y\ny = not_a_tmp", "a, (t = x)"] {
            assert!(run(s).0.is_empty(), "{s}");
        }
    }

    #[test]
    fn for_raises() {
        let (o, e) = run("for t in x = y do y = t end");
        assert!(o.is_empty());
        assert_eq!(e, vec![4]);
    }
}
