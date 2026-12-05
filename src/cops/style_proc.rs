//! `Style/Proc`, matched on Prism's AST.
//!
//! Upstream matches `(any_block $(send (const {nil? cbase} :Proc) :new) ...)`:
//! a call with a literal block (any parameter flavour) whose `send` part is
//! `Proc.new` / `::Proc.new` (also `Proc::new`) with no arguments (a `&blk`
//! is an argument in Parser, and with it there is no literal block anyway)
//! and no safe navigation. The offense is the `send` range (empty parens
//! included), corrected to `proc`.

use super::util::{is_global_const, literal_block, offense, send_range};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/Proc";

const MSG: &str = "Use `proc` instead of `Proc.new`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ProcCop),
    notes: "0 diffs: spec corpus (g01 Ruby 2.7, g02 Ruby 3.4 parser_prism) incl. -a/-A; \
            real-world corpus own + default config, --only Style/Proc, -a and -A with --only \
            (no options to vary); fixtures at Ruby 2.7/3.3/3.4 for Proc.new/::Proc.new/Proc::new, \
            do/brace blocks, empty parens, numblock/itblock/|it| param, Proc.new(&blk), \
            Proc.new &blk, Proc&.new {}, bare Proc.new, Proc.new(1) {}, Foo::Proc/Proc::Proc, \
            nested, chained .call/.(), receiver and .new on separate lines with comments between, \
            comment inside parens or after do, CRLF, ISO-8859-1, UTF-8, invalid UTF-8, \
            disable directives (offenses, edits and -a/-A output)",
};

pub struct ProcCop;

struct Configured;

impl super::NativeCop for ProcCop {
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
        check(&file.parse.node())
    }
}

pub fn check(root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker { offenses: vec![] };
    v.visit(root);
    v.offenses
}

struct Checker {
    offenses: Vec<Offense>,
}

fn proc_new(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"new"
        && !call.is_safe_navigation()
        && call.arguments().is_none()
        && literal_block(call).is_some()
        && call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Proc"]))
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if proc_new(node) {
            let (begin, end) = send_range(node);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: b"proc".to_vec(),
                    replacement_json: None,
                }]),
            ));
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node())
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(run("Proc.new { |n| n }"), vec!["Proc.new"]);
        assert_eq!(run("::Proc.new { _1 }"), vec!["::Proc.new"]);
        assert_eq!(run("Proc.new { it }"), vec!["Proc.new"]);
        assert_eq!(run("Proc.new() do end"), vec!["Proc.new()"]);
        assert_eq!(run("Proc::new {}"), vec!["Proc::new"]);
        assert_eq!(
            run("f(Proc.new { Proc.new {} })"),
            vec!["Proc.new", "Proc.new"]
        );
    }

    #[test]
    fn no_offenses() {
        assert!(run("proc { |n| n }").is_empty());
        assert!(run("Proc.new").is_empty());
        assert!(run("Proc.new(&blk)").is_empty());
        assert!(run("Proc.new(1) {}").is_empty());
        assert!(run("Proc&.new {}").is_empty());
        assert!(run("Foo::Proc.new {}").is_empty());
        assert!(run("Proc.create {}").is_empty());
    }
}
