//! `Style/StderrPuts`, matched on Prism's AST.
//!
//! Upstream matches `(send {(gvar :$stderr) (const {nil? cbase} :STDERR)}
//! :puts $_ ...)`: a `puts` call (no safe navigation; there is no `on_csend`)
//! on `$stderr`, `STDERR` or `::STDERR` with at least one argument. In
//! Parser a `&blk` is an argument, so a Prism `BlockArgumentNode` counts as
//! one; a literal block does not. The offense covers the receiver through
//! the selector (`$stderr.puts`, also `$stderr::puts`) and is replaced with
//! `warn`; the message names the receiver's source, a `.` and `puts`.

use super::util::{is_global_const, offense};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/StderrPuts";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StderrPuts),
    notes: "zero diffs: spec corpus, real-world corpus (default and own config), autocorrect -a/-A",
};

pub struct StderrPuts;

struct Configured;

impl super::NativeCop for StderrPuts {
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

fn stderr_puts(call: &CallNode<'_>) -> bool {
    call.name().as_slice() == b"puts"
        && !call.is_safe_navigation()
        && (call.arguments().is_some()
            || call
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some()))
        && call.receiver().is_some_and(|r| {
            r.as_global_variable_read_node()
                .is_some_and(|g| g.name().as_slice() == b"$stderr")
                || is_global_const(&r, &[b"STDERR"])
        })
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if stderr_puts(node)
            && let (Some(receiver), Some(selector)) = (node.receiver(), node.message_loc())
        {
            let begin = node.location().start() as usize;
            let end = selector.end() as usize;
            let recv = receiver.location();
            let message = format!(
                "Use `warn` instead of `{}.puts` to allow such output to be disabled.",
                String::from_utf8_lossy(recv.as_slice())
            );
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                message,
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: b"warn".to_vec(),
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

    fn run(src: &str) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    fn ranges(src: &str) -> Vec<String> {
        run(src).into_iter().map(|(r, _)| r).collect()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            run("::STDERR.puts('hello')"),
            vec![(
                "::STDERR.puts".to_string(),
                "Use `warn` instead of `::STDERR.puts` to allow such output to be disabled."
                    .to_string()
            )]
        );
        assert_eq!(ranges("$stderr.puts 'a'"), vec!["$stderr.puts"]);
        assert_eq!(ranges("STDERR::puts(x)"), vec!["STDERR::puts"]);
        assert_eq!(ranges("$stderr.puts(&blk)"), vec!["$stderr.puts"]);
        assert_eq!(ranges("$stderr.puts(*a) {}"), vec!["$stderr.puts"]);
        assert_eq!(
            ranges("$stderr.puts($stderr.puts(1))"),
            vec!["$stderr.puts", "$stderr.puts"]
        );
    }

    #[test]
    fn no_offenses() {
        assert!(ranges("$stderr.puts").is_empty());
        assert!(ranges("$stderr.puts {}").is_empty());
        assert!(ranges("STDERR.puts()").is_empty());
        assert!(ranges("$stderr&.puts 'a'").is_empty());
        assert!(ranges("Foo::STDERR.puts 'a'").is_empty());
        assert!(ranges("$stdout.puts 'a'").is_empty());
        assert!(ranges("$stderr.print 'a'").is_empty());
        assert!(ranges("puts 'a'").is_empty());
    }
}
