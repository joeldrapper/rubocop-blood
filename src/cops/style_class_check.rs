//! `Style/ClassCheck`, matched on Prism's AST.
//!
//! Upstream's `on_send`/`on_csend` (restricted to `is_a?` and `kind_of?`)
//! flags every call of the method the style does not prefer, whatever its
//! receiver (none, `self`, `&.`, `::`) and arguments (none, several, a
//! block), at `loc.selector`, and replaces the selector with the other
//! name. In Prism those sends are the `CallNode`s with that name: the
//! write and target call forms (`a.b += 1`, `a.b, c = ...`) need a setter
//! name, which a `?` method cannot have, and `&:is_a?`, `def is_a?` or
//! `alias` are not sends.
//!
//! `EnforcedStyle` goes through `ConfigurableEnforcedStyle#style` (it must
//! be one of `SupportedStyles`); any other style goes to the bridge.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::CallNode;

pub const COP_NAME: &str = "Style/ClassCheck";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassCheck),
    notes: "zero diffs: spec corpus, 5 src+default repos, difftest -a/-A (rails/mastodon/discourse, specs); EnforcedStyle is_a?/kind_of? on default repos + specs; edge dir (csend, ::, self, no-receiver, numblock/itblock, heredoc, CRLF, disable comments, iso-8859-1) under each style incl. -a/-A file diffs",
};

pub struct ClassCheck;

/// The configured cop: the method name the style flags (the one it does
/// not prefer) and the one it is replaced with.
struct Configured {
    flagged: &'static [u8],
    preferred: &'static str,
}

impl super::NativeCop for ClassCheck {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = super::mixins::configurable_formatting::enforced_style(cop_config)?;
        let (flagged, preferred): (&'static [u8], &'static str) = match style.as_str() {
            "is_a?" => (b"kind_of?", "is_a?"),
            "kind_of?" => (b"is_a?", "kind_of?"),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Configured { flagged, preferred }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes(), self.flagged, self.preferred)
    }
}

pub fn check(
    nodes: &super::nodes::NodeIndex<'_>,
    flagged: &'static [u8],
    preferred: &'static str,
) -> Vec<Offense> {
    let current = std::str::from_utf8(flagged).unwrap_or_default();
    let mut v = Checker {
        flagged,
        preferred,
        message: format!("Prefer `Object#{preferred}` over `Object#{current}`."),
        offenses: vec![],
    };
    for (_, node) in nodes.calls() {
        v.check_call(&node);
    }
    v.offenses
}

struct Checker {
    flagged: &'static [u8],
    preferred: &'static str,
    message: String,
    offenses: Vec<Offense>,
}

impl Checker {
    fn check_call(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() == self.flagged
            && let Some(selector) = node.message_loc()
        {
            let (begin, end) = (selector.start() as usize, selector.end() as usize);
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: self.message.clone(),
                begin,
                end,
                correctable: true,
                edits: vec![Edit {
                    begin,
                    end,
                    replacement: self.preferred.as_bytes().to_vec(),
                    replacement_json: None,
                }],
                ..Offense::default()
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: &str) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let (flagged, preferred): (&'static [u8], &'static str) = match style {
            "is_a?" => (b"kind_of?", "is_a?"),
            _ => (b"is_a?", "kind_of?"),
        };
        let mut offs: Vec<_> = check(
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            flagged,
            preferred,
        )
        .into_iter()
        .map(|o| (o.begin, o.end, o.message))
        .collect();
        offs.sort();
        offs
    }

    #[test]
    fn is_a_style() {
        let msg = "Prefer `Object#is_a?` over `Object#kind_of?`.".to_string();
        assert_eq!(run("x.kind_of? y", "is_a?"), vec![(2, 10, msg.clone())]);
        assert_eq!(run("x&.kind_of?(y)", "is_a?"), vec![(3, 11, msg.clone())]);
        assert_eq!(run("kind_of?(y)", "is_a?"), vec![(0, 8, msg.clone())]);
        assert_eq!(run("x::kind_of? y { }", "is_a?"), vec![(3, 11, msg)]);
        assert!(run("x.is_a?(y)", "is_a?").is_empty());
        assert!(run("def kind_of?(x); end; [1].map(&:kind_of?)", "is_a?").is_empty());
    }

    #[test]
    fn kind_of_style() {
        let msg = "Prefer `Object#kind_of?` over `Object#is_a?`.".to_string();
        assert_eq!(run("x.is_a? y", "kind_of?"), vec![(2, 7, msg.clone())]);
        assert_eq!(run("x&.is_a?(y)", "kind_of?"), vec![(3, 8, msg)]);
        assert!(run("x.kind_of?(y)", "kind_of?").is_empty());
    }
}
