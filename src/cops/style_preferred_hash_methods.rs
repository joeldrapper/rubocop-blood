//! `Style/PreferredHashMethods`, matched on Prism's AST.
//!
//! Upstream's `on_send`/`on_csend` (restricted to `has_key?`, `has_value?`,
//! `key?`, `value?`) flags a `send`/`csend` with exactly one Parser argument
//! whose method name is offending for the `EnforcedStyle`, at
//! `node.loc.selector`, and corrects by replacing the selector.
//!
//! Parser to Prism:
//! - `send`/`csend` is a `CallNode` (safe navigation or not; a receiverless
//!   `has_key?(x)` is a `send` with a nil receiver and counts too). A call
//!   with a literal block is still a `send` below Parser's `block`, so the
//!   block does not matter.
//! - `node.arguments` is Prism's `arguments()` plus a block-pass argument
//!   (`&blk`, `&`), which Prism keeps in `block()`. A splat, a keyword hash
//!   or `...` is one argument in both trees.
//! - `node.loc.selector` is `message_loc()`; its source is the method name,
//!   so the replacement and the message agree.

use super::util::offense;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Style/PreferredHashMethods";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PreferredHashMethods),
    notes: "zero diffs: spec corpus, real-world corpus (own and default config), \
            EnforcedStyle: verbose, autocorrect -a/-A (repos and specs)",
};

pub struct PreferredHashMethods;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Short,
    Verbose,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for PreferredHashMethods {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(v) => match v.as_str() {
                Some("short") => Style::Short,
                Some("verbose") => Style::Verbose,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
            None => return Err("missing EnforcedStyle".to_string()),
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            style: self.style,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker {
    style: Style,
    offenses: Vec<Offense>,
}

impl Checker {
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        let offending: &[&[u8]] = match self.style {
            Style::Short => &[b"has_key?", b"has_value?"],
            Style::Verbose => &[b"key?", b"value?"],
        };
        if !offending.contains(&name) {
            return;
        }
        let args = node.arguments().map_or(0, |a| a.arguments().len())
            + usize::from(
                node.block()
                    .is_some_and(|b| b.as_block_argument_node().is_some()),
            );
        if args != 1 {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let current = String::from_utf8_lossy(name);
        let prefer = self.proper_method_name(&current);
        let selector_source = String::from_utf8_lossy(selector.as_slice());
        let replacement = self.proper_method_name(&selector_source);
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `Hash#{prefer}` instead of `Hash#{current}`."),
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

    fn proper_method_name(&self, method_name: &str) -> String {
        match self.style {
            Style::Verbose => format!("has_{method_name}"),
            Style::Short => method_name
                .strip_prefix("has_")
                .unwrap_or(method_name)
                .to_string(),
        }
    }
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
