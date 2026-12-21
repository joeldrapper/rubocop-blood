//! `Style/ModuleFunction`, matched on Prism's AST.
//!
//! Upstream's `on_module` looks at the module body's direct statements:
//! the children of a Parser `begin` body (two or more statements, or a lone
//! parenthesized statement, see [`parser_begin_children`]), else the body
//! itself (a lone statement, or a `rescue`/`ensure` body, which matches
//! nothing). The matchers are plain `send`s, so `&.`, a receiver, a literal
//! block or a `&blk` argument all prevent a match:
//!
//! * `(send nil? :module_function)`: no arguments;
//! * `(send nil? :extend self)`: exactly one `self` argument (`extend
//!   (self)` is a `begin`, not `self`);
//! * `(send nil? :private ...)`: any arguments (only checked in the
//!   `module_function` style, where one such statement silences the module).
//!
//! The offense is the statement; it is corrected by replacing it with the
//! other form, except in the `forbidden` style, whose corrector block adds
//! nothing (so the offense is not correctable). `config/default.yml` spells
//! the key `Autocorrect: false`, which upstream never reads: the correction
//! is only gated by `SafeAutoCorrect: false` (it runs under `-A`), which the
//! runner applies.

use super::util::{offense, parser_begin_children};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, ModuleNode, Node};

pub const COP_NAME: &str = "Style/ModuleFunction";

const MODULE_FUNCTION_MSG: &str = "Use `module_function` instead of `extend self`.";
const EXTEND_SELF_MSG: &str = "Use `extend self` instead of `module_function`.";
const FORBIDDEN_MSG: &str = "Do not use `module_function` or `extend self`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ModuleFunction),
    notes: "verified 0 diffs: spec corpus, 5 default repos, all 3 EnforcedStyles + TargetRubyVersion 2.7/3.4 + Preview on 4 repos, edge files (CRLF, BOM, multibyte, tabs, heredoc, comments, &., _1/it); autocorrect -a/-A on spec+rails/mastodon/sinatra+edge in every style",
};

pub struct ModuleFunction;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    ModuleFunction,
    ExtendSelf,
    Forbidden,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for ModuleFunction {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::ModuleFunction,
            Some(v) => match v.as_str() {
                Some("module_function") => Style::ModuleFunction,
                Some("extend_self") => Style::ExtendSelf,
                Some("forbidden") => Style::Forbidden,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.nodes(), self.style)
    }
}

pub fn check(nodes: &super::nodes::NodeIndex<'_>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        style,
        offenses: vec![],
    };
    for (_, node) in nodes.of(super::nodes::Kind::ModuleNode) {
        v.on_module(&node.as_module_node().unwrap());
    }
    v.offenses
}

struct Checker {
    style: Style,
    offenses: Vec<Offense>,
}

/// A receiverless, non-`&.` call without a literal block or `&blk`.
fn plain_send<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    (call.receiver().is_none()
        && !call.is_safe_navigation()
        && call.block().is_none()
        && call.name().as_slice() == name)
        .then_some(call)
}

/// `(send nil? :module_function)`.
fn module_function_node(node: &Node<'_>) -> bool {
    plain_send(node, b"module_function").is_some_and(|c| c.arguments().is_none())
}

/// `(send nil? :extend self)`.
fn extend_self_node(node: &Node<'_>) -> bool {
    plain_send(node, b"extend").is_some_and(|c| {
        c.arguments().is_some_and(|a| {
            let args = a.arguments();
            args.len() == 1 && args.iter().all(|n| n.as_self_node().is_some())
        })
    })
}

/// `(send nil? :private ...)`: a `&blk` is an argument, a literal block
/// wraps the send.
fn private_directive(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.receiver().is_none()
            && !c.is_safe_navigation()
            && c.name().as_slice() == b"private"
            && c.block().is_none_or(|b| b.as_block_node().is_none())
    })
}

impl Checker {
    fn on_module(&mut self, node: &ModuleNode<'_>) {
        let Some(body) = node.body() else {
            return;
        };
        let nodes =
            parser_begin_children(&body).unwrap_or_else(|| match body.as_statements_node() {
                Some(s) => s.body().iter().collect(),
                None => vec![body],
            });
        match self.style {
            Style::ModuleFunction => {
                if nodes.iter().any(private_directive) {
                    return;
                }
                for n in &nodes {
                    if extend_self_node(n) {
                        self.add(n, Some("module_function"));
                    }
                }
            }
            Style::ExtendSelf => {
                for n in &nodes {
                    if module_function_node(n) {
                        self.add(n, Some("extend self"));
                    }
                }
            }
            Style::Forbidden => {
                for n in &nodes {
                    if extend_self_node(n) || module_function_node(n) {
                        self.add(n, None);
                    }
                }
            }
        }
    }

    fn add(&mut self, node: &Node<'_>, replacement: Option<&str>) {
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let message = match self.style {
            Style::ModuleFunction => MODULE_FUNCTION_MSG,
            Style::ExtendSelf => EXTEND_SELF_MSG,
            Style::Forbidden => FORBIDDEN_MSG,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            replacement.map(|r| {
                vec![Edit {
                    begin,
                    end,
                    replacement: r.as_bytes().to_vec(),
                    replacement_json: None,
                }]
            }),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<String> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&crate::cops::nodes::NodeIndex::build(&result.node()), style)
            .into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn module_function_style() {
        let s = Style::ModuleFunction;
        assert_eq!(run("module T\n  extend self\nend", s), vec!["extend self"]);
        assert_eq!(
            run("module T\n  extend(self)\n  def a; end\nend", s),
            vec!["extend(self)"]
        );
        assert_eq!(
            run("module T\n  (extend self)\nend", s),
            vec!["extend self"]
        );
        assert!(run("module T\n  extend self\n  private\nend", s).is_empty());
        assert!(run("module T\n  extend self\n  private def a; end\nend", s).is_empty());
        assert_eq!(
            run("module T\n  extend self\n  private { }\nend", s),
            vec!["extend self"]
        );
        assert!(run("module T\n  extend self, Foo\nend", s).is_empty());
        assert!(run("module T\n  extend (self)\nend", s).is_empty());
        assert!(run("module T\n  self.extend self\nend", s).is_empty());
        assert!(run("class T\n  extend self\nend", s).is_empty());
        assert!(run("module T\n  def a; extend self; end\nend", s).is_empty());
        assert!(run("module T\n  extend self\nrescue\nend", s).is_empty());
        assert!(run("module T\n  ((extend self))\nend", s).is_empty());
        assert_eq!(
            run("module A\n  module B\n    extend self\n  end\nend", s),
            vec!["extend self"]
        );
    }

    #[test]
    fn extend_self_and_forbidden_styles() {
        let s = Style::ExtendSelf;
        assert_eq!(
            run("module T\n  module_function\nend", s),
            vec!["module_function"]
        );
        assert_eq!(
            run("module T\n  module_function()\n  private\nend", s),
            vec!["module_function()"]
        );
        assert!(run("module T\n  module_function :a\nend", s).is_empty());
        assert!(run("module T\n  module_function(&b)\nend", s).is_empty());
        let f = Style::Forbidden;
        assert_eq!(
            run(
                "module T\n  module_function\n  extend self\n  private\nend",
                f
            ),
            vec!["module_function", "extend self"]
        );
        let r = ruby_prism::parse(b"module T\n  extend self\nend");
        assert!(!check(&crate::cops::nodes::NodeIndex::build(&r.node()), f)[0].correctable);
    }
}
