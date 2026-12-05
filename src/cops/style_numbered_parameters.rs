//! `Style/NumberedParameters`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has `on_numblock` only: with
//! `EnforcedStyle: disallow` it flags every `numblock`, otherwise (the
//! default `allow_single_line`) only a multiline one. The offense covers the
//! whole `numblock` node. `minimum_target_ruby_version 2.7` is applied by the
//! runner (and Parser only builds `numblock` from 2.7). No autocorrect.
//!
//! Parser-vs-Prism mapping:
//!
//! * `numblock` = a Prism BlockNode whose parameters are a
//!   NumberedParametersNode (an ItParametersNode is Parser's `itblock`,
//!   which the cop ignores), owned by a CallNode, SuperNode or
//!   ForwardingSuperNode, or a LambdaNode with NumberedParametersNode
//!   parameters (`-> { _1 }` is `(numblock (lambda) 1 ...)`).
//! * The `numblock` expression runs from the send's start to the block's
//!   end: the owner's Prism location (the LambdaNode's for `->`).
//! * `node.multiline?` is `BlockNode#multiline?`, i.e. the block's
//!   `loc.begin` (`{` / `do`) and `loc.end` are on different lines, so a
//!   multiline receiver chain with a one-line block is not multiline: the
//!   Prism block's `opening_loc` and `closing_loc` lines.
//! * Below TargetRubyVersion 2.7 Parser never builds a `numblock` (`_1` is
//!   a plain identifier), so the cop finds nothing. The runner normally
//!   skips the cop there, but a `# rubocop:enable` opt-in runs it at any
//!   target (upstream's `cop_opted_in?` bypasses the version check), and
//!   Prism still reports numbered parameters.
//! * `style` is `ConfigurableEnforcedStyle#style`, which raises for a style
//!   missing from `SupportedStyles` (only once a `numblock` is seen): such a
//!   configuration, or any style other than the two known ones, goes to the
//!   bridge.

use super::util::{line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, ForwardingSuperNode, LambdaNode, Location, Node, SuperNode, Visit,
};

pub const COP_NAME: &str = "Style/NumberedParameters";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NumberedParameters),
    notes: "Verified: spec corpus, 5 repos (own and default config), both \
            EnforcedStyle values at TargetRubyVersion 2.6/2.7/3.3/3.4, invalid styles, \
            edge files (lambdas, `super`, `&.`, `it`, CRLF, BOM, multibyte, heredocs, \
            `__END__`, opt-in comments). No autocorrect upstream.",
};

const MSG_DISALLOW: &str = "Avoid using numbered parameters.";
const MSG_MULTI_LINE: &str = "Avoid using numbered parameters for multi-line blocks.";

pub struct NumberedParameters;

pub struct Cfg {
    disallow: bool,
    /// Whether Parser builds `numblock`s at the target (2.7+).
    numblocks: bool,
}

impl super::NativeCop for NumberedParameters {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = cop_config
            .str("EnforcedStyle")
            .ok_or("EnforcedStyle is not a string")?;
        let disallow = match style {
            "disallow" => true,
            "allow_single_line" => false,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `style` raises unless the style is one of `SupportedStyles`.
        if !cop_config
            .strings("SupportedStyles")
            .iter()
            .any(|s| s == style)
        {
            return Err(format!("EnforcedStyle {style} is not in SupportedStyles"));
        }
        Ok(Box::new(Cfg {
            disallow,
            numblocks: config.target_ruby_version() >= 2.7,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if !self.numblocks {
            return vec![];
        }
        let mut w = Walker {
            disallow: self.disallow,
            source: file.source,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    disallow: bool,
    source: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn on_block(&mut self, owner: Location<'_>, block: Option<Node<'_>>) {
        if let Some(b) = block.as_ref().and_then(Node::as_block_node) {
            self.check(owner, &b);
        }
    }

    fn check(&mut self, owner: Location<'_>, block: &BlockNode<'_>) {
        if is_numbered(block.parameters()) {
            self.on_numblock(owner, block.opening_loc(), block.closing_loc());
        }
    }

    fn on_numblock(&mut self, owner: Location<'_>, open: Location<'_>, close: Location<'_>) {
        let message = if self.disallow {
            MSG_DISALLOW
        } else if line0(self.source, open.start() as usize)
            != line0(self.source, close.start() as usize)
        {
            MSG_MULTI_LINE
        } else {
            return;
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            owner.start() as usize,
            owner.end() as usize,
            None,
        ));
    }
}

fn is_numbered(params: Option<Node<'_>>) -> bool {
    params.is_some_and(|p| p.as_numbered_parameters_node().is_some())
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_block(node.location(), node.block());
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.on_block(node.location(), node.block());
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block() {
            self.check(node.location(), &b);
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        if is_numbered(node.parameters()) {
            self.on_numblock(node.location(), node.opening_loc(), node.closing_loc());
        }
        ruby_prism::visit_lambda_node(self, node);
    }
}
