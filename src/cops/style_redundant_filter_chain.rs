//! `Style/RedundantFilterChain`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send`/`csend` named
//! `any?`, `empty?`, `none?`, `one?`, `many?` or `present?` that has no
//! arguments and no literal block of its own, and matches
//!
//! ```text
//! (call {(any_block $(call _ {:select :filter :find_all}) ...)
//!        $(call _ {:select :filter :find_all} block_pass_type?)}
//!       $pred)
//! ```
//!
//! `many?`/`present?` only count with `AllCops: ActiveSupportExtensionsEnabled`.
//! The offense runs from the filter call's selector to the end of the
//! predicate's selector; the correction removes from the end of the filter
//! expression (its block, or its `(&blk)`) to the end of the predicate's
//! selector and replaces the filter's selector with the preferred method.
//! Parser-vs-Prism mapping:
//!
//! * `send`/`csend` = a Prism CallNode (`&.` only changes the flag).
//! * Parser's arguments include a block-pass: Prism's BlockArgumentNode in
//!   `block`. So the predicate must have neither arguments nor any `block`,
//!   and the block-pass filter form has exactly the BlockArgumentNode and
//!   no arguments.
//! * The block filter form is a filter CallNode with a BlockNode (any
//!   flavour: `block`, `numblock`, `itblock` are all `any_block`) and no
//!   arguments. Its Prism location (which includes the block) is Parser's
//!   `block` node range.
//! * `super`/`zsuper`/`yield` are not CallNodes, so they never match, as in
//!   Parser where they are not `send`s.
//! * The predicates all end in `?`, so they cannot be attribute targets of an
//!   op-assign (no `op_asgn` sends to visit).

use super::util::{has_parser_args, literal_block, offense};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Style/RedundantFilterChain";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantFilterChain),
    notes: "Verified vs 1.92.3: 0 diffs copdiff (spec+default/src, 34 offenses), difftest repos+rubocop specs (32), -a/-A repos+minicorpus (64); ActiveSupportExtensionsEnabled false/true x Ruby 2.7/3.3/3.4 x parser_whitequark/parser_prism, Enabled-only .rubocop.yml w/o --only; edges: &., block-pass/anon &, numblock/itblock, heredoc, CRLF, multibyte, comments in chain. Upstream quirk kept: select(&b).any?() -> any?(&b)().",
};

pub struct RedundantFilterChain;

pub struct Cfg {
    active_support: bool,
}

impl super::NativeCop for RedundantFilterChain {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let active_support = config
            .all_cops("ActiveSupportExtensionsEnabled")
            .is_some_and(Value::truthy);
        Ok(Box::new(Cfg { active_support }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            active_support: self.active_support,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        // `REPLACEMENT_METHODS` values are Symbols (the removal is a String).
        let len = file.source.raw.len();
        for o in &mut w.offenses {
            o.corrector =
                super::util::symbol_corrector(len, &o.edits, |e| !e.replacement.is_empty());
        }
        w.offenses
    }
}

struct Walker {
    active_support: bool,
    offenses: Vec<Offense>,
}

/// `REPLACEMENT_METHODS[pred]`, and whether `pred` is one of `RAILS_METHODS`.
fn replacement(pred: &[u8]) -> Option<(&'static str, bool)> {
    match pred {
        b"any?" => Some(("any?", false)),
        b"empty?" => Some(("none?", false)),
        b"none?" => Some(("none?", false)),
        b"one?" => Some(("one?", false)),
        b"many?" => Some(("many?", true)),
        b"present?" => Some(("any?", true)),
        _ => None,
    }
}

fn is_filter(name: &[u8]) -> bool {
    matches!(name, b"select" | b"filter" | b"find_all")
}

impl Walker {
    fn on_send(&mut self, call: &CallNode<'_>) {
        let pred = call.name();
        let Some((prefer, rails)) = replacement(pred.as_slice()) else {
            return;
        };
        // `node.arguments? || node.block_literal?`
        if call.arguments().is_some() || call.block().is_some() {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        let Some(filter) = receiver.as_call_node() else {
            return;
        };
        if !is_filter(filter.name().as_slice()) || filter.arguments().is_some() {
            return;
        }
        // Either a literal block, or exactly one argument that is a block-pass.
        if literal_block(&filter).is_none() && !has_parser_args(&filter) {
            return;
        }
        if rails && !self.active_support {
            return;
        }
        let (Some(fsel), Some(psel)) = (filter.message_loc(), call.message_loc()) else {
            return;
        };
        let begin = fsel.start() as usize;
        let end = psel.end() as usize;
        let message = format!(
            "Use `{prefer}` instead of `{}.{}`.",
            String::from_utf8_lossy(filter.name().as_slice()),
            String::from_utf8_lossy(pred.as_slice())
        );
        let edits = vec![
            Edit {
                begin: fsel.start() as usize,
                end: fsel.end() as usize,
                replacement: prefer.as_bytes().to_vec(),
                replacement_json: None,
            },
            Edit {
                begin: receiver.location().end() as usize,
                end,
                replacement: vec![],
                replacement_json: None,
            },
        ];
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(edits),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
