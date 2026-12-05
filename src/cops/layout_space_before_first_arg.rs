//! `Layout/SpaceBeforeFirstArg` (rubocop 1.92.3).
//!
//! Upstream's `on_send`/`on_csend` over Prism's `CallNode`s. Every Prism
//! call with arguments is a Parser `send`/`csend` except index reads and
//! writes (`a[1]`, `a[1] = 2`: Parser's `index`/`indexasgn`), which upstream
//! skips anyway as operator methods (`[]`, `[]=`). `super`, `yield`,
//! `return` and friends are other node types in both ASTs, so they are
//! never checked. A `&blk` argument is Prism's `block`, but an argument in
//! Parser, so it counts for `arguments?` and `first_argument`.
//!
//! Upstream's quirks are kept: `same_line?` compares the first argument
//! with the line where the whole call (its receiver) begins, not with the
//! method name's line, and the alignment check (`aligned_with_something?`
//! from [`super::mixins::preceding_following_alignment`]) gets the whole
//! first argument's range, even when it spans lines.

use super::FileContext;
use super::mixins::preceding_following_alignment::{Alignment, Rng};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};
use std::cell::OnceCell;
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceBeforeFirstArg),
    status: super::Status::Verified,
    notes: "Shares `PrecedingFollowingAlignment` (`src/cops/mixins`). 0 diffs: spec corpus \
            (also -A), 10 corpus variants, AllowForAlignment false and TargetRubyVersion 2.7 \
            on rails/discourse, -a/-A on rails/mastodon/discourse; native autocorrect.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceBeforeFirstArg";
const MSG: &str = "Put one space between the method name and the first argument.";

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// The native-cop hook.
pub struct SpaceBeforeFirstArg;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    pub allow_for_alignment: bool,
}

impl super::NativeCop for SpaceBeforeFirstArg {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            allow_for_alignment: cop_config
                .get("AllowForAlignment")
                .is_some_and(Value::truthy),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut v = Checker {
        file,
        cfg,
        alignment: OnceCell::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    v.visit(&file.parse.node());
    v.offenses
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    alignment: OnceCell<Alignment<'a>>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        // regular_method_call_with_arguments?
        let Some(first_arg) = first_argument(call) else {
            return;
        };
        let name = call.name().as_slice();
        if OPERATOR_METHODS.contains(&name) || call.is_attribute_write() {
            return;
        }
        // parenthesized?
        if call.closing_loc().is_some_and(|c| c.as_slice() == b")") {
            return;
        }
        let raw = &self.file.source.raw;
        let arg_begin = first_arg.begin;
        // `range_with_surrounding_space(first_arg, side: :left)`: spaces
        // and tabs, then newlines. A space that crosses a line is never an
        // offense (the argument is then not on the call's first line, which
        // `expect_params_after_method_name?` rejects), so only the spaces
        // and tabs are walked here.
        let mut space_begin = arg_begin;
        while space_begin > 0 && matches!(raw[space_begin - 1], b' ' | b'\t') {
            space_begin -= 1;
        }
        if arg_begin - space_begin == 1 {
            return;
        }
        if !self.expect_params_after_method_name(call, first_arg) {
            return;
        }
        if !self.seen.insert((space_begin, arg_begin)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin: space_begin,
            end: arg_begin,
            correctable: true,
            edits: vec![Edit {
                begin: space_begin,
                end: arg_begin,
                replacement: b" ".to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }

    fn expect_params_after_method_name(&self, call: &CallNode<'_>, first_arg: Rng) -> bool {
        // no_space_between_method_name_and_first_argument?
        if call
            .message_loc()
            .is_some_and(|m| m.end() as usize == first_arg.begin)
        {
            return true;
        }
        let idx = self.file.source.line_index();
        let call_line = idx.line_of(call.location().start() as usize);
        if idx.line_of(first_arg.begin) != call_line {
            return false;
        }
        !(self.cfg.allow_for_alignment
            && self
                .alignment
                .get_or_init(|| Alignment::new(self.file))
                .aligned_with_something(first_arg))
    }
}

/// `node.first_argument.source_range` in Parser's sense: a `&blk` is the
/// last argument.
fn first_argument(call: &CallNode<'_>) -> Option<Rng> {
    let loc = match call.arguments().and_then(|a| a.arguments().iter().next()) {
        Some(arg) => arg.location(),
        None => call.block()?.as_block_argument_node()?.location(),
    };
    Some(Rng {
        begin: loc.start() as usize,
        end: loc.end() as usize,
    })
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests;
