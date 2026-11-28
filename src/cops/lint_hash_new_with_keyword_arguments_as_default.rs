//! `Lint/HashNewWithKeywordArgumentsAsDefault`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `(send (const {nil? (cbase)} :Hash)
//! :new $[hash !braces?])` in `on_send` (no `on_csend`), skips a hash whose
//! only pair has a `:capacity` symbol key, and flags the hash. The
//! correction wraps the hash in `{`/`}` when the call is parenthesized, and
//! otherwise replaces the gap between the selector and the hash with `({`
//! and inserts `})` after the hash. Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.` (`csend` is not handled
//!   upstream). `Hash::new` is a `send` too.
//! * `(const {nil? (cbase)} :Hash)` = a ConstantReadNode `Hash` or a
//!   ConstantPathNode `::Hash` without a parent (`util::is_global_const`).
//! * Exactly one argument in Parser's sense: Prism's arguments hold one
//!   node and there is no block-pass (`&blk` is an argument in Parser).
//! * A `hash` without braces = Prism's KeywordHashNode (a braced hash is a
//!   HashNode). Its location is the Parser hash's expression.
//! * `pairs` = the AssocNode elements (AssocSplatNode is a `kwsplat`, not a
//!   pair). `key.respond_to?(:value) && key.value == :capacity` only holds
//!   for a `sym` key (the only basic literal whose value is a Symbol) =
//!   a SymbolNode whose unescaped value is `capacity` (`capacity:`,
//!   `:capacity =>`, `"capacity":`, `capacity:` shorthand all are `sym`).
//!   A `dsym` has no `value`.
//! * `parenthesized?` = Prism's `closing_loc` is `)`; `loc.selector` =
//!   `message_loc`.

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Lint/HashNewWithKeywordArgumentsAsDefault";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashNewWithKeywordArgumentsAsDefault),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), stress file (capacity keys, \
            kwsplat, `&blk`, `&.`, `::Hash`, `Hash::new`, blocks, multiline); \
            autocorrect -a/-A (repos, specs). No options.",
};

const MSG: &str = "Use a hash literal instead of keyword arguments.";

pub struct HashNewWithKeywordArgumentsAsDefault;

pub struct Cfg;

impl super::NativeCop for HashNewWithKeywordArgumentsAsDefault {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            len: file.source.raw.len(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    len: usize,
    offenses: Vec<Offense>,
}

impl Walker {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() || call.name().as_slice() != b"new" {
            return;
        }
        if !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Hash"]))
        {
            return;
        }
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(hash) = args.iter().next().and_then(|a| a.as_keyword_hash_node()) else {
            return;
        };
        let pairs: Vec<_> = hash
            .elements()
            .iter()
            .filter_map(|e| e.as_assoc_node())
            .collect();
        if pairs.len() == 1
            && pairs[0]
                .key()
                .as_symbol_node()
                .is_some_and(|s| s.unescaped() == b"capacity")
        {
            return;
        }
        let loc = hash.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let mut corrector = Corrector::new(self.len);
        let parenthesized = call.closing_loc().is_some_and(|c| c.as_slice() == b")");
        let ok = if parenthesized {
            corrector.wrap(begin, end, "{", "}").is_ok()
        } else {
            let sel_end = call.message_loc().map_or(begin, |m| m.end() as usize);
            corrector.replace(sel_end, begin, "({").is_ok()
                && corrector.insert_after(begin, end, "})").is_ok()
        };
        let mut o = offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            None,
        );
        o.correctable = true;
        if ok {
            o.corrector = Some(corrector);
        }
        self.offenses.push(o);
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
