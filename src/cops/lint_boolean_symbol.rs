//! `Lint/BooleanSymbol`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `sym` whose value is `:true`
//! or `:false`, unless its parent is a `%i`/`%I` array. The (unsafe)
//! correction replaces the symbol with its source minus every `:`; for the
//! key of a colon-style pair (`true: 1`, `"true": 1`) it instead removes the
//! pair's `:` operator and replaces the key with `"<source> =>"`.
//! Parser-vs-Prism mapping:
//!
//! * `sym` = a Prism SymbolNode (`:true`, `:"true"`, `%s(true)`, labels,
//!   bare `alias`/`undef` names). Its value is `unescaped`. Prism's
//!   InterpolatedSymbolNode (Parser `dsym`) never matches. A quoted symbol
//!   whose content holds a raw newline is a `dsym` in Parser, but its value
//!   can never be `true`/`false`, so it needs no special case.
//! * A label's SymbolNode includes the trailing `:` (its `closing_loc` ends
//!   in `:`); Parser's `sym` stops before it and the `:` is the pair's
//!   operator, so the range drops that byte.
//! * `pair` = Prism AssocNode (in hashes, keyword arguments and hash
//!   patterns); `colon?` = the key is a label (no `=>` operator).
//! * The `%i`/`%I` parent = an ArrayNode whose `opening_loc` starts so.
//! * A hash pattern's value-less key (`in {true:}`, `in {"true":}`) is a
//!   Parser `match_var`, not a `pair` holding a `sym`: Prism gives an
//!   AssocNode whose value is an ImplicitNode around a
//!   LocalVariableTargetNode, and its key is skipped. A hash literal's
//!   shorthand (`{ true: }`) stays a `pair` and is flagged.

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::SymbolNode;

pub const COP_NAME: &str = "Lint/BooleanSymbol";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BooleanSymbol),
    notes: "0 diffs: spec corpus, 10 corpus runs (own/default config), \
            adversarial edges (escaped/quoted/%s symbols, labels, %i/%I, \
            alias/undef, hash-pattern shorthand keys, CRLF, Shift_JIS; \
            Ruby 2.7/3.3/3.4); no options; autocorrect a/A on \
            rails/mastodon/discourse and A on the spec corpus",
};

pub struct BooleanSymbol;

pub struct Cfg;

impl super::NativeCop for BooleanSymbol {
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
            src: file.source,
            offenses: vec![],
        };
        let nodes = file.nodes();
        for (id, node) in nodes.of(Kind::SymbolNode) {
            let sym = node.as_symbol_node().unwrap();
            let parent = nodes.parent_node(id);
            // `%i`/`%I` elements are not checked.
            if let Some(array) = parent.and_then(|p| p.as_array_node())
                && array.opening_loc().is_some_and(|o| {
                    o.as_slice().starts_with(b"%i") || o.as_slice().starts_with(b"%I")
                })
            {
                continue;
            }
            // A pair's key, unless it is a hash pattern's shorthand
            // (`in { true: }`), which binds a variable.
            if let Some(pair) = parent.and_then(|p| p.as_assoc_node())
                && pair.key().location().start() == sym.location().start()
            {
                let match_var = pair
                    .value()
                    .as_implicit_node()
                    .is_some_and(|i| i.value().as_local_variable_target_node().is_some());
                if !match_var {
                    w.on_sym(&sym, true);
                }
                continue;
            }
            w.on_sym(&sym, false);
        }
        w.offenses
    }
}

struct Walker<'s> {
    src: &'s SourceFile,
    offenses: Vec<Offense>,
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

impl Walker<'_> {
    /// `on_sym`; `pair_key` is set when the symbol is the key of a pair.
    fn on_sym(&mut self, sym: &SymbolNode<'_>, pair_key: bool) {
        let value = sym.unescaped();
        let boolean = match value {
            b"true" => "true",
            b"false" => "false",
            _ => return,
        };
        let begin = sym.location().start() as usize;
        let mut end = sym.location().end() as usize;
        let label = sym
            .closing_loc()
            .is_some_and(|c| c.as_slice().ends_with(b":"));
        if label {
            end -= 1;
        }
        let mut source = Vec::new();
        self.src.buffer_bytes(begin, end, &mut source);
        let edits = if pair_key && label {
            let mut repl = source;
            repl.extend_from_slice(b" =>");
            // Upstream removes the operator, then replaces the key; the
            // rewriter reports its edits in source order.
            vec![edit(begin, end, repl), edit(end, end + 1, vec![])]
        } else {
            let repl = source.into_iter().filter(|&b| b != b':').collect();
            vec![edit(begin, end, repl)]
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            format!("Symbol with a boolean name - you probably meant to use `{boolean}`."),
            begin,
            end,
            Some(edits),
        ));
    }
}
