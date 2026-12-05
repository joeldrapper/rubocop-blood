//! `Style/RedundantStructKeywordInit`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at `(call (const {nil? cbase} :Struct)
//! :new ...)` whose last Parser argument is a `hash` (braced or keyword
//! arguments; a block-pass is an argument in Parser, so `&blk` last skips
//! the call). Among the hash's `pair`s, any `keyword_init: false` skips the
//! call; every `keyword_init: true`/`nil` pair is an offense.
//!
//! The removal range, reproduced as upstream computes it:
//!
//! * when every `pair` of the hash is a `keyword_init` pair (kwsplats are
//!   not pairs and are ignored), from the end of the argument before the
//!   hash (when there is one) to the end of the pair, so a kwsplat between
//!   them is removed too;
//! * otherwise from the end of the pair's left sibling (any hash element)
//!   to the end of the pair, or from the pair to its right sibling.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantStructKeywordInit";

pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantStructKeywordInit),
    status: super::Status::Verified,
    notes: "0 diffs (offenses incl. correctable, -a/-A output): spec corpus, 10 corpus variants, difftest -a/-A (rubocop specs, sinatra, rubocop-rspec); TargetRubyVersion 3.1/3.2/3.3/4.0 and parser_whitequark at 3.3 on rails+discourse+edge files; SafeAutoCorrect true, AutoCorrect false; edge files: true/false/nil/other/`(true)` values, duplicate and mixed keyword_init pairs, `::Struct`/`Foo::Struct`/`Struct::new`/`&.`, kwsplats, braced hash, string/quoted/`%s`/escaped-symbol keys, value omission, `&blk`/anonymous `&`/`*`/`**`, blocks/numblock/`it`, heredoc args, comments and disable directives in the removed range, CRLF, BOM, tabs, multibyte, ISO-8859-1, `__END__`; upstream's removal ranges reproduced (a kwsplat before the pair is removed, `{keyword_init: true}` leaves a stray `}`, comments between the previous argument and the pair are removed)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantStructKeywordInit;

struct Configured {
    safe: bool,
}

impl super::NativeCop for RedundantStructKeywordInit {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; the target Ruby minimum (3.2) is applied by the
        // runner. `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder { offenses: vec![] };
        finder.visit(&file.parse.node());
        let mut offenses = finder.offenses;
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

struct Finder {
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Finder {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `keyword_init: true` / `keyword_init: nil`.
    Redundant,
    /// `keyword_init: false`.
    False,
    Other,
}

/// `(pair (sym :keyword_init) {(true) (nil)})` / `(pair (sym :keyword_init) (false))`.
fn pair_kind(elem: &Node<'_>) -> Kind {
    let Some(assoc) = elem.as_assoc_node() else {
        return Kind::Other;
    };
    let key = assoc.key();
    let Some(sym) = key.as_symbol_node() else {
        return Kind::Other;
    };
    if sym.unescaped() != b"keyword_init" {
        return Kind::Other;
    }
    let value = assoc.value();
    if value.as_true_node().is_some() || value.as_nil_node().is_some() {
        Kind::Redundant
    } else if value.as_false_node().is_some() {
        Kind::False
    } else {
        Kind::Other
    }
}

fn removal(begin: usize, end: usize) -> Edit {
    Edit {
        begin,
        end,
        replacement: vec![],
        replacement_json: None,
    }
}

impl Finder {
    fn check(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"new" {
            return;
        }
        let Some(recv) = call.receiver() else {
            return;
        };
        if !super::util::is_global_const(&recv, &[b"Struct"]) {
            return;
        }
        // `node.last_argument.hash_type?`: a block-pass would be last.
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<Node<'_>> = args.arguments().iter().collect();
        let Some(last) = args.last() else {
            return;
        };
        let elements: Vec<Node<'_>> = if let Some(h) = last.as_keyword_hash_node() {
            h.elements().iter().collect()
        } else if let Some(h) = last.as_hash_node() {
            h.elements().iter().collect()
        } else {
            return;
        };
        let kinds: Vec<Kind> = elements.iter().map(pair_kind).collect();
        if kinds.contains(&Kind::False) {
            return;
        }
        // `pairs.all? { keyword_init?(pair) }`: kwsplats are not pairs.
        let emptying = elements
            .iter()
            .zip(&kinds)
            .all(|(e, k)| e.as_assoc_node().is_none() || *k != Kind::Other);
        // The argument before the hash (`hash.left_sibling` is `:new` for
        // the first argument, not a node).
        let preceding_end =
            (args.len() >= 2).then(|| args[args.len() - 2].location().end() as usize);
        for (i, (elem, kind)) in elements.iter().zip(&kinds).enumerate() {
            if *kind != Kind::Redundant {
                continue;
            }
            let loc = elem.location();
            let (pb, pe) = (loc.start() as usize, loc.end() as usize);
            let (rb, re) = if emptying {
                match preceding_end {
                    Some(e) => (e, pe),
                    None => (pb, pe),
                }
            } else if i > 0 {
                (elements[i - 1].location().end() as usize, pe)
            } else if let Some(right) = elements.get(i + 1) {
                (pb, right.location().start() as usize)
            } else {
                (pb, pe)
            };
            let value = elem.as_assoc_node().unwrap().value();
            let value_src = if value.as_true_node().is_some() {
                "true"
            } else {
                "nil"
            };
            self.offenses.push(super::util::offense(
                COP_NAME,
                Severity::Convention,
                format!("Remove the redundant `keyword_init: {value_src}`."),
                pb,
                pe,
                Some(vec![removal(rb, re)]),
            ));
        }
    }
}
