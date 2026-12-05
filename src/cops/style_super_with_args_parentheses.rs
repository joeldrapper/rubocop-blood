//! `Style/SuperWithArgsParentheses`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_super`: a Parser `super` node (not
//! `zsuper`) that is not parenthesized. In Prism that is a `SuperNode`
//! without `lparen_loc` (`super()` and `super(...)` have one; a bare `super`
//! is a `ForwardingSuperNode`). Parser's arguments include a `&blk`
//! block-pass, which Prism keeps in `block`, so `super &blk` is an offense
//! with `&blk` as its first and last argument.
//!
//! The offense is the Parser `super` expression: the keyword to the end of
//! the last argument. Prism's location also covers a literal block
//! (`super a do ... end`), which Parser wraps around the `super` instead.
//!
//! The correction replaces the range from the end of the keyword to the
//! first argument with `(` and inserts `)` after the last argument.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{SuperNode, Visit};

pub const COP_NAME: &str = "Style/SuperWithArgsParentheses";
const MSG: &str = "Use parentheses for `super` with arguments.";

pub const COP: super::Cop = super::Cop {
    native: Some(&SuperWithArgsParentheses),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff (96 offenses), difftest repos+specs, -a/-A autocorrect (repos+minicorpus); no options; edge file (`super (x)`, `&blk`-only, do/brace blocks, numblock/itblock, heredoc, CRLF, multibyte, `\\` continuation, `super(...)`) at 2.7/3.4/parser_prism.",
};

pub struct SuperWithArgsParentheses;

struct Cfg;

impl super::NativeCop for SuperWithArgsParentheses {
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
        let mut v = Visitor {
            len: file.source.raw.len(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor {
    len: usize,
    offenses: Vec<Offense>,
}

impl Visitor {
    fn check(&mut self, node: &SuperNode<'_>) {
        if node.lparen_loc().is_some() {
            return;
        }
        // Parser's arguments: Prism's arguments plus a block-pass.
        let mut args: Vec<(usize, usize)> = node
            .arguments()
            .map(|a| {
                a.arguments()
                    .iter()
                    .map(|n| {
                        let l = n.location();
                        (l.start() as usize, l.end() as usize)
                    })
                    .collect()
            })
            .unwrap_or_default();
        if let Some(b) = node.block()
            && let Some(ba) = b.as_block_argument_node()
        {
            let l = ba.location();
            args.push((l.start() as usize, l.end() as usize));
        }
        let (Some(&(first, _)), Some(&(last_begin, last_end))) = (args.first(), args.last()) else {
            // A `super` without arguments or parentheses is a `zsuper`.
            return;
        };
        let kw = node.keyword_loc();
        let begin = node.location().start() as usize;
        let mut corrector = Corrector::new(self.len);
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            last_end,
            Some(vec![]),
        );
        if corrector.replace(kw.end() as usize, first, b"(").is_ok()
            && corrector.insert_after(last_begin, last_end, b")").is_ok()
        {
            o.corrector = Some(corrector);
        }
        self.offenses.push(o);
    }
}

impl<'pr> Visit<'pr> for Visitor {
    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.check(node);
        ruby_prism::visit_super_node(self, node);
    }
}
