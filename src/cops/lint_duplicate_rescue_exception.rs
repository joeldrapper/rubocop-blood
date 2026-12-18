//! `Lint/DuplicateRescueException`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_rescue` walks the `resbody` branches of a
//! `rescue` node and reports every exception node (`ResbodyNode#exceptions`)
//! already added to a `Set` by an earlier one, in this or a previous branch.
//!
//! * Parser's `rescue` node is Prism's `BeginNode` with a `rescue_clause`
//!   (explicit `begin`, and the implicit ones of `def`/block/class bodies);
//!   its `resbody` branches are that `RescueNode` and its `subsequent` chain.
//!   A `rescue` modifier has no exceptions (`RescueNode#rescue_modifier?` is
//!   never true for a `rescue` node anyway), and a bare `rescue` has none
//!   either: neither reports anything.
//! * The exceptions are the `RescueNode`'s `exceptions` (Parser's `array`
//!   values): constants, `::Const`, splats, calls, any expression.
//! * `Set#add?` compares with `hash`/`eql?`, i.e. type and children; it is
//!   reproduced with `util::ParserEq`, set up as `Lint/DuplicateHashKey`
//!   sets it up.
//! * The offense is the exception's range (a splat includes its `*`).

use super::nodes::Kind;
use super::util::{ParserEq, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::BeginNode;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateRescueException";
const MSG: &str = "Duplicate `rescue` exception detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateRescueException),
    notes: "0 diffs: spec corpus (6), corpus own/default config (0 offenses), adversarial edges at Ruby 3.4 (Prism) and 2.7 (Parser: splats, ::Const, calls, def/defs/block/lambda/class/module/sclass bodies, nested begin, rescue modifier, `=> e`, heredocs, literals) (187); no options, no autocorrect; Parser exception equality via util::ParserEq",
};

pub struct DuplicateRescueException;

pub struct Cfg;

impl super::NativeCop for DuplicateRescueException {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut c = Checker {
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: whitequark,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        for (_, n) in file.nodes().of(Kind::BeginNode) {
            c.check_begin(&n.as_begin_node().unwrap());
        }
        c.offenses
    }
}

struct Checker<'a> {
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn check_begin(&mut self, node: &BeginNode<'_>) {
        let mut previous = HashSet::new();
        let mut resbody = node.rescue_clause();
        while let Some(r) = resbody {
            for exception in &r.exceptions() {
                if previous.insert(self.eq.sexp(&exception)) {
                    continue;
                }
                let l = exception.location();
                self.offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.into(),
                    l.start() as usize,
                    l.end() as usize,
                    None,
                ));
            }
            resbody = r.subsequent();
        }
    }
}
