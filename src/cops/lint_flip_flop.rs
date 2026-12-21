//! `Lint/FlipFlop`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags every Parser `iflipflop` (`a..b` in a
//! condition) and `eflipflop` (`a...b` in a condition) node, with no
//! configuration and no autocorrection. Parser-vs-Prism mapping:
//!
//! * `iflipflop`/`eflipflop` = Prism's FlipFlopNode; the `exclude_end` flag
//!   tells the two apart, which does not matter here since both offend
//!   with the same message.
//! * Parser turns a range into a flip-flop in the same condition positions
//!   Prism does (`if`/`unless`/`while`/`until`/ternary predicates, the
//!   operands of `!`/`not` and of `&&`/`||` there, through parentheses).
//! * The offense covers the whole node: Prism's FlipFlopNode location, the
//!   same as Parser's expression (from the left operand, or the operator when
//!   there is none, to the right operand, or the operator when there is none).

use super::nodes::Kind;
use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};

pub const COP_NAME: &str = "Lint/FlipFlop";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FlipFlop),
    notes: "0 diffs: spec corpus, 10 real-repo dirs (no offenses), 16-case edge file (if/unless/while/until/ternary/!/not/&&/||/and/when, nested, beginless/endless, integer literals); no options, no autocorrect",
};

const MSG: &str = "Avoid the use of flip-flop operators.";

pub struct FlipFlop;

pub struct Cfg;

impl super::NativeCop for FlipFlop {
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
        let mut offenses: Vec<Offense> = vec![];
        for (_, node) in file.nodes().of(Kind::FlipFlopNode) {
            let loc = node.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            if !offenses.iter().any(|o| o.begin == begin && o.end == end) {
                offenses.push(offense(
                    COP_NAME,
                    Severity::Warning,
                    MSG.to_string(),
                    begin,
                    end,
                    None,
                ));
            }
        }
        offenses
    }
}
