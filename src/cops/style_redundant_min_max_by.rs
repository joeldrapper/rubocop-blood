//! `Style/RedundantMinMaxBy`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches three Parser shapes and replaces
//! `max_by`/`min_by`/`minmax_by` through the block's end with
//! `max`/`min`/`minmax`:
//!
//! * `(block $(call _ {:max_by :min_by :minmax_by}) (args (arg $_x)) (lvar _x))`:
//!   Prism's `BlockNode` with exactly one required parameter (`|x,|` is also
//!   `(args (arg :x))` in Parser, so an implicit rest is allowed; block-local
//!   `|x; y|` is a `shadowarg` and is not) and a body that is that variable.
//! * `(numblock $(call _ ...) 1 (lvar :_1))`: numbered parameters with
//!   maximum 1 and body `_1`, from target Ruby 2.7 (below that `_1` is a
//!   method call in a plain block).
//! * `(itblock $(call _ ...) _ (lvar :it))`: an `it` block whose body is
//!   `it`, from target Ruby 3.4 (below that `it` is a method call).
//!
//! `(call _ ...)` has no arguments (a `&blk` would be one, but cannot
//! coexist with a literal block), any receiver, `.`, `&.` or `::`.

use crate::config::{Config, CopConfig};
use crate::cops::util::{BlockKind, block_kind, literal_block, offense};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantMinMaxBy";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantMinMaxBy),
    notes: "0 diffs incl. -a/-A corrections: spec corpus (24 offenses), default repos src/default, rubocop spec suite (mini corpus 48 corrections), TargetRubyVersion 2.6/3.4 on the default repos, edge cases at Ruby 2.6/2.7/3.3/3.4/4.0 and with/without --only (|x,|, |x; y|, rest/opt/kw/block/mlhs params, (x), &., ::, parenthesized call, numblock _1/_2, itblock, outer `it` local, |it| it, nested, heredoc receiver, trailing comment, CRLF, ISO-8859-1, Shift_JIS, UTF-8); no options",
};

pub struct RedundantMinMaxBy;

#[derive(Debug, Clone)]
pub struct Cfg {
    /// Target Ruby >= 2.7: a Prism numbered-parameter block is a `numblock`.
    pub numblock: bool,
    /// Target Ruby >= 3.4: a Prism `it` block is an `itblock`.
    pub itblock: bool,
}

impl super::NativeCop for RedundantMinMaxBy {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), self, &|b: &[u8]| {
            file.source.decode_bytes(b).into_owned()
        })
    }
}

/// Runs the cop over one parsed file.
/// `decode` turns a parameter name (source-encoding bytes) into UTF-8.
pub fn check(root: &Node<'_>, cfg: &Cfg, decode: &dyn Fn(&[u8]) -> String) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        decode,
        offenses: Vec::new(),
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    cfg: &'a Cfg,
    decode: &'a dyn Fn(&[u8]) -> String,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        let (original, replacement) = match call.name().as_slice() {
            b"max_by" => ("max_by", "max"),
            b"min_by" => ("min_by", "min"),
            b"minmax_by" => ("minmax_by", "minmax"),
            _ => return,
        };
        if call.arguments().is_some() {
            return;
        }
        let Some(block) = literal_block(call) else {
            return;
        };
        let Some(selector) = call.message_loc() else {
            return;
        };
        let Some(message) = self.message(&block, original, replacement) else {
            return;
        };
        let begin = selector.start() as usize;
        let end = block.closing_loc().end() as usize;
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.as_bytes().to_vec(),
                replacement_json: None,
            }]),
        ));
    }

    /// The offense message when the block's shape matches, by its flavour.
    fn message(&self, block: &BlockNode<'_>, original: &str, replacement: &str) -> Option<String> {
        let body = single_statement(block)?;
        match block_kind(block) {
            BlockKind::Block => {
                let params = block.parameters()?.as_block_parameters_node()?;
                if params.locals().iter().next().is_some() {
                    return None;
                }
                let p = params.parameters()?;
                let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
                if !(rest_ok
                    && p.optionals().iter().next().is_none()
                    && p.posts().iter().next().is_none()
                    && p.keywords().iter().next().is_none()
                    && p.keyword_rest().is_none()
                    && p.block().is_none())
                {
                    return None;
                }
                let mut req = p.requireds().iter();
                let arg = req.next()?.as_required_parameter_node()?;
                if req.next().is_some() {
                    return None;
                }
                let lvar = body.as_local_variable_read_node()?;
                let name = arg.name();
                if lvar.name().as_slice() != name.as_slice() {
                    return None;
                }
                let var = (self.decode)(name.as_slice());
                Some(format!(
                    "Use `{replacement}` instead of `{original} {{ |{var}| {var} }}`."
                ))
            }
            BlockKind::Numblock => {
                if !self.cfg.numblock {
                    return None;
                }
                let n = block.parameters()?.as_numbered_parameters_node()?;
                let lvar = body.as_local_variable_read_node()?;
                (n.maximum() == 1 && lvar.name().as_slice() == b"_1")
                    .then(|| format!("Use `{replacement}` instead of `{original} {{ _1 }}`."))
            }
            BlockKind::Itblock => {
                if !self.cfg.itblock {
                    return None;
                }
                body.as_it_local_variable_read_node()
                    .map(|_| format!("Use `{replacement}` instead of `{original} {{ it }}`."))
            }
        }
    }
}

/// The block's body when it is a single expression (Parser's body node
/// without a `begin` wrapper).
fn single_statement<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
    let stmts = block.body()?.as_statements_node()?;
    let mut it = stmts.body().iter();
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, ruby: f64) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let cfg = Cfg {
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
        };
        check(&result.node(), &cfg, &|b: &[u8]| {
            String::from_utf8_lossy(b).into_owned()
        })
        .into_iter()
        .map(|o| (o.begin, o.end, o.message))
        .collect()
    }

    #[test]
    fn block_forms() {
        let r = run("a.max_by { |x| x }", 3.3);
        assert_eq!(
            r,
            vec![(2, 18, "Use `max` instead of `max_by { |x| x }`.".into())]
        );
        assert_eq!(
            run("a.minmax_by { |y| y }", 3.3)[0].2,
            "Use `minmax` instead of `minmax_by { |y| y }`."
        );
        assert_eq!(run("a&.min_by do |y|\n  y\nend", 3.3).len(), 1);
        assert_eq!(run("a.min_by { |x,| x }", 3.3).len(), 1);
        assert!(run("a.min_by { |x; y| x }", 3.3).is_empty());
        assert!(run("a.min_by { |x, y| x }", 3.3).is_empty());
        assert!(run("a.min_by { |x| y }", 3.3).is_empty());
        assert!(run("a.min_by { |x| (x) }", 3.3).is_empty());
        assert!(run("a.min_by(1) { |x| x }", 3.3).is_empty());
        assert!(run("a.min_by { |x| x; x }", 3.3).is_empty());
        assert!(run("a.sort_by { |x| x }", 3.3).is_empty());
    }

    #[test]
    fn numbered_and_it() {
        assert_eq!(
            run("a.max_by { _1 }", 2.7)[0].2,
            "Use `max` instead of `max_by { _1 }`."
        );
        assert!(run("a.max_by { _1 }", 2.6).is_empty());
        assert!(run("a.max_by { _2 }", 3.3).is_empty());
        assert_eq!(
            run("a&.min_by { it }", 3.4)[0].2,
            "Use `min` instead of `min_by { it }`."
        );
        assert!(run("a.min_by { it }", 3.3).is_empty());
    }
}
