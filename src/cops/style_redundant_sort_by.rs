//! `Style/RedundantSortBy`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches three Parser shapes and replaces
//! `sort_by` through the block's end with `sort`:
//!
//! * `(block $(call _ :sort_by) (args (arg $_x)) (lvar _x))`: Prism's
//!   `BlockNode` with exactly one required parameter (`|x,|` is also
//!   `(args (arg :x))` in Parser, so an implicit rest is allowed; block-local
//!   `|x; y|` is a `shadowarg` and is not) and a body that is that variable.
//! * `(numblock $(call _ :sort_by) 1 (lvar :_1))`: numbered parameters with
//!   maximum 1 and body `_1`, from target Ruby 2.7 (below that `_1` is a
//!   method call in a plain block).
//! * `(itblock $(call _ :sort_by) _ (lvar :it))`: an `it` block whose body is
//!   `it`, from target Ruby 3.4 (below that `it` is a method call).
//!
//! `(call _ :sort_by)` has no arguments (a `&blk` would be one, but cannot
//! coexist with a literal block), any receiver, `.`, `&.` or `::`.

use crate::config::{Config, CopConfig};
use crate::cops::util::{BlockKind, block_kind, literal_block, offense};
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::{Quote, SourceFile};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantSortBy";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantSortBy),
    notes: "No options. 0 diffs (offenses, -a, -A): spec corpus (g01 Ruby 2.7, g02 3.4 parser_prism); src + default corpus (copdiff, difftest --only, -a/-A); rubocop spec suite --only and its -a/-A mini corpus. Adversarial set at TargetRubyVersion 2.6/2.7/3.3/3.4/unset, plus 3.3 parser_prism, 3.5 and 4.0, in json, emacs and offenses formats and -a/-A file bytes: &., ::, receiverless, self/super receivers, do..end, multi-line and leading-dot chains, |x,| |(x)| |x, *| |*x| |x; y| |x = 1| |x, y| |x, **k| |x, &b| |x:| |_| |_x|, (x) and multi-statement bodies, sort_by(1)/sort_by(), &:itself, _1 vs _2/mixed, it vs outer `it` local, |it|, nested and chained, comments inside the block (dropped by the correction as upstream does), disable directives, CRLF, BOM, heredoc, __END__, UTF-8, ISO-8859-1/Shift_JIS/EUC-JP names transcoded to UTF-8. Re-verified on byte-capable messages (#181): in an `encoding: binary`/ascii-8bit file (LF and CRLF) a non-ASCII parameter name stays raw bytes in a `format`ted binary message (FORMATTED_BINARY), byte for byte with upstream incl. its formatter crashes (emacs/progress/simple `invalid byte sequence in UTF-8`, exit 2; json and offenses do not crash)",
};

pub struct RedundantSortBy;

#[derive(Debug, Clone)]
pub struct Cfg {
    /// Target Ruby >= 2.7: a Prism numbered-parameter block is a `numblock`.
    pub numblock: bool,
    /// Target Ruby >= 3.4: a Prism `it` block is an `itblock`.
    pub itblock: bool,
}

impl super::NativeCop for RedundantSortBy {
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
        check(&file.parse.node(), file.source, self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>, source: &SourceFile, cfg: &Cfg) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        source,
        offenses: Vec::new(),
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    cfg: &'a Cfg,
    source: &'a SourceFile,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"sort_by" || call.arguments().is_some() {
            return;
        }
        let Some(block) = literal_block(call) else {
            return;
        };
        let Some(selector) = call.message_loc() else {
            return;
        };
        let Some((message, message_state)) = self.message(&block) else {
            return;
        };
        let begin = selector.start() as usize;
        let end = block.closing_loc().end() as usize;
        self.offenses.push(
            offense(
                COP_NAME,
                Severity::Convention,
                message,
                begin,
                end,
                Some(vec![Edit {
                    begin,
                    end,
                    replacement: b"sort".to_vec(),
                    replacement_json: None,
                }]),
            )
            .with_message_state(message_state),
        );
    }

    /// The offense message when the block's shape matches, by its flavour.
    /// A binary source's non-ASCII parameter name stays raw bytes, as in
    /// Parser's symbol, and `format` makes the message a binary string.
    fn message(&self, block: &BlockNode<'_>) -> Option<(String, Option<State>)> {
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
                // Parser's symbol name: re-encoded to UTF-8 like its buffer,
                // or the raw bytes of a binary source.
                let (var, state) = if self.source.encoding().is_binary() {
                    let q = Quote::of_bytes(name.as_slice(), true);
                    let state = q.state(State::FORMATTED_BINARY);
                    (q.text, state)
                } else {
                    (self.source.decode_bytes(name.as_slice()).into_owned(), None)
                };
                Some((
                    format!("Use `sort` instead of `sort_by {{ |{var}| {var} }}`."),
                    state,
                ))
            }
            BlockKind::Numblock => {
                if !self.cfg.numblock {
                    return None;
                }
                let n = block.parameters()?.as_numbered_parameters_node()?;
                let lvar = body.as_local_variable_read_node()?;
                (n.maximum() == 1 && lvar.name().as_slice() == b"_1")
                    .then(|| ("Use `sort` instead of `sort_by { _1 }`.".to_string(), None))
            }
            BlockKind::Itblock => {
                if !self.cfg.itblock {
                    return None;
                }
                body.as_it_local_variable_read_node()
                    .map(|_| ("Use `sort` instead of `sort_by { it }`.".to_string(), None))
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
        run_bytes(src.as_bytes(), ruby)
    }

    fn run_bytes(src: &[u8], ruby: f64) -> Vec<(usize, usize, String)> {
        let result = ruby_prism::parse(src);
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let source = SourceFile::from_bytes("t.rb".into(), src.to_vec());
        let cfg = Cfg {
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
        };
        check(&result.node(), &source, &cfg)
            .into_iter()
            .map(|o| (o.begin, o.end, o.message))
            .collect()
    }

    #[test]
    fn block_forms() {
        let r = run("a.sort_by { |x| x }", 3.3);
        assert_eq!(
            r,
            vec![(2, 19, "Use `sort` instead of `sort_by { |x| x }`.".into())]
        );
        assert_eq!(run("a&.sort_by do |y|\n  y\nend", 3.3).len(), 1);
        assert_eq!(run("a.sort_by { |x,| x }", 3.3).len(), 1);
        assert!(run("a.sort_by { |x; y| x }", 3.3).is_empty());
        assert!(run("a.sort_by { |x, y| x }", 3.3).is_empty());
        assert!(run("a.sort_by { |x| y }", 3.3).is_empty());
        assert!(run("a.sort_by { |x| (x) }", 3.3).is_empty());
        assert!(run("a.sort_by(1) { |x| x }", 3.3).is_empty());
        assert!(run("a.sort_by { |x| x; x }", 3.3).is_empty());
    }

    #[test]
    fn numbered_and_it() {
        assert_eq!(run("a.sort_by { _1 }", 2.7).len(), 1);
        assert!(run("a.sort_by { _1 }", 2.6).is_empty());
        assert!(run("a.sort_by { _2 }", 3.3).is_empty());
        assert_eq!(run("a.sort_by { it }", 3.4).len(), 1);
        assert!(run("a.sort_by { it }", 3.3).is_empty());
    }

    #[test]
    fn message_is_utf8() {
        let r = run_bytes(b"# encoding: iso-8859-1\na.sort_by { |\xe9| \xe9 }", 3.3);
        assert_eq!(
            r[0].2,
            "Use `sort` instead of `sort_by { |\u{e9}| \u{e9} }`."
        );
    }

    #[test]
    fn binary_message_keeps_raw_bytes() {
        let src = b"# encoding: binary\na.sort_by { |\xe9| \xe9 }";
        let result = ruby_prism::parse(src);
        let source = SourceFile::from_bytes("t.rb".into(), src.to_vec());
        let cfg = Cfg {
            numblock: true,
            itblock: false,
        };
        let o = check(&result.node(), &source, &cfg).remove(0);
        assert_eq!(
            &*o.message_bytes(),
            b"Use `sort` instead of `sort_by { |\xe9| \xe9 }`."
        );
        assert_eq!(o.message_state, Some(State::FORMATTED_BINARY));
    }
}
