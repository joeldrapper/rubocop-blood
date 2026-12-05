//! `Style/PredicateWithKind`, matched on Prism's AST.
//!
//! Upstream's `on_send` takes an `any?`/`all?`/`none?`/`one?` call (`send`
//! or `csend`) that is the send node of a literal block whose body is not
//! a Parser `begin` (several statements, or a lone parenthesized one), and
//! matches the block against:
//!
//! - `(block call (args (arg $_)) $(send (lvar _) KIND _))`: exactly one
//!   plain parameter (`|x|` or `|x,|`; not `|(x)|`, `|x; y|`, `|*x|`);
//! - `(numblock call 1 ...)`: `_1` only (target Ruby 2.7+);
//! - `(itblock call :it ...)`: `it` (target Ruby 3.4+);
//!
//! where the body is a plain `send` (not `&.`) of `is_a?`, `kind_of?` or
//! `instance_of?` with exactly one Parser argument (a `&blk` counts, a
//! literal block makes it a `block` node) on a local variable named after
//! the block's parameter (`_1`, `it`). The offense covers the whole block;
//! the correction replaces the selector through the block's end with
//! `meth(<argument source>)`, dropping any arguments of the call itself.

use super::util::{BlockKind, block_kind, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/PredicateWithKind";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&PredicateWithKind),
    notes: "verified 0 diffs: spec corpus, 5 default repos, TargetRuby 2.6/2.7/3.3/3.4 + Safe/SafeAutoCorrect variants, -a/-A acdiff (specs, rails/mastodon/sinatra/discourse, variants), edge files (CRLF, BOM, multibyte, tabs, heredocs, comments, &., _1/it)",
};

pub struct PredicateWithKind;

const PREDICATES: &[&[u8]] = &[b"any?", b"all?", b"none?", b"one?"];
const KIND_METHODS: &[&[u8]] = &[b"is_a?", b"kind_of?", b"instance_of?"];

struct Configured {
    correction_safe: bool,
    /// Parser emits `numblock` (target Ruby 2.7+).
    numblock: bool,
    /// Parser emits `itblock` (target Ruby 3.4+).
    itblock: bool,
}

impl super::NativeCop for PredicateWithKind {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let not_false = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        let ruby = config.target_ruby_version();
        Ok(Box::new(Configured {
            correction_safe: not_false("Safe") && not_false("SafeAutoCorrect"),
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            cfg: self,
            file,
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        let method = call.name().as_slice();
        if !PREDICATES.contains(&method) {
            return;
        }
        let Some(block) = literal_block(call) else {
            return;
        };
        // The block's parameter name, as the receiver must read it.
        let param: &[u8] = match block_kind(&block) {
            BlockKind::Block => {
                let Some(name) = single_arg(&block) else {
                    return;
                };
                name
            }
            BlockKind::Numblock => {
                let max = block
                    .parameters()
                    .and_then(|p| p.as_numbered_parameters_node())
                    .map(|n| n.maximum());
                if !self.cfg.numblock || max != Some(1) {
                    return;
                }
                b"_1"
            }
            BlockKind::Itblock => {
                if !self.cfg.itblock {
                    return;
                }
                b"it"
            }
        };
        // A body that is one statement (not a Parser `begin`).
        let Some(body) = block.body() else {
            return;
        };
        let Some(stmts) = body.as_statements_node() else {
            return; // rescue / ensure
        };
        let list = stmts.body();
        if list.len() != 1 {
            return;
        }
        let stmt = list.iter().next().expect("one statement");
        let Some(klass) = kind_check(&stmt, param) else {
            return;
        };

        let src = self.file.source;
        let (kb, ke) = klass;
        let klass_src = src.text(kb, ke).into_owned();
        let name = String::from_utf8_lossy(method);
        let replacement = format!("{name}({klass_src})");
        let message = format!("Prefer `{replacement}` to `{name} {{ ... }}` with a kind check.");
        let loc = call.location();
        let begin = call.message_loc().expect("predicate selector").start() as usize;
        let end = block.closing_loc().end() as usize;
        let mut o = offense(
            COP_NAME,
            Severity::Convention,
            message,
            loc.start() as usize,
            loc.end() as usize,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]),
        );
        o.correction_safe = self.cfg.correction_safe;
        self.offenses.push(o);
    }
}

/// `(args (arg $_))`: the name of a block's only parameter, when it is a
/// plain required one (`|x|`, `|x,|`) and nothing else (no block-locals).
fn single_arg<'pr>(block: &ruby_prism::BlockNode<'pr>) -> Option<&'pr [u8]> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if !bp.locals().is_empty() {
        return None;
    }
    let p = bp.parameters()?;
    if !p.optionals().is_empty()
        || !p.posts().is_empty()
        || !p.keywords().is_empty()
        || p.keyword_rest().is_some()
        || p.block().is_some()
        || p.rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let requireds = p.requireds();
    if requireds.len() != 1 {
        return None;
    }
    let r = requireds.iter().next()?;
    let r = r.as_required_parameter_node()?;
    Some(r.name().as_slice())
}

/// `(send (lvar param) KIND_METHODS _)`: the byte range of the one Parser
/// argument.
fn kind_check(node: &Node<'_>, param: &[u8]) -> Option<(usize, usize)> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || !KIND_METHODS.contains(&call.name().as_slice()) {
        return None;
    }
    let recv = call.receiver()?;
    let name = if let Some(l) = recv.as_local_variable_read_node() {
        l.name().as_slice()
    } else if recv.as_it_local_variable_read_node().is_some() {
        b"it"
    } else {
        return None;
    };
    if name != param {
        return None;
    }
    let mut args: Vec<(usize, usize)> = call
        .arguments()
        .map(|a| {
            a.arguments()
                .iter()
                .map(|n| (n.location().start() as usize, n.location().end() as usize))
                .collect()
        })
        .unwrap_or_default();
    match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => {
            args.push((b.location().start() as usize, b.location().end() as usize));
        }
        Some(_) => return None, // a literal block: a Parser `block` node
        None => {}
    }
    if args.len() != 1 {
        return None;
    }
    args.pop()
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense text, message, corrected source) per offense.
    fn run(src: &str, ruby: &str) -> Vec<(String, String, String)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-predicate-with-kind-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let yml = format!("AllCops:\n  TargetRubyVersion: {ruby}\n");
        std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = PredicateWithKind.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let _ = std::fs::remove_dir_all(&dir);
        offenses
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                let fixed = format!(
                    "{}{}{}",
                    &src[..e.begin],
                    String::from_utf8_lossy(&e.replacement),
                    &src[e.end..]
                );
                (src[o.begin..o.end].to_string(), o.message, fixed)
            })
            .collect()
    }

    fn count(src: &str, ruby: &str) -> usize {
        run(src, ruby).len()
    }

    #[test]
    fn basic() {
        let r = run("a.any? { |x| x.is_a?(Integer) }", "3.4");
        assert_eq!(
            r,
            vec![(
                "a.any? { |x| x.is_a?(Integer) }".into(),
                "Prefer `any?(Integer)` to `any? { ... }` with a kind check.".into(),
                "a.any?(Integer)".into()
            )]
        );
        let r = run("a&.one?(1) do |x,| x.instance_of? A::B end", "3.4");
        assert_eq!(r[0].2, "a&.one?(A::B)");
        assert_eq!(
            run("a.none? { |x| x.is_a?(&b) }", "3.4")[0].2,
            "a.none?(&b)"
        );
    }

    #[test]
    fn shapes() {
        assert_eq!(count("a.any? { |(x)| x.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x; y| x.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x, y| x.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |*x| x.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |y| x.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x| x&.is_a?(A) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x| x.is_a?(A, B) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x| x.is_a?(A) {} }", "3.4"), 0);
        assert_eq!(count("a.any? { |x| (x.is_a?(A)) }", "3.4"), 0);
        assert_eq!(count("a.any? { |x| x.is_a?(A); x }", "3.4"), 0);
        assert_eq!(count("a.find { |x| x.is_a?(A) }", "3.4"), 0);
    }

    #[test]
    fn numbered_and_it() {
        assert_eq!(count("a.any? { _1.is_a?(A) }", "2.7"), 1);
        assert_eq!(count("a.any? { _1.is_a?(A) }", "2.6"), 0);
        assert_eq!(count("a.any? { _1.is_a?(A); _2 }", "2.7"), 0);
        assert_eq!(count("a.any? { _2.is_a?(A) }", "2.7"), 0);
        assert_eq!(count("a.any? { it.is_a?(A) }", "3.4"), 1);
        assert_eq!(count("a.any? { it.is_a?(A) }", "3.3"), 0);
        assert_eq!(count("a.any? { |it| it.is_a?(A) }", "3.3"), 1);
        // Parser's Ruby34 grammar (parser_whitequark) has no `itblock`.
        let whitequark = "3.4\n  ParserEngine: parser_whitequark";
        assert_eq!(count("a.any? { it.is_a?(A) }", whitequark), 0);
        assert_eq!(count("a.any? { |it| it.is_a?(A) }", whitequark), 1);
    }
}
