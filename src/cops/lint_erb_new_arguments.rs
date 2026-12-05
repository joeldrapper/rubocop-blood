//! `Lint/ErbNewArguments`, matched on Prism's AST.
//!
//! Upstream matches `(send (const {nil? cbase} :ERB) :new $...)`: a plain
//! (not safe-navigation) call of `new` on `ERB` or `::ERB` (`ERB::new`
//! included, the operator does not matter). In Prism that is a `CallNode`
//! without `&.` whose receiver is a `ConstantReadNode` or a parentless
//! `ConstantPathNode` named `ERB`. The minimum target Ruby (2.6) is applied
//! by the runner.
//!
//! Parser's argument list is Prism's `arguments` plus a `BlockArgumentNode`
//! (`&blk`, Parser `block_pass`) at the end; a literal block is not an
//! argument. Parser `hash` is Prism's `HashNode` or `KeywordHashNode`.
//!
//! The correction replaces first..last argument (the block pass included,
//! as upstream's `arguments_range` does) with the first argument, then
//! `trim_mode:`/`eoutvar:` built from the trailing hash's pairs and
//! overridden by positional arguments 3 and 4. A pair's key source is
//! Parser's: a label (`a:`, `"a":`) without its colon, any other key as
//! written; an omitted value (`trim_mode:`) has the label's name as source.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Lint/ErbNewArguments";

const MESSAGE_SAFE_LEVEL: &str = "Passing safe_level with the 2nd argument of `ERB.new` is \
                                  deprecated. Do not use it, and specify other arguments as \
                                  keyword arguments.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ErbNewArguments),
    notes: "0 diffs: spec corpus (15), 10 real-repo dirs own/default config (no offenses), \
            edge files (ERB/::ERB/ERB::new, &., Foo::ERB, 1-6 args, hash/keyword-hash in \
            each position, label/quoted-label/rocket keys, shorthand values, kwsplat, splats, \
            block pass, anonymous */**/&/..., literal blocks, heredocs, CRLF, ISO-8859-1, \
            TargetRubyVersion 2.5/2.6/2.7/3.4); autocorrect -a/-A on rails/mastodon/discourse, \
            the spec corpus (7 files corrected) and the edge files; no options",
};

pub struct ErbNewArguments;

struct Configured;

impl super::NativeCop for ErbNewArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

fn is_erb(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        c.name().as_slice() == b"ERB"
    } else if let Some(p) = node.as_constant_path_node() {
        p.parent().is_none() && p.name().is_some_and(|n| n.as_slice() == b"ERB")
    } else {
        false
    }
}

fn is_hash(node: &Node<'_>) -> bool {
    node.as_hash_node().is_some() || node.as_keyword_hash_node().is_some()
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

impl Checker<'_, '_> {
    /// Parser's `Range#source` bytes (UTF-8, CRLF as LF).
    fn raw(&self, (b, e): (usize, usize)) -> Vec<u8> {
        let mut out = Vec::new();
        self.file.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn check(&mut self, node: &CallNode<'_>) {
        if node.name().as_slice() != b"new" || node.is_safe_navigation() {
            return;
        }
        if !node.receiver().is_some_and(|r| is_erb(&r)) {
            return;
        }
        let mut args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = node
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        if args.is_empty() || args.len() == 1 || (args.len() == 2 && is_hash(&args[1])) {
            return;
        }
        let edit = self.correction(&args);
        for (i, arg) in args.iter().enumerate().skip(1).take(3) {
            if is_hash(arg) {
                continue;
            }
            let (begin, end) = range(arg);
            let value = self.file.source.text(begin, end);
            let message = match i {
                1 => MESSAGE_SAFE_LEVEL.to_string(),
                2 => format!(
                    "Passing trim_mode with the 3rd argument of `ERB.new` is deprecated. \
                     Use keyword argument like `ERB.new(str, trim_mode: {value})` instead."
                ),
                _ => format!(
                    "Passing eoutvar with the 4th argument of `ERB.new` is deprecated. \
                     Use keyword argument like `ERB.new(str, eoutvar: {value})` instead."
                ),
            };
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Warning,
                message,
                begin,
                end,
                correctable: true,
                edits: vec![edit.clone()],
                ..Offense::default()
            });
        }
    }

    /// Upstream's `autocorrect`: `build_kwargs`, `override_by_legacy_args`.
    fn correction(&self, args: &[Node<'_>]) -> Edit {
        let mut kwargs: [Option<Vec<u8>>; 2] = [None, None];
        let last = &args[args.len() - 1];
        let pairs: Vec<Node<'_>> = if let Some(h) = last.as_hash_node() {
            h.elements().iter().collect()
        } else if let Some(h) = last.as_keyword_hash_node() {
            h.elements().iter().collect()
        } else {
            vec![]
        };
        for pair in pairs.iter().filter_map(|p| p.as_assoc_node()) {
            let key = pair.key();
            let mut key_range = range(&key);
            let label = key.as_symbol_node().is_some_and(|s| {
                s.closing_loc()
                    .is_some_and(|c| c.as_slice().ends_with(b":"))
            });
            if label {
                key_range.1 -= 1;
            }
            let value = pair.value();
            let value_src = if value.as_implicit_node().is_some() {
                self.raw(key_range)
            } else {
                self.raw(range(&value))
            };
            let slot = match self.raw(key_range).as_slice() {
                b"trim_mode" => 0,
                b"eoutvar" => 1,
                _ => continue,
            };
            kwargs[slot] = Some(kw(slot, &value_src));
        }
        for (slot, idx) in [(0, 2), (1, 3)] {
            if let Some(arg) = args.get(idx).filter(|a| !is_hash(a)) {
                kwargs[slot] = Some(kw(slot, &self.raw(range(arg))));
            }
        }
        let mut replacement = self.raw(range(&args[0]));
        for k in kwargs.into_iter().flatten() {
            replacement.extend_from_slice(b", ");
            replacement.extend_from_slice(&k);
        }
        Edit {
            begin: range(&args[0]).0,
            end: range(last).1,
            replacement,
            replacement_json: None,
        }
    }
}

fn kw(slot: usize, value: &[u8]) -> Vec<u8> {
    let mut out = if slot == 0 {
        b"trim_mode: ".to_vec()
    } else {
        b"eoutvar: ".to_vec()
    };
    out.extend_from_slice(value);
    out
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
