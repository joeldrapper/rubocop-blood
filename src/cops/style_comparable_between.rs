//! `Style/ComparableBetween`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches `on_and` with two node patterns,
//! "min first" and "max first", each `(and (send ...) (send ...))` where
//! each `send` is a comparison `>=`/`<=` with one argument, in either
//! orientation, and the named wildcard `_value` unifies (Parser `==`) the
//! compared value of both sides:
//!
//! * min first: `value >= min` or `min <= value`, then `value <= max` or
//!   `max >= value`;
//! * max first: the same with the two sides swapped.
//!
//! Prism shapes: an `AndNode` (`&&` and `and`) whose sides are `CallNode`s
//! named `>=`/`<=` with a receiver, not `&.` (`csend`), no literal block
//! (that would be a `block` node) and exactly one Parser argument (a `&blk`
//! counts: Parser's `block_pass`). Equality is Parser's structural `==`,
//! reproduced by the lowering in `style_redundant_self_assignment`.
//!
//! The captures come in source order (`[receiver, argument]` of each side,
//! whichever orientation matched). `register_offense` then takes
//! `value = (min_and_value & max_and_value).first` (the first of the min
//! side's pair that is also on the max side, which is not always the
//! unified value: `b <= a && a <= b` gives `b.between?(a, a)`), and `min`/
//! `max` as the first of their pair `!= value`, else `value`. When both
//! patterns match, the second offense has the same range and is dropped.
//! The correction replaces the `and` with the message's preferred text.

use super::style_redundant_self_assignment::parser_eq;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{AndNode, CallNode, Node};

pub const COP_NAME: &str = "Style/ComparableBetween";
pub const COP: super::Cop = super::Cop {
    native: Some(&ComparableBetween),
    status: super::Status::Verified,
    notes: "Verified: 0 diffs (offenses, -a, -A) on spec corpus, 5 repos x src/default, full rubocop spec suite (mini corpus for -a/-A); scratch configs Safe/SafeAutoCorrect/AutoCorrect true/false, Ruby 2.7/3.4 (parser_prism), CRLF, ISO-8859-1, Shift_JIS, heredoc args, `&.`, numblock/itblock, anonymous forwarding, block pass; `value` is `(min_and_value & max_and_value).first` as upstream (`b <= a && a <= b` gives `b.between?(a, a)`)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ComparableBetween;

impl super::NativeCop for ComparableBetween {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    engine: parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let mut v = Checker {
            source: file.source,
            buffer: std::cell::OnceCell::new(),
            offenses: vec![],
            eq: parser_eq::Options {
                source: &file.source.raw,
                path,
                engine: self.engine,
                forwarding: 0,
            },
        };
        let nodes = file.nodes();
        for (id, node) in nodes.of(super::nodes::Kind::AndNode) {
            // The old walk's `forwarding`, set on entering each scope.
            v.eq.forwarding = forwarding_at(nodes, id);
            v.on_and(&node.as_and_node().unwrap());
        }
        for o in &mut v.offenses {
            o.correction_safe = self.safe;
        }
        v.offenses
    }
}

/// One side of the `and`: its receiver and argument (source order), their
/// Parser lowerings, and whether the operator is `>=`.
struct Side<'pr> {
    nodes: [Node<'pr>; 2],
    vals: [parser_eq::Val; 2],
    ge: bool,
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
    eq: parser_eq::Options<'a>,
}

impl Checker<'_> {
    /// `Node#source`: the raw range as Parser's buffer holds it.
    fn buffer_slice(&self, node: &Node<'_>) -> String {
        let l = node.location();
        let (begin, end) = (l.start() as usize, l.end() as usize);
        let bytes = match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.source.raw[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        };
        String::from_utf8_lossy(&bytes).into_owned()
    }

    /// `(send $_ {:>= :<=} $_)`.
    fn side<'pr>(&self, node: &Node<'pr>) -> Option<Side<'pr>> {
        let call: CallNode<'pr> = node.as_call_node()?;
        let ge = match call.name().as_slice() {
            b">=" => true,
            b"<=" => false,
            _ => return None,
        };
        if call.is_safe_navigation() {
            return None;
        }
        let block = call.block();
        if block
            .as_ref()
            .is_some_and(|b| b.as_block_argument_node().is_none())
        {
            return None;
        }
        let recv = call.receiver()?;
        // Parser's arguments: the call's, then a `&blk` block pass.
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        args.extend(block);
        if args.len() != 1 {
            return None;
        }
        let arg = args.pop()?;
        let vals = [
            parser_eq::lower(&self.eq, &recv),
            parser_eq::lower(&self.eq, &arg),
        ];
        Some(Side {
            nodes: [recv, arg],
            vals,
            ge,
        })
    }

    fn on_and(&mut self, node: &AndNode<'_>) {
        let Some(a) = self.side(&node.left()) else {
            return;
        };
        let Some(b) = self.side(&node.right()) else {
            return;
        };
        // The value's index in a side's pair: a min side is `value >= min`
        // or `min <= value`, a max side `value <= max` or `max >= value`.
        let min_value = |s: &Side<'_>| if s.ge { 0 } else { 1 };
        let max_value = |s: &Side<'_>| if s.ge { 1 } else { 0 };
        // min first, then max first (whose offense would only repeat the
        // range of the first, and is dropped).
        if a.vals[min_value(&a)] == b.vals[max_value(&b)] {
            self.register(node, &a, &b);
        } else if a.vals[max_value(&a)] == b.vals[min_value(&b)] {
            self.register(node, &b, &a);
        }
    }

    fn register(&mut self, node: &AndNode<'_>, min_and_value: &Side<'_>, max: &Side<'_>) {
        // `(min_and_value & max_and_value).first`: `eql?`, which is `==` for
        // these nodes.
        let Some(vi) = (0..2).find(|&i| max.vals.contains(&min_and_value.vals[i])) else {
            return;
        };
        let value_val = &min_and_value.vals[vi];
        let value = &min_and_value.nodes[vi];
        let pick = |s: &Side<'_>| {
            (0..2).find(|&i| &s.vals[i] != value_val).map_or_else(
                || self.buffer_slice(value),
                |i| self.buffer_slice(&s.nodes[i]),
            )
        };
        let prefer = format!(
            "{}.between?({}, {})",
            self.buffer_slice(value),
            pick(min_and_value),
            pick(max)
        );
        let l = node.location();
        let (begin, end) = (l.start() as usize, l.end() as usize);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Prefer `{prefer}` over logical comparison."),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: prefer.into_bytes(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// `forwarding` at node `id`: the anonymous parameters of the innermost
/// method whose body holds it, none in class, module and singleton class
/// bodies (and anywhere in a module, constant path included). A method's
/// receiver and parameters, a class's constant path and superclass and a
/// singleton class's expression take the enclosing scope's.
fn forwarding_at(nodes: &super::nodes::NodeIndex<'_>, id: super::nodes::Id) -> u8 {
    let mut child = id;
    for a in nodes.ancestors(id) {
        let c = nodes.node(child).location();
        let is_body = |body: Option<Node<'_>>| {
            body.is_some_and(|b| {
                let l = b.location();
                (l.start(), l.end()) == (c.start(), c.end())
            })
        };
        let n = nodes.node(a);
        if let Some(d) = n.as_def_node() {
            if is_body(d.body()) {
                return parser_eq::def_forwarding(d.parameters());
            }
        } else if let Some(k) = n.as_class_node() {
            if is_body(k.body()) {
                return 0;
            }
        } else if n.as_module_node().is_some() {
            return 0;
        } else if let Some(k) = n.as_singleton_class_node()
            && is_body(k.body())
        {
            return 0;
        }
        child = a;
    }
    0
}
