//! `Style/DateTime`, matched on Prism's AST.
//!
//! Upstream has no `RESTRICT_ON_SEND`, so `on_send`/`on_csend` see every
//! Parser `send`/`csend`. Besides Prism's `CallNode`s (without a literal
//! block, with a `&blk` as an argument: [`send_range`]), those are the
//! `send`s Parser keeps inside `op_asgn`/`or_asgn`/`and_asgn` (`DateTime.x
//! += 1`, `DateTime[1] ||= 2`: the reader, `:x` / `:[]` with the index
//! arguments) and inside `mlhs`/`for`/`rescue =>` targets (`DateTime.a, b =
//! ...`: the writer, `:a=` / `:[]=`).
//!
//! An offense is `(call (const {nil? cbase} :DateTime) ...)` (any method,
//! any arguments) or, with a falsy `AllowCoercion`, `(call !nil? :to_datetime)`
//! (no Parser arguments), unless it is `historic_date?`: exactly two Parser
//! arguments, the second `Date::X` / `::Date::X`. The message is the
//! coercion one whenever the method is a bare `to_datetime`, even for
//! `DateTime.to_datetime` with `AllowCoercion: true`; such offenses get no
//! correction (upstream's corrector block stays empty). Otherwise the
//! correction replaces the receiver constant's name with `Time`.

use super::nodes::{Kind, NodeIndex};
use super::util::{is_global_const, send_range};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{ArgumentsNode, BlockArgumentNode, CallNode, Node};

pub const COP_NAME: &str = "Style/DateTime";

const CLASS_MSG: &str = "Prefer `Time` over `DateTime`.";
const COERCION_MSG: &str = "Do not use `#to_datetime`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DateTime),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, AllowCoercion false/true/nil/\"no\" (true also on the default and src repos), -a/-A on the repos, the spec mini corpus and edge cases; adversarial inputs (CRLF, Latin-1, Shift_JIS, heredocs, &., numblock/itblock, ::DateTime, op-assign and multiple-assignment targets, which are Parser sends too, historic Date::X second argument)",
};

pub struct DateTime;

struct Configured {
    disallow_coercion: bool,
}

impl super::NativeCop for DateTime {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `!cop_config['AllowCoercion']`: Ruby truthiness.
        let allow = cop_config.get("AllowCoercion").is_some_and(|v| v.truthy());
        Ok(Box::new(Configured {
            disallow_coercion: !allow,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(self.disallow_coercion, file.nodes())
    }
}

fn check(disallow_coercion: bool, nodes: &NodeIndex<'_>) -> Vec<Offense> {
    let mut v = Checker {
        disallow_coercion,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        Kind::CallNode,
        Kind::CallOperatorWriteNode,
        Kind::CallOrWriteNode,
        Kind::CallAndWriteNode,
        Kind::IndexOperatorWriteNode,
        Kind::IndexOrWriteNode,
        Kind::IndexAndWriteNode,
        Kind::CallTargetNode,
        Kind::IndexTargetNode,
    ]) {
        v.on_node(nodes.node(id));
    }
    v.offenses
}

struct Checker {
    disallow_coercion: bool,
    offenses: Vec<Offense>,
}

/// The parts of a Parser `send`/`csend` the matchers read.
struct Send<'pr> {
    receiver: Option<Node<'pr>>,
    name: &'pr [u8],
    args: Option<ArgumentsNode<'pr>>,
    block_arg: Option<BlockArgumentNode<'pr>>,
    begin: usize,
    end: usize,
}

impl Send<'_> {
    fn parser_arg_count(&self) -> usize {
        self.args.as_ref().map_or(0, |a| a.arguments().len())
            + usize::from(self.block_arg.is_some())
    }

    /// `(call !nil? :to_datetime)`.
    fn to_datetime(&self) -> bool {
        self.receiver.is_some() && self.name == b"to_datetime" && self.parser_arg_count() == 0
    }

    /// `(call (const {nil? (cbase)} :DateTime) ...)`.
    fn date_time(&self) -> bool {
        self.receiver
            .as_ref()
            .is_some_and(|r| is_global_const(r, &[b"DateTime"]))
    }

    /// `(call _ _ _ (const (const {nil? (cbase)} :Date) _))`.
    fn historic_date(&self) -> bool {
        if self.block_arg.is_some() {
            return false;
        }
        let Some(args) = &self.args else {
            return false;
        };
        let list = args.arguments();
        if list.len() != 2 {
            return false;
        }
        let Some(second) = list.iter().nth(1) else {
            return false;
        };
        second
            .as_constant_path_node()
            .and_then(|p| p.parent())
            .is_some_and(|parent| is_global_const(&parent, &[b"Date"]))
    }
}

fn block_arg<'pr>(call: &CallNode<'pr>) -> Option<BlockArgumentNode<'pr>> {
    call.block().and_then(|b| b.as_block_argument_node())
}

/// The receiver's start (Prism's write/target nodes start there too).
fn start(receiver: &Option<Node<'_>>, fallback: usize) -> usize {
    receiver
        .as_ref()
        .map_or(fallback, |r| r.location().start() as usize)
}

impl Checker {
    fn on_send(&mut self, send: Send<'_>) {
        if !(send.date_time() || (send.to_datetime() && self.disallow_coercion)) {
            return;
        }
        if send.historic_date() {
            return;
        }
        let coercion = send.to_datetime();
        let edits = if coercion {
            None
        } else {
            // `node.receiver.loc.name`: the constant's name, after any `::`.
            let recv = send.receiver.as_ref().expect("date_time? has a receiver");
            let loc = match recv.as_constant_path_node() {
                Some(p) => p.name_loc(),
                None => recv.location(),
            };
            Some(vec![Edit {
                begin: loc.start() as usize,
                end: loc.end() as usize,
                replacement: b"Time".to_vec(),
                replacement_json: None,
            }])
        };
        if self
            .offenses
            .iter()
            .any(|o| o.begin == send.begin && o.end == send.end)
        {
            return;
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            if coercion { COERCION_MSG } else { CLASS_MSG }.to_string(),
            send.begin,
            send.end,
            edits,
        ));
    }

    /// The reader `send` of `recv.name op= value`.
    fn on_call_write(
        &mut self,
        receiver: Option<Node<'_>>,
        name: &[u8],
        message_end: Option<usize>,
        whole: usize,
    ) {
        let begin = start(&receiver, whole);
        let end = message_end.unwrap_or(begin);
        self.on_send(Send {
            receiver,
            name,
            args: None,
            block_arg: None,
            begin,
            end,
        });
    }

    /// The reader `send :[]` of `recv[args] op= value`.
    fn on_index_write<'pr>(
        &mut self,
        receiver: Option<Node<'pr>>,
        args: Option<ArgumentsNode<'pr>>,
        block_arg: Option<BlockArgumentNode<'pr>>,
        closing_end: usize,
        whole: usize,
    ) {
        let begin = start(&receiver, whole);
        self.on_send(Send {
            receiver,
            name: b"[]",
            args,
            block_arg,
            begin,
            end: closing_end,
        });
    }
}

impl<'pr> Checker {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_call_node() {
            let node = &node;
            let (begin, end) = send_range(node);
            self.on_send(Send {
                receiver: node.receiver(),
                name: node.name().as_slice(),
                args: node.arguments(),
                block_arg: block_arg(node),
                begin,
                end,
            });
        } else if let Some(node) = n.as_call_operator_write_node() {
            let node = &node;
            self.on_call_write(
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc().map(|m| m.end() as usize),
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_call_or_write_node() {
            let node = &node;
            self.on_call_write(
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc().map(|m| m.end() as usize),
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_call_and_write_node() {
            let node = &node;
            self.on_call_write(
                node.receiver(),
                node.read_name().as_slice(),
                node.message_loc().map(|m| m.end() as usize),
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_index_operator_write_node() {
            let node = &node;
            self.on_index_write(
                node.receiver(),
                node.arguments(),
                node.block(),
                node.closing_loc().end() as usize,
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_index_or_write_node() {
            let node = &node;
            self.on_index_write(
                node.receiver(),
                node.arguments(),
                node.block(),
                node.closing_loc().end() as usize,
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_index_and_write_node() {
            let node = &node;
            self.on_index_write(
                node.receiver(),
                node.arguments(),
                node.block(),
                node.closing_loc().end() as usize,
                node.location().start() as usize,
            );
        } else if let Some(node) = n.as_call_target_node() {
            let node = &node;
            let receiver = node.receiver();
            let begin = receiver.location().start() as usize;
            self.on_send(Send {
                receiver: Some(receiver),
                name: node.name().as_slice(),
                args: None,
                block_arg: None,
                begin,
                end: node.message_loc().end() as usize,
            });
        } else if let Some(node) = n.as_index_target_node() {
            let node = &node;
            let receiver = node.receiver();
            let begin = receiver.location().start() as usize;
            self.on_send(Send {
                receiver: Some(receiver),
                name: b"[]=",
                args: node.arguments(),
                block_arg: node.block(),
                begin,
                end: node.closing_loc().end() as usize,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(disallow: bool, src: &str) -> Vec<(usize, usize, &'static str, Option<String>)> {
        let parse = ruby_prism::parse(src.as_bytes());
        check(disallow, &NodeIndex::build(&parse.node()))
            .into_iter()
            .map(|o| {
                let msg = if o.message == CLASS_MSG {
                    "class"
                } else {
                    "coerce"
                };
                let fix = o
                    .correctable
                    .then(|| String::from_utf8(o.edits[0].replacement.clone()).unwrap())
                    .map(|r| format!("{}..{}={r}", o.edits[0].begin, o.edits[0].end));
                (o.begin, o.end, msg, fix)
            })
            .collect()
    }

    #[test]
    fn class_usage() {
        assert_eq!(
            run(true, "DateTime.now"),
            vec![(0, 12, "class", Some("0..8=Time".into()))]
        );
        assert_eq!(
            run(true, "::DateTime&.now { }"),
            vec![(0, 15, "class", Some("2..10=Time".into()))]
        );
        assert_eq!(
            run(true, "DateTime.x += 1"),
            vec![(0, 10, "class", Some("0..8=Time".into()))]
        );
        assert_eq!(
            run(true, "DateTime[1] ||= 1"),
            vec![(0, 11, "class", Some("0..8=Time".into()))]
        );
        assert_eq!(
            run(true, "DateTime.a, b = 1"),
            vec![(0, 10, "class", Some("0..8=Time".into()))]
        );
        assert!(run(true, "DateTime.iso8601('x', Date::ENGLAND)").is_empty());
        assert!(run(true, "DateTime.iso8601('x', ::Date::ITALY)").is_empty());
        assert_eq!(
            run(true, "DateTime.iso8601('x', Date::ENGLAND, &b)").len(),
            1
        );
        assert_eq!(
            run(true, "DateTime.iso8601('x', Foo::Date::ENGLAND)").len(),
            1
        );
        assert!(run(true, "Foo::DateTime.now").is_empty());
        assert!(run(true, "(DateTime).now").is_empty());
    }

    #[test]
    fn coercion() {
        assert_eq!(run(true, "x&.to_datetime"), vec![(0, 14, "coerce", None)]);
        assert!(run(false, "x.to_datetime").is_empty());
        assert!(run(true, "to_datetime").is_empty());
        assert!(run(true, "x.to_datetime(1)").is_empty());
        assert!(run(true, "x.to_datetime(&b)").is_empty());
        assert_eq!(
            run(false, "DateTime.to_datetime"),
            vec![(0, 20, "coerce", None)]
        );
    }
}
