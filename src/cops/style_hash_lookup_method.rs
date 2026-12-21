//! `Style/HashLookupMethod`: enforces `Hash#[]` (`brackets`, the default) or
//! `Hash#fetch` (`fetch`) for single-key lookups.
//!
//! Upstream's `on_send` sees the Parser `send`/`csend` nodes for `[]` and
//! `fetch`. With Parser's `emit_index = false` (RuboCop's setting), `a[x]`,
//! `a.[](x)` and `a&.[](x)` are all `(send a :[] x)` (Prism `CallNode`s
//! named `[]`), and the target of `a[x] ||= b` / `&&=` / `+=` is such a send
//! too (Prism's `Index*WriteNode`), which upstream skips as a compound
//! assignment target: those nodes simply never reach the checks here.
//!
//! Parser shapes reconstructed from Prism:
//! - the send's range ends before its block (Prism's `CallNode` includes a
//!   `BlockNode`); a `&blk` (`BlockArgumentNode`) is one more Parser
//!   argument (`block_pass`);
//! - `a[x]`'s selector is the whole `[x]` (Parser's `send_index_map`), so
//!   the `fetch` correction starts at `[` there and at the method name after
//!   a dot;
//! - `(...)`, `(*)`, `(*a)`, `(&)`, `(&b)` and an unbraced keyword hash
//!   holding `**`/`**opts` are exempt from `brackets`, as upstream's
//!   `forwarded_or_splatted?` says.
//!
//! Upstream quirks kept: `ignore_node(first_argument)` / `part_of_ignored_node?`
//! compare ranges, and a heredoc argument's range runs to its terminator, so
//! any later lookup that starts after `<<~X` on the same line and ends before
//! the terminator is skipped too; `comment_before_dot?` asks whether any
//! comment *starts on a line* spanned from the receiver's end to the dot, so
//! a trailing comment on the line of `hash.fetch(key) # note` exempts it.
//!
//! `processed_source.registry.enabled?(Style::FetchEnvVar, config)` depends on
//! the run's `--only`, `--safe`, `--enable-pending-cops`,
//! `--disable-pending-cops` and `--preview`, so it is asked at investigate
//! time with [`super::FileContext::registry`] (default options outside a
//! run), and only for `ENV.fetch(key)` / `::ENV.fetch(key)`.

use super::util::ParserEq;
use crate::config::{Config, RegistryOptions, Value};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{ArgumentsNode, BlockArgumentNode, CallNode, Node};
use std::cell::OnceCell;
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/HashLookupMethod";

pub const COP: super::Cop = super::Cop {
    native: Some(&HashLookupMethod),
    status: super::Status::Verified,
    notes: "both styles, `AllowedReceivers` and the `Style/FetchEnvVar` check (with the run's registry options) native; heredoc-range `ignore_node` and same-line comment quirks reproduced. Verified against 1.92.3: native path (no worker) for brackets/fetch with and without AllowedReceivers; copdiff spec+default+src 2679/2679, difftest spec 37/37 and repos 0 diffs; edge dir (CRLF, binary/Latin-1/Shift_JIS, multibyte, comments, heredocs, csend/numblock/itblock, nested lookups, `...`/`*`/`**`/`&` forwarding, ENV with FetchEnvVar on/off and --enable-pending-cops) 0 diffs at TargetRubyVersion 2.7/3.3/3.4 for both styles. Fixed: an `itblock` receiver (`foo.bar { it }.fetch(k)`) has rubocop-ast's `BlockNode#receiver` like `block`/`numblock`, so `AllowedReceivers: [foo.bar]` matches it at 3.4. Fixed: `compound_assignment_target?` compares the op-asgn target with Parser node `==`, so under `fetch` a value equal to its index target (`h[k] ||= h[k]`, `h[k] += h.[](k)`) is skipped like the target (ParserEq, it-blocks per `Config::it_block`). native_autocorrect on: the corrections are upstream's single `replace` each (`edits`, text from `buffer_bytes`); difftest --autocorrect a and A 0 diffs on the spec corpus and all repos for brackets and fetch (`-c` fetch config: spec 1661/1688 offenses, 912 files corrected under -A; repos 0 diffs), offenses spec difftest 0 diffs both styles; edge dir -a/-A files and output identical to upstream at 2.7 (Parser) and 3.4 (Prism) for both styles, also with Style/FetchEnvVar in the run, disabled, pending and with --enable-pending-cops; -A corrects with RUBOCOP_NATIVE_WORKER unset to a missing file",
};

const BRACKET_MSG: &str = "Use `Hash#[]` instead of `Hash#fetch`.";
const FETCH_MSG: &str = "Use `Hash#fetch` instead of `Hash#[]`.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashLookupMethod;

impl super::NativeCop for HashLookupMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for anything else.
        let fetch_style = match cop_config.get("EnforcedStyle").and_then(Value::as_str) {
            Some("brackets") => false,
            Some("fetch") => true,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        // `cop_config.fetch('AllowedReceivers', []).include?(name)`: only an
        // array behaves like a list.
        let allowed = match cop_config.get("AllowedReceivers") {
            None => vec![],
            Some(v) => match v.as_array() {
                Some(items) => items
                    .iter()
                    .filter_map(|i| i.as_str().map(|s| s.as_bytes().to_vec()))
                    .collect(),
                None => return Err(format!("unsupported AllowedReceivers {}", v.inspect())),
            },
        };
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Cfg {
            fetch_style,
            allowed,
            correction_safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg {
    /// `EnforcedStyle: fetch`.
    fetch_style: bool,
    /// `AllowedReceivers` (string entries; others can never match).
    allowed: Vec<Vec<u8>>,
    correction_safe: bool,
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut comment_lines = HashSet::new();
        for c in file.parse.comments() {
            comment_lines.insert(
                file.source
                    .line_index()
                    .line_of(c.location().start() as usize),
            );
        }
        let default_opts = RegistryOptions::default();
        let mut v = Checker {
            source: file.source,
            config: file.config,
            registry: file.registry.unwrap_or(&default_opts),
            fetch_env_var_enabled: OnceCell::new(),
            cfg: self,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: super::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: file.config.target_ruby_version() >= 2.7,
            },
            target_like_values: HashSet::new(),
            comment_lines,
            ignored: vec![],
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.walk(file.nodes());
        v.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    config: &'a Config,
    /// The run's registry options (`processed_source.registry`'s).
    registry: &'a RegistryOptions,
    /// `registry.enabled?(Style::FetchEnvVar, config)`, asked once.
    fetch_env_var_enabled: OnceCell<bool>,
    cfg: &'a Cfg,
    /// Parser node `==`, for `compound_assignment_target?`.
    eq: ParserEq<'a>,
    /// Ranges of the `[]` sends that are the value of an index
    /// `op_asgn`/`or_asgn`/`and_asgn` and `==` its target.
    target_like_values: HashSet<(usize, usize)>,
    /// 0-based lines on which a comment starts.
    comment_lines: HashSet<usize>,
    /// `ignored_nodes`, as the ranges `part_of_ignored_node?` compares.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexOperatorWriteNode,
        ]) {
            let n = nodes.node(id);
            if let Some(node) = n.as_call_node() {
                let name = node.name().as_slice();
                if name == b"[]" || name == b"fetch" {
                    self.on_send(&node);
                }
            } else if let Some(node) = n.as_index_or_write_node() {
                self.note_target_like_value(
                    &IndexTarget {
                        receiver: node.receiver(),
                        safe_navigation: node.is_safe_navigation(),
                        arguments: node.arguments(),
                        block: node.block(),
                    },
                    &node.value(),
                );
            } else if let Some(node) = n.as_index_and_write_node() {
                self.note_target_like_value(
                    &IndexTarget {
                        receiver: node.receiver(),
                        safe_navigation: node.is_safe_navigation(),
                        arguments: node.arguments(),
                        block: node.block(),
                    },
                    &node.value(),
                );
            } else if let Some(node) = n.as_index_operator_write_node() {
                self.note_target_like_value(
                    &IndexTarget {
                        receiver: node.receiver(),
                        safe_navigation: node.is_safe_navigation(),
                        arguments: node.arguments(),
                        block: node.block(),
                    },
                    &node.value(),
                );
            }
        }
    }
}

/// The Parser target of an index `op_asgn`/`or_asgn`/`and_asgn`:
/// `(send recv :[] args...)` (`csend` after `&.`).
struct IndexTarget<'pr> {
    receiver: Option<Node<'pr>>,
    safe_navigation: bool,
    arguments: Option<ArgumentsNode<'pr>>,
    block: Option<BlockArgumentNode<'pr>>,
}

impl Checker<'_> {
    /// `compound_assignment_target?` compares `node.parent.children.first
    /// == node` by Parser node equality, so a value that is a copy of the
    /// target (`h[k] ||= h[k]`) counts as the target and is skipped too.
    fn note_target_like_value(&mut self, target: &IndexTarget<'_>, value: &Node<'_>) {
        let Some(call) = value.as_call_node() else {
            return;
        };
        // A call with a literal block is a `block` node in Parser: its send's
        // parent is the block.
        if call.name().as_slice() != b"[]"
            || call.block().is_some_and(|b| b.as_block_node().is_some())
            || call.is_safe_navigation() != target.safe_navigation
        {
            return;
        }
        let receivers_equal = match (call.receiver(), &target.receiver) {
            (None, None) => true,
            (Some(a), Some(b)) => self.eq.equal(&a, b),
            _ => false,
        };
        if !receivers_equal {
            return;
        }
        let value_args = parser_arguments(&call);
        let mut target_args: Vec<Node<'_>> = target
            .arguments
            .as_ref()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = &target.block {
            target_args.push(b.as_node());
        }
        if value_args.len() == target_args.len()
            && value_args
                .iter()
                .zip(&target_args)
                .all(|(a, b)| self.eq.equal(a, b))
        {
            self.target_like_values
                .insert((call.location().start() as usize, send_end(&call)));
        }
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        if let Some(receiver) = node.receiver()
            && self.allowed_receiver(&receiver)
        {
            return;
        }
        let range = (node.location().start() as usize, send_end(node));
        if self.part_of_ignored_node(range) {
            return;
        }
        let args = parser_arguments(node);
        if self.offense_for_brackets(node, &args) {
            let first = &args[0];
            self.ignore_node(first);
            let receiver = node.receiver().expect("checked");
            let sel = node.message_loc().expect("fetch has a selector");
            let mut repl = b"[".to_vec();
            let (kb, ke) = range_of(first);
            self.source.buffer_bytes(kb, ke, &mut repl);
            repl.push(b']');
            let edit = Edit {
                begin: receiver.location().end() as usize,
                end: range.1,
                replacement: repl,
                replacement_json: None,
            };
            self.add(sel.start() as usize, sel.end() as usize, BRACKET_MSG, edit);
        } else if self.offense_for_fetch(node, &args) {
            let first = &args[0];
            self.ignore_node(first);
            let dot = node.call_operator_loc().is_some();
            let sel_begin = if dot {
                node.message_loc().map(|m| m.start() as usize)
            } else {
                node.opening_loc().map(|o| o.start() as usize)
            };
            let sel_begin = sel_begin.unwrap_or(range.0);
            let mut repl = if dot {
                b"fetch(".to_vec()
            } else {
                b".fetch(".to_vec()
            };
            let (kb, ke) = range_of(first);
            self.source.buffer_bytes(kb, ke, &mut repl);
            repl.push(b')');
            let edit = Edit {
                begin: sel_begin,
                end: range.1,
                replacement: repl,
                replacement_json: None,
            };
            self.add(range.0, range.1, FETCH_MSG, edit);
        }
    }

    fn add(&mut self, begin: usize, end: usize, message: &str, edit: Edit) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![edit],
            correction_safe: self.cfg.correction_safe,
            ..Default::default()
        });
    }

    /// `IgnoredNode#ignore_node`: a heredoc's range runs to the end of its
    /// terminator (`heredoc_end`).
    fn ignore_node(&mut self, node: &Node<'_>) {
        let (b, mut e) = range_of(node);
        if let Some(end) = heredoc_end(&self.source.raw, node) {
            e = end;
        }
        self.ignored.push((b, e));
    }

    fn part_of_ignored_node(&self, (b, e): (usize, usize)) -> bool {
        self.ignored.iter().any(|&(ib, ie)| ib <= b && ie >= e)
    }

    fn offense_for_brackets(&self, node: &CallNode<'_>, args: &[Node<'_>]) -> bool {
        if self.cfg.fetch_style || node.receiver().is_none() {
            return false;
        }
        if node.name().as_slice() != b"fetch" || args.len() != 1 {
            return false;
        }
        if node.block().is_some_and(|b| b.as_block_node().is_some()) || node.is_safe_navigation() {
            return false;
        }
        !self.exempt_from_brackets(node, &args[0])
    }

    fn exempt_from_brackets(&self, node: &CallNode<'_>, arg: &Node<'_>) -> bool {
        if forwarded_or_splatted(arg) {
            return true;
        }
        self.comment_before_dot(node)
            || self.env_fetch_preferred(&node.receiver().expect("checked"))
    }

    /// `processed_source.contains_comment?(receiver.end.join(loc.dot))`.
    fn comment_before_dot(&self, node: &CallNode<'_>) -> bool {
        let receiver_end = node.receiver().expect("checked").location().end() as usize;
        let Some(dot) = node.call_operator_loc() else {
            return false;
        };
        let idx = self.source.line_index();
        let first = idx.line_of(receiver_end);
        let last = idx.line_of(dot.end() as usize);
        (first..=last).any(|l| self.comment_lines.contains(&l))
    }

    fn env_fetch_preferred(&self, receiver: &Node<'_>) -> bool {
        const_named(receiver, &[b"ENV"])
            && *self
                .fetch_env_var_enabled
                .get_or_init(|| self.config.cop_enabled("Style/FetchEnvVar", self.registry))
    }

    fn offense_for_fetch(&self, node: &CallNode<'_>, args: &[Node<'_>]) -> bool {
        if !self.cfg.fetch_style || node.name().as_slice() != b"[]" || args.len() != 1 {
            return false;
        }
        if node
            .receiver()
            .is_some_and(|r| const_named(&r, &[b"Array", b"Hash"]))
        {
            return false;
        }
        // Compound assignment targets are `Index*WriteNode`s in Prism and
        // never get here; a value `==` to its target does.
        !self
            .target_like_values
            .contains(&(node.location().start() as usize, send_end(node)))
    }

    fn allowed_receiver(&self, receiver: &Node<'_>) -> bool {
        if self.cfg.allowed.is_empty() {
            return false;
        }
        let name = self.receiver_name(receiver);
        self.cfg.allowed.contains(&name)
    }

    /// `AllowedReceivers#receiver_name`.
    fn receiver_name(&self, node: &Node<'_>) -> Vec<u8> {
        let recv = self.parser_receiver(node);
        if let Some(r) = &recv
            && !is_const(r)
        {
            return self.receiver_name(r);
        }
        if let Some(call) = node.as_call_node()
            && !call.is_safe_navigation()
            && !call.block().is_some_and(|b| b.as_block_node().is_some())
        {
            let name = call.name().as_slice().to_vec();
            return match recv {
                Some(r) => {
                    let mut s = self.receiver_name(&r);
                    s.push(b'.');
                    s.extend_from_slice(&name);
                    s
                }
                None => name,
            };
        }
        let (b, e) = range_of(node);
        let mut out = vec![];
        self.source.buffer_bytes(b, e, &mut out);
        out
    }

    /// `Node#receiver` on the Parser node: a send's or csend's receiver,
    /// the receiver of a `block`/`numblock`/`itblock`'s call (rubocop-ast's
    /// `BlockNode#receiver`), a `defs`'s receiver.
    fn parser_receiver<'pr>(&self, node: &Node<'pr>) -> Option<Node<'pr>> {
        if let Some(c) = node.as_call_node() {
            return c.receiver();
        }
        if let Some(d) = node.as_def_node() {
            return d.receiver();
        }
        None
    }
}

/// The Parser arguments of a call: Prism's arguments plus a `&blk`.
fn parser_arguments<'pr>(node: &CallNode<'pr>) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = node
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = node.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

/// `forwarded_or_splatted?` on the Parser argument.
fn forwarded_or_splatted(arg: &Node<'_>) -> bool {
    if let Some(h) = arg.as_keyword_hash_node() {
        // An unbraced hash with a `kwsplat` or `forwarded_kwrestarg`.
        return h
            .elements()
            .iter()
            .any(|e| e.as_assoc_splat_node().is_some());
    }
    // `forwarded_args` (`...`), `forwarded_restarg` (`*`), `splat`,
    // `block_pass` (`&`, `&blk`).
    arg.as_forwarding_arguments_node().is_some()
        || arg.as_splat_node().is_some()
        || arg.as_block_argument_node().is_some()
}

/// `(const {nil? cbase} {:Name ...})`.
fn const_named(node: &Node<'_>, names: &[&[u8]]) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return names.contains(&c.name().as_slice());
    }
    if let Some(p) = node.as_constant_path_node() {
        return p.parent().is_none() && p.name().is_some_and(|n| names.contains(&n.as_slice()));
    }
    false
}

fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some() || node.as_constant_path_node().is_some()
}

fn range_of(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The end of the Parser `send` (without its block).
fn send_end(call: &CallNode<'_>) -> usize {
    if let Some(c) = call.closing_loc() {
        return c.end() as usize;
    }
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        return b.location().end() as usize;
    }
    if let Some(a) = call.arguments() {
        return a.location().end() as usize;
    }
    call.message_loc()
        .map(|m| m.end() as usize)
        .unwrap_or_else(|| call.location().end() as usize)
}

/// For a heredoc (`str`/`dstr`/`xstr` with a `<<` opener), the end of its
/// terminator (`loc.heredoc_end.end_pos`).
fn heredoc_end(src: &[u8], node: &Node<'_>) -> Option<usize> {
    let (opening, closing) = match node {
        Node::StringNode { .. } => {
            let n = node.as_string_node()?;
            (n.opening_loc()?, n.closing_loc()?)
        }
        Node::InterpolatedStringNode { .. } => {
            let n = node.as_interpolated_string_node()?;
            (n.opening_loc()?, n.closing_loc()?)
        }
        Node::XStringNode { .. } => {
            let n = node.as_x_string_node()?;
            (n.opening_loc(), n.closing_loc())
        }
        Node::InterpolatedXStringNode { .. } => {
            let n = node.as_interpolated_x_string_node()?;
            (n.opening_loc(), n.closing_loc())
        }
        _ => return None,
    };
    if !opening.as_slice().starts_with(b"<<") {
        return None;
    }
    let mut e = closing.end() as usize;
    while e > closing.start() as usize && matches!(src[e - 1], b'\n' | b'\r') {
        e -= 1;
    }
    Some(e)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ruby_prism::Visit;

    #[test]
    fn forwarded_or_splatted_shapes() {
        let src = b"h.fetch(*a)\nh.fetch(**o)\nh.fetch(k: 1)\nh.fetch({**o})\nh.fetch(&b)\n";
        let parse = ruby_prism::parse(src);
        struct V(Vec<bool>);
        impl<'pr> Visit<'pr> for V {
            fn visit_call_node(&mut self, n: &CallNode<'pr>) {
                if n.name().as_slice() == b"fetch" {
                    let args = parser_arguments(n);
                    self.0
                        .push(args.len() == 1 && forwarded_or_splatted(&args[0]));
                }
                ruby_prism::visit_call_node(self, n);
            }
        }
        let mut v = V(vec![]);
        v.visit(&parse.node());
        assert_eq!(v.0, vec![true, true, false, false, true]);
    }

    #[test]
    fn heredoc_end_excludes_newline() {
        let src = b"h.fetch(<<~X)\n  a\n  X\n";
        let parse = ruby_prism::parse(src);
        struct V(Option<usize>, &'static [u8]);
        impl<'pr> Visit<'pr> for V {
            fn visit_call_node(&mut self, n: &CallNode<'pr>) {
                let args = parser_arguments(n);
                self.0 = heredoc_end(self.1, &args[0]);
            }
        }
        let mut v = V(None, b"h.fetch(<<~X)\n  a\n  X\n");
        v.visit(&parse.node());
        assert_eq!(v.0, Some(src.len() - 1));
    }
}
