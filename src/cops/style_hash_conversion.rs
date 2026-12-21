//! `Style/HashConversion`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` (no `csend`), on
//! `(send (const {nil? cbase} :Hash) :[] ...)`. In Prism that is a
//! `CallNode` named `[]` (not `&.`) on `Hash`/`::Hash`, and also the
//! `Hash[...]` inside `Hash[x] += 1`, `||=` and `&&=`
//! (`Index{Operator,Or,And}WriteNode`): Parser's `op_asgn` holds a plain
//! `(send Hash :[] x)` there, which gets `on_send` too. The offense is the
//! Parser `send` (without a literal block). Parser's arguments include a
//! `&blk` (last).
//!
//! * A node inside the range of a `Hash[]` already handled is skipped
//!   (`part_of_ignored_node?`: range containment, so a `Hash[]` in a
//!   heredoc body or a block body of an outer one is still checked); every
//!   handled node is ignored, offense or not.
//! * One argument: a hash (`HashNode`, or a `KeywordHashNode`, wrapped in
//!   `{}`) replaces the call; a splat (`*a` or an anonymous `*`) is an
//!   uncorrectable offense unless `AllowSplatArgument` (default true,
//!   `fetch` so an explicit `nil` is false); an argument-less `send` (not
//!   `&.`, no literal block, no `&blk`) of `zip` gets `[]` inserted before
//!   its `)` or `([])` after it; anything else becomes `arg.to_h`, the
//!   argument parenthesized when it is a `send`/`csend` (no literal block)
//!   other than `[]` with arguments and no `)` (`parenthesized?` is
//!   `loc.end == ')'`), or `and`/`or` (`&&`/`||` too).
//! * Otherwise (0 or 2+ arguments): nothing when an argument is a `splat`
//!   with an expression (an anonymous `*` is `forwarded_restarg`, not
//!   `splat`); an odd count is an uncorrectable offense; an even count is
//!   replaced by `{a => b, ...}` from the arguments' sources, whatever they
//!   are (`Hash[x, &b]` gives `{x => &b}`, as upstream).
//! * After a hash replacement, `add_parentheses_to_parent_call` walks up
//!   the Parser ancestors that start where the node starts; the next one,
//!   when it is a `send`/`csend`/`super`/`yield` that is not parenthesized,
//!   not a setter (`loc.operator`, Prism's `equal_loc`) and not an
//!   operator method without a dot, gets `Util#add_parentheses`: the
//!   character after its selector (keyword) removed, `(` inserted before
//!   it, `)` after the call (without a literal block). In Prism the walk
//!   goes over the visitor's ancestor stack: `ArgumentsNode`s (and the
//!   `StatementsNode`s the visitor enters directly) are not on it, a call
//!   with a literal block is one node where Parser has `block` around
//!   `send` (both start at the receiver), and every other Prism node
//!   starts where its Parser node does as far as this walk can tell: a
//!   `BlockNode` starts at `{`/`do`, after its call, and is not a call
//!   either way.
//! * `add_parentheses` removes the character after the selector, in
//!   Parser's buffer (one source-encoding character; a CRLF is one `\n`).
//!   With no space there (`a.+Hash[x, y]`), that character is the `H` the
//!   hash replacement already covers, so inserting `(` raises
//!   `Parser::ClobberingError`: `Commissioner` rescues it, the offense is
//!   lost and the node is not ignored (on enabled lines only: a disabled
//!   offense never runs its corrector block).

use super::nodes::Kind;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Location, Node};

use super::util::{byte_at_char, has_parser_args, is_global_const, operator_method, send_range};

pub const COP_NAME: &str = "Style/HashConversion";
pub const COP: super::Cop = super::Cop {
    native: Some(&HashConversion),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (94 offenses), 5 repos src/default (rails 41, discourse 17, sinatra 1), edge cases (AllowSplatArgument true/false/nil, Ruby 2.7/3.3/3.4, CRLF, Latin-1, Shift_JIS, binary, op-assign `Hash[x] += 1`, super/yield/setter/operator parents, block-pass, anonymous `*`/`**`/`&`); `a.+Hash[x, y]` raises ClobberingError upstream: same cop error. Verified: native under RUBOCOP_NATIVE_EXPECT_NATIVE for AllowSplatArgument true/false/nil; copdiff spec+default+src 158/158 0 diffs; difftest specs 94/94 and 5 repos src/default 0 diffs, -a/-A 0 correction diffs; edge dir (9 configs: AllowSplatArgument x Ruby 2.7/3.3/3.4; CRLF, Latin-1, Shift_JIS, multibyte idents, comment/heredoc args, csend, numblock/itblock receivers, nested Hash[], op-assign, super/yield/setter/operator/block-pass parents, `.==Hash[...]`/`a.+Hash[...]` ClobberingError) 0 diffs incl. -a/-A; binary source compared via emacs output and corrected bytes (upstream JSON formatter fails on invalid UTF-8)",
};

const MSG_TO_H: &str = "Prefer `ary.to_h` to `Hash[ary]`.";
const MSG_LITERAL_MULTI_ARG: &str = "Prefer literal hash to `Hash[arg1, arg2, ...]`.";
const MSG_LITERAL_HASH_ARG: &str = "Prefer literal hash to `Hash[key: value, ...]`.";
const MSG_SPLAT: &str = "Prefer `array_of_pairs.to_h` to `Hash[*array]`.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashConversion;

impl super::NativeCop for HashConversion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch('AllowSplatArgument', true)`, used for truthiness.
        let allow_splat = cop_config
            .get("AllowSplatArgument")
            .is_none_or(|v| v.truthy());
        Ok(Box::new(Configured { allow_splat }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    allow_splat: bool,
}

/// The `Hash[...]` of an index op-assignment (`Hash[x] += 1`), or the next
/// node when it is none.
macro_rules! index_write {
    ($node:ident) => {{
        if $node.is_safe_navigation() || !is_hash_receiver($node.receiver()) {
            continue;
        }
        let begin = $node.location().start() as usize;
        let end = $node.closing_loc().end() as usize;
        let args = call_args($node.arguments(), $node.block().map(|b| b.as_node()));
        Target { begin, end, args }
    }};
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut c = Checker {
            _pr: std::marker::PhantomData,
            file,
            src: file.source,
            allow_splat: self.allow_splat,
            stack: Vec::new(),
            ignored: Vec::new(),
            offenses: Vec::new(),
        };
        let nodes = file.nodes();
        let kinds = [
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
        ];
        for id in nodes.ids_of_any(&kinds) {
            let node = nodes.node(id);
            let target = if let Some(n) = node.as_call_node() {
                if n.name().as_slice() != b"[]"
                    || n.is_safe_navigation()
                    || !is_hash_receiver(n.receiver())
                {
                    continue;
                }
                let (begin, end) = send_range(&n);
                let args = call_args(n.arguments(), n.block());
                Target { begin, end, args }
            } else if let Some(n) = node.as_index_operator_write_node() {
                index_write!(n)
            } else if let Some(n) = node.as_index_or_write_node() {
                index_write!(n)
            } else {
                let n = node
                    .as_index_and_write_node()
                    .expect("an IndexAndWriteNode");
                index_write!(n)
            };
            // The old walk's stack: the nodes ruby-prism's visitor entered
            // (branch or leaf), outermost first, the node itself last.
            let mut chain: Vec<_> = std::iter::once(id).chain(nodes.ancestors(id)).collect();
            chain.reverse();
            c.stack.clear();
            c.stack.extend(
                chain
                    .into_iter()
                    .filter(|&a| nodes.entered(a))
                    .map(|a| Anc::of(nodes.node(a))),
            );
            c.on_hash_send(target);
        }
        c.offenses
    }
}

/// A Prism ancestor, as far as `add_parentheses_to_parent_call` tells
/// them apart.
#[derive(Clone, Copy)]
struct Anc {
    start: usize,
    kind: AncKind,
}

#[derive(Clone, Copy)]
enum AncKind {
    /// A `send`/`csend` (no literal block in between: a call with a
    /// literal block is reached from its receiver or arguments only).
    Call {
        /// `parenthesized? || operator_syntax?`: leave it alone.
        skip: bool,
        /// End of the selector (`None`: no selector).
        selector_end: Option<usize>,
        has_args: bool,
        /// End of the Parser `send`.
        end: usize,
    },
    /// `super` with arguments, or `yield`.
    Keyword {
        parenthesized: bool,
        keyword_end: usize,
        has_args: bool,
        end: usize,
    },
    Other,
}

/// A `Hash[...]` send: its Parser range and arguments.
struct Target<'pr> {
    begin: usize,
    end: usize,
    args: Vec<Node<'pr>>,
}

struct Checker<'a, 'f, 'pr> {
    _pr: std::marker::PhantomData<&'pr ()>,
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    allow_splat: bool,
    stack: Vec<Anc>,
    /// Ranges of the `Hash[]` sends handled (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn loc_range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn node_range(node: &Node<'_>) -> (usize, usize) {
    loc_range(&node.location())
}

/// Parser's `parenthesized?` on a call: `loc.end` is `)`.
fn call_parenthesized(call: &CallNode<'_>) -> bool {
    call.closing_loc().is_some_and(|l| l.as_slice() == b")")
}

/// Parser's arguments of a call: its arguments and a `&blk`.
fn call_args<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    args
}

impl Anc {
    fn of(node: &Node<'_>) -> Anc {
        let start = node.location().start() as usize;
        let kind = if let Some(call) = node.as_call_node() {
            let name = call.name();
            let operator_syntax = call.equal_loc().is_some()
                || (operator_method(name.as_slice()) && call.call_operator_loc().is_none());
            AncKind::Call {
                skip: call_parenthesized(&call) || operator_syntax,
                selector_end: call.message_loc().map(|l| l.end() as usize),
                has_args: has_parser_args(&call),
                end: send_range(&call).1,
            }
        } else if let Some(s) = node.as_super_node() {
            let mut end = s.keyword_loc().end() as usize;
            if let Some(a) = s.arguments() {
                end = end.max(a.location().end() as usize);
            }
            if let Some(r) = s.rparen_loc() {
                end = end.max(r.end() as usize);
            }
            let mut has_args = s.arguments().is_some();
            if let Some(b) = s.block()
                && b.as_block_argument_node().is_some()
            {
                end = end.max(b.location().end() as usize);
                has_args = true;
            }
            AncKind::Keyword {
                parenthesized: s.rparen_loc().is_some(),
                keyword_end: s.keyword_loc().end() as usize,
                has_args,
                end,
            }
        } else if let Some(y) = node.as_yield_node() {
            AncKind::Keyword {
                parenthesized: y.rparen_loc().is_some(),
                keyword_end: y.keyword_loc().end() as usize,
                has_args: y.arguments().is_some(),
                end: y.location().end() as usize,
            }
        } else {
            AncKind::Other
        };
        Anc { start, kind }
    }
}

impl<'pr> Checker<'_, '_, 'pr> {
    /// `on_send` on a `Hash[...]` send.
    fn on_hash_send(&mut self, t: Target<'pr>) {
        if self
            .ignored
            .iter()
            .any(|&(b, e)| b <= t.begin && e >= t.end)
        {
            return;
        }
        let raised = if t.args.len() == 1 {
            self.single_argument(&t)
        } else {
            self.multi_argument(&t)
        };
        // `ignore_node` is not reached when the callback raised.
        if !raised {
            self.ignored.push((t.begin, t.end));
        }
    }

    /// True when upstream's callback raises.
    fn single_argument(&mut self, t: &Target<'pr>) -> bool {
        let first = &t.args[0];
        if first.as_hash_node().is_some() || first.as_keyword_hash_node().is_some() {
            let (b, e) = node_range(first);
            let mut replacement = self.source(b, e);
            if first.as_keyword_hash_node().is_some() {
                replacement = [b"{".as_slice(), &replacement, b"}"].concat();
            }
            let mut c = self.corrector();
            let ok = c.replace(t.begin, t.end, replacement).is_ok()
                && self.add_parentheses_to_parent_call(t, &mut c);
            return self.push_or_raise(t, MSG_LITERAL_HASH_ARG, c, ok);
        } else if first.as_splat_node().is_some() {
            if !self.allow_splat {
                self.push(t, MSG_SPLAT, None);
            }
        } else if let Some(zip) = zip_without_argument(first) {
            let mut c = self.corrector();
            let ok = if call_parenthesized(&zip) {
                let (b, e) = loc_range(&zip.closing_loc().unwrap());
                c.insert_before(b, e, "[]").is_ok()
            } else {
                let (b, e) = send_range(&zip);
                c.insert_after(b, e, "([])").is_ok()
            };
            self.push(t, MSG_TO_H, ok.then_some(c));
        } else {
            let (b, e) = node_range(first);
            let mut replacement = self.source(b, e);
            if requires_parens(first) {
                replacement = [b"(".as_slice(), &replacement, b")"].concat();
            }
            replacement.extend_from_slice(b".to_h");
            let mut c = self.corrector();
            let ok = c.replace(t.begin, t.end, replacement).is_ok();
            self.push(t, MSG_TO_H, ok.then_some(c));
        }
        false
    }

    /// True when upstream's callback raises.
    fn multi_argument(&mut self, t: &Target<'pr>) -> bool {
        if t.args
            .iter()
            .any(|a| a.as_splat_node().is_some_and(|s| s.expression().is_some()))
        {
            return false;
        }
        if t.args.len() % 2 == 1 {
            self.push(t, MSG_LITERAL_MULTI_ARG, None);
            return false;
        }
        let pairs: Vec<Vec<u8>> = t
            .args
            .chunks(2)
            .map(|pair| {
                let (b1, e1) = node_range(&pair[0]);
                let (b2, e2) = node_range(&pair[1]);
                [self.source(b1, e1), b" => ".to_vec(), self.source(b2, e2)].concat()
            })
            .collect();
        let replacement = [b"{".as_slice(), &pairs.join(b", ".as_slice()), b"}"].concat();
        let mut c = self.corrector();
        let ok = c.replace(t.begin, t.end, replacement).is_ok()
            && self.add_parentheses_to_parent_call(t, &mut c);
        self.push_or_raise(t, MSG_LITERAL_MULTI_ARG, c, ok)
    }

    /// An offense whose corrector block may have raised
    /// `Parser::ClobberingError` (`add_parentheses` inserting `(` inside
    /// the replaced node, as in `a.+Hash[x, y]`): `Commissioner` rescues it
    /// and the offense is lost. The block only runs on enabled lines.
    fn push_or_raise(&mut self, t: &Target<'pr>, message: &str, c: Corrector, ok: bool) -> bool {
        if ok {
            self.push(t, message, Some(c));
            return false;
        }
        if !self.file.enabled_lines(COP_NAME, t.begin, t.end) {
            self.push(t, message, None);
            return false;
        }
        let (line, column) = self.src.line_index().line_col(t.begin);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(column as u64),
            class: "Parser::ClobberingError".into(),
            message: "Parser::Source::TreeRewriter detected clobbering".into(),
        });
        true
    }

    /// `add_parentheses_to_parent_call`; false when a corrector call fails.
    fn add_parentheses_to_parent_call(&self, t: &Target<'pr>, c: &mut Corrector) -> bool {
        // The top of the stack is the node itself (or the `op_asgn` holding
        // it, which starts where it does).
        let ancestors = &self.stack[..self.stack.len().saturating_sub(1)];
        let Some(parent) = ancestors.iter().rev().find(|a| a.start != t.begin) else {
            return true;
        };
        match parent.kind {
            AncKind::Call {
                skip: false,
                selector_end: Some(sel),
                has_args,
                end,
            } => self.add_parentheses(c, sel, has_args, end),
            // No selector: `loc.selector.end` raises upstream. Only
            // `foo.()`, which is parenthesized.
            AncKind::Call {
                skip: false,
                selector_end: None,
                ..
            } => true,
            AncKind::Keyword {
                parenthesized: false,
                keyword_end,
                has_args,
                end,
            } => self.add_parentheses(c, keyword_end, has_args, end),
            _ => true,
        }
    }

    /// `Util#add_parentheses` on a call, `super` or `yield`.
    fn add_parentheses(
        &self,
        c: &mut Corrector,
        selector_end: usize,
        has_args: bool,
        end: usize,
    ) -> bool {
        if !has_args {
            return c.insert_after(end, end, "()").is_ok();
        }
        // `selector.end.resize(1)`: one character of Parser's buffer (in
        // the source encoding; a CRLF is one `\n` there).
        let next = byte_at_char(
            self.src,
            self.src.line_index().char_offset(selector_end) + 1,
        );
        let len = next.min(self.src.raw.len()) - selector_end;
        let args_begin = (selector_end, selector_end + len);
        c.remove(args_begin.0, args_begin.1).is_ok()
            && c.insert_before(args_begin.0, args_begin.1, "(").is_ok()
            && c.insert_after(end, end, ")").is_ok()
    }

    /// `Range#source` as replacement text: the buffer's UTF-8, CRLF as LF.
    fn source(&self, begin: usize, end: usize) -> Vec<u8> {
        let mut out = Vec::new();
        self.src.buffer_bytes(begin, end, &mut out);
        out
    }

    fn corrector(&self) -> Corrector {
        Corrector::new(self.src.raw.len())
    }

    fn push(&mut self, t: &Target<'pr>, message: &str, corrector: Option<Corrector>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin: t.begin,
            end: t.end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }
}

/// `use_zip_method_without_argument?`: a `send` (not `csend`, not a
/// block) of `zip` without arguments.
fn zip_without_argument<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation()
        || call.block().is_some_and(|b| b.as_block_node().is_some())
        || call.name().as_slice() != b"zip"
        || has_parser_args(&call)
    {
        return None;
    }
    Some(call)
}

/// `requires_parens?`.
fn requires_parens(node: &Node<'_>) -> bool {
    if let Some(call) = node.as_call_node() {
        if call.block().is_none_or(|b| b.as_block_node().is_none()) {
            if call.name().as_slice() == b"[]" {
                return false;
            }
            if has_parser_args(&call) && !call_parenthesized(&call) {
                return true;
            }
        }
        return false;
    }
    node.as_and_node().is_some() || node.as_or_node().is_some()
}

fn is_hash_receiver(recv: Option<Node<'_>>) -> bool {
    recv.is_some_and(|r| is_global_const(&r, &[b"Hash"]))
}
