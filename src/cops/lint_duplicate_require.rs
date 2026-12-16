//! `Lint/DuplicateRequire`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send` takes `(send {nil? (const _ :Kernel)}
//! {:require :require_relative} _)` whose parent is a `begin`/`kwbegin`, and
//! reports it when the set kept for that parent node (by identity) already
//! holds `"#{method_name}#{first_argument}"`.
//!
//! * The parent: a require can only repeat in a parent holding at least two
//!   statements, and those are exactly Prism's `StatementsNode`s with two or
//!   more statements (a body, the program, parentheses, `#{}`, `begin`...).
//!   So each such `StatementsNode` gets its own set, filled from its direct
//!   children in order. A call with a literal block is a `block` in Parser
//!   (the `send`'s parent is the block), so it never counts.
//! * The receiver: none, or a `Kernel` constant with any scope (`Kernel`,
//!   `::Kernel`, `Foo::Kernel`); `&.` is a `csend`, which upstream does not
//!   check. Exactly one Parser argument (a `&blk` counts).
//! * The key: `first_argument.to_s` is the node's s-expression text, so two
//!   arguments match when their Parser nodes are `eql?` (`util::ParserEq`'s
//!   `sexp`: `'a'` and `"a"` match, a `dstr` only an equal `dstr`) and, in
//!   addition, their zero float literals have the same signs, which
//!   `Float#inspect` shows (`-0.0` vs `0.0`, also inside a `complex`, and a
//!   sign parser_whitequark folds in, `- 0.0`) although `eql?` ignores them.
//!   Limits, as in `ParserEq`'s `==`: in a transcoded (non-UTF-8, non-binary)
//!   source a non-ASCII value with an escape is keyed by its source text
//!   (`"\xe9"` and `"\xE9"` do not match there), and in a binary source
//!   under parser_whitequark (TargetRubyVersion < 3.3) a non-ASCII `\u`
//!   escape's value is UTF-8 or binary depending on the lexer's state (not
//!   on the literal alone), so it is not kept apart (`"\u00e9"` always
//!   matches `"\xC3\xA9"` here; upstream only sometimes). A literal block
//!   (`lambda { 1 }`, `->{ 1 }`, `foo { _1 }`) is keyed by `ParserEq`'s
//!   serialization of blocks, whereas upstream's `to_s` is structural.
//! * The correction (unsafe) is `range_for_statement_removal`: the whole
//!   lines with the final newline when the call begins its line and only
//!   whitespace or a comment follows it, else the call plus the spaces and
//!   tabs after it.

use super::util::{
    ParserEq, begins_its_line, is_space, offense, parser_args, signed_numeric, whole_lines_removal,
};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, FloatNode, Node, StatementsNode, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateRequire";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateRequire),
    notes: "0 diffs: spec corpus, 10 real-repo runs (own/default config, no offenses), \
            autocorrect a/A on rails/mastodon/discourse and A on the spec corpus; no options; \
            argument key via util::ParserEq (block arguments by its block serialization)",
};

pub struct DuplicateRequire;

pub struct Cfg;

impl super::NativeCop for DuplicateRequire {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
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
        let enc = file.source.encoding();
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut c = Checker {
            source: file.source,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                stale_heredoc_hash: false,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        c.visit(&file.parse.node());
        c.offenses
    }
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

/// The method name of a `require_call?` match.
fn require_call<'pr>(call: &CallNode<'pr>) -> Option<&'static str> {
    if call.is_safe_navigation() || call.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    let name = match call.name().as_slice() {
        b"require" => "require",
        b"require_relative" => "require_relative",
        _ => return None,
    };
    if let Some(recv) = call.receiver() {
        let kernel = if let Some(c) = recv.as_constant_read_node() {
            c.name().as_slice() == b"Kernel"
        } else if let Some(p) = recv.as_constant_path_node() {
            p.name().is_some_and(|n| n.as_slice() == b"Kernel")
        } else {
            false
        };
        if !kernel {
            return None;
        }
    }
    Some(name)
}

impl Checker<'_> {
    fn on_statements(&mut self, node: &StatementsNode<'_>) {
        let mut required = HashSet::new();
        for stmt in &node.body() {
            let Some(call) = stmt.as_call_node() else {
                continue;
            };
            let Some(method) = require_call(&call) else {
                continue;
            };
            let args = parser_args(call.arguments(), call.block());
            let [arg] = args.as_slice() else {
                continue;
            };
            let key = (method, self.eq.sexp(arg), zero_float_signs(&self.eq, arg));
            if required.insert(key) {
                continue;
            }
            let l = call.location();
            let (begin, end) = (l.start() as usize, l.end() as usize);
            let edit = self.statement_removal(begin, end);
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!("Duplicate `{method}` detected."),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
    }

    /// `RangeHelp#range_for_statement_removal`.
    fn statement_removal(&self, begin: usize, end: usize) -> Edit {
        let src = &self.source.raw;
        let line_end = src[end..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(src.len(), |i| end + i);
        let rest = &src[end..line_end];
        let rest_ok = match rest.iter().position(|&b| !is_space(b)) {
            None => true,
            Some(i) => rest[i] == b'#',
        };
        if begins_its_line(self.source, begin) && rest_ok {
            return whole_lines_removal(src, begin, end);
        }
        let stop = end
            + src[end..]
                .iter()
                .take_while(|&&b| b == b' ' || b == b'\t')
                .count();
        Edit {
            begin,
            end: stop,
            replacement: vec![],
            replacement_json: None,
        }
    }
}

/// The signs (`true`: negative) of the zero float literals in `node`, in
/// source order, as Parser builds them: the part of `Node#to_s` that
/// [`ParserEq::sexp`] leaves out.
fn zero_float_signs(eq: &ParserEq<'_>, node: &Node<'_>) -> Vec<bool> {
    let mut v = ZeroFloats {
        fold: eq.fold_signed_numeric,
        signs: vec![],
    };
    v.visit(node);
    v.signs
}

struct ZeroFloats {
    fold: bool,
    signs: Vec<bool>,
}

impl ZeroFloats {
    /// A numeric literal, negated if `neg`.
    fn numeric(&mut self, node: &Node<'_>, neg: bool) {
        if let Some(f) = node.as_float_node() {
            self.float(&f, neg);
        } else if let Some(i) = node.as_imaginary_node() {
            self.numeric(&i.numeric(), neg);
        }
    }

    fn float(&mut self, node: &FloatNode<'_>, neg: bool) {
        let f = node.value();
        if f == 0.0 {
            self.signs.push(f.is_sign_negative() != neg);
        }
    }
}

impl<'pr> Visit<'pr> for ZeroFloats {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.fold
            && let Some(r) = signed_numeric(node)
        {
            // parser_whitequark folds the sign into the literal.
            self.numeric(&r, node.name().as_slice() == b"-@");
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_float_node(&mut self, node: &FloatNode<'pr>) {
        self.float(node, false);
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_statements_node(&mut self, node: &StatementsNode<'pr>) {
        if node.body().len() >= 2 {
            self.on_statements(node);
        }
        ruby_prism::visit_statements_node(self, node);
    }
}
