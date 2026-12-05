//! `Lint/DuplicateSetElement`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send`/`on_csend` (restricted to `[]`,
//! `new`, `to_set`) matches
//! `(send (const {nil? cbase} {:Set :SortedSet}) :[] $...)`,
//! `(send (const {nil? cbase} {:Set :SortedSet}) :new (array $...))` or
//! `(call (array $...) :to_set)`, then walks the elements: one that is
//! `literal?`, `const_type?` or `variable?` and already in the `Set` of seen
//! elements is reported, the others are added to it.
//!
//! * Prism shapes: every CallNode (a literal block does not matter; a `&blk`
//!   is a Parser argument, so `Set[a, &b]` has it as an element and
//!   `Set.new([..], &b)` / `[..].to_set(&b)` do not match), plus the `send`
//!   Parser builds inside `op_asgn`/`or_asgn`/`and_asgn`: Prism's
//!   `Index{Operator,Or,And}WriteNode` (`Set[1, 1] ||= x`, never `&.`) and
//!   `Call{Operator,Or,And}WriteNode` with read name `to_set`
//!   (`[1, 1].to_set ||= x`, `&.` allowed). Multiple-assignment targets are
//!   `[]=`/`to_set=` in Parser, so they never match.
//! * `literal?` is shallow, on Parser's type: `str`, `dstr`, `xstr`, `sym`,
//!   `dsym`, numerics, `array`, `hash` (a braceless hash too: RuboCop does
//!   not emit `kwargs`), `regexp`, ranges, `true`, `false`, `nil`;
//!   `__FILE__`/`__LINE__` are `str`/`int`, and under parser_whitequark a
//!   sign before a numeric literal (`- 1`) is part of it. `__ENCODING__` is
//!   a `const`. `variable?` is `lvar`, `ivar`, `cvar`, `gvar` (not
//!   `nth_ref`/`back_ref`; `it` is an `lvar` only for target Ruby 3.4+,
//!   a `send` before).
//! * `Set#include?` uses `hash`/`eql?`: `util::ParserEq`, with the stale
//!   `<<~` heredoc hash of parser_whitequark. Upstream is not deterministic
//!   there: while the seen set holds at most 8 elements, Ruby's small hash
//!   table compares only an 8-bit hint of `hash` before `eql?`, so a stale-
//!   hash pair that is `eql?` (`Set[<<~A, <<~B]` with bodies `  x` and `x`)
//!   is reported in about 1 run in 256. This port never reports it (the
//!   full-hash outcome, which upstream gives in the other 255 runs).
//! * The message names `node.receiver.const_name` (`::Set` is `Set`), or
//!   `Set` for `to_set`. The offense is the element; the correction removes
//!   from the end of the element before it (whatever it is) to the end of
//!   the duplicate.

use super::util::{ParserEq, offense, parser_args, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    ArgumentsNode, CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, Node, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateSetElement";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&DuplicateSetElement),
    notes: "0 diffs: spec corpus, corpus (own/default config), spec-suite difftest, autocorrect a/A (repos, spec mini corpus), scratch fixtures (Ruby 2.6/2.7/3.3/3.4, parser_prism on 3.3, `it`/`_1`, `- 1`, heredocs, CRLF, Latin-1, op-assign, nested sets); elements compared with util::ParserEq; a stale-hash `<<~` heredoc pair upstream reports in ~1 run in 256 (8-bit hash hint) is never reported",
};

pub struct DuplicateSetElement;

impl super::NativeCop for DuplicateSetElement {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let it_lvar = file.config.it_block();
        let enc = file.source.encoding();
        let mut w = Walker {
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                stale_heredoc_hash: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            it_lvar,
            reported: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    eq: ParserEq<'a>,
    /// Target Ruby >= 3.4: `it` is `(lvar :it)`, before `(send nil :it)`.
    it_lvar: bool,
    reported: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// `Set`/`SortedSet` as `(const {nil? cbase} _)`: its name.
fn set_const<'pr>(recv: Option<&Node<'pr>>) -> Option<&'pr [u8]> {
    let recv = recv?;
    let name = if let Some(c) = recv.as_constant_read_node() {
        c.name().as_slice()
    } else {
        let p = recv.as_constant_path_node()?;
        if p.parent().is_some() {
            return None;
        }
        p.name()?.as_slice()
    };
    matches!(name, b"Set" | b"SortedSet").then_some(name)
}

/// The elements of `(call (array $...) :to_set)`, given the receiver and
/// the Parser arguments.
fn to_set_elements<'pr>(recv: Option<Node<'pr>>, args: &[Node<'pr>]) -> Option<Vec<Node<'pr>>> {
    let arr = recv?.as_array_node()?;
    args.is_empty().then(|| arr.elements().iter().collect())
}

fn args_of<'pr>(args: Option<ArgumentsNode<'pr>>, block: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    parser_args(args, block)
}

impl Walker<'_> {
    fn on_call(&mut self, call: &CallNode<'_>) {
        let name = call.name().as_slice();
        let recv = call.receiver();
        let args = args_of(call.arguments(), call.block());
        match name {
            b"[]" | b"new" if !call.is_safe_navigation() => {
                let Some(class) = set_const(recv.as_ref()) else {
                    return;
                };
                if name == b"[]" {
                    self.check(class, &args);
                } else if let [a] = &args[..]
                    && let Some(arr) = a.as_array_node()
                {
                    let elems: Vec<Node<'_>> = arr.elements().iter().collect();
                    self.check(class, &elems);
                }
            }
            b"to_set" => {
                if let Some(elems) = to_set_elements(recv, &args) {
                    self.check(b"Set", &elems);
                }
            }
            _ => {}
        }
    }

    fn on_index_write(
        &mut self,
        recv: Option<Node<'_>>,
        safe_nav: bool,
        args: Option<ArgumentsNode<'_>>,
        block: Option<Node<'_>>,
    ) {
        if safe_nav {
            return;
        }
        if let Some(class) = set_const(recv.as_ref()) {
            self.check(class, &args_of(args, block));
        }
    }

    fn on_call_write(&mut self, recv: Option<Node<'_>>, read_name: &[u8]) {
        if read_name != b"to_set" {
            return;
        }
        if let Some(elems) = to_set_elements(recv, &[]) {
            self.check(b"Set", &elems);
        }
    }

    fn check(&mut self, class: &[u8], elems: &[Node<'_>]) {
        let mut seen = HashSet::new();
        for (i, e) in elems.iter().enumerate() {
            if !(self.literal(e) || is_const(e) || self.is_variable(e)) {
                continue;
            }
            if seen.insert(self.eq.sexp(e)) {
                continue;
            }
            // `index - 1` is never negative here: the first element is
            // always new.
            let prev = &elems[i - 1];
            let l = e.location();
            let (begin, end) = (l.start() as usize, l.end() as usize);
            if !self.reported.insert((begin, end)) {
                continue;
            }
            let edit = Edit {
                begin: prev.location().end() as usize,
                end,
                replacement: vec![],
                replacement_json: None,
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!(
                    "Remove the duplicate element in {}.",
                    String::from_utf8_lossy(class)
                ),
                begin,
                end,
                Some(vec![edit]),
            ));
        }
    }

    /// rubocop-ast's `literal?` (shallow) on the Parser node for `node`.
    fn literal(&self, node: &Node<'_>) -> bool {
        if let Some(c) = node.as_call_node() {
            return self.eq.fold_signed_numeric && signed_numeric(&c).is_some();
        }
        node.as_string_node().is_some()
            || node.as_interpolated_string_node().is_some()
            || node.as_x_string_node().is_some()
            || node.as_interpolated_x_string_node().is_some()
            || node.as_symbol_node().is_some()
            || node.as_interpolated_symbol_node().is_some()
            || node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
            || node.as_array_node().is_some()
            || node.as_hash_node().is_some()
            || node.as_keyword_hash_node().is_some()
            || node.as_regular_expression_node().is_some()
            || node.as_interpolated_regular_expression_node().is_some()
            || node.as_range_node().is_some()
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_nil_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
    }
}

/// `const_type?` (`__ENCODING__` is `Encoding::UTF_8`).
fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_source_encoding_node().is_some()
}

impl Walker<'_> {
    /// `variable?`: `lvar`, `ivar`, `cvar`, `gvar`.
    fn is_variable(&self, node: &Node<'_>) -> bool {
        node.as_local_variable_read_node().is_some()
            || (self.it_lvar && node.as_it_local_variable_read_node().is_some())
            || node.as_instance_variable_read_node().is_some()
            || node.as_class_variable_read_node().is_some()
            || node.as_global_variable_read_node().is_some()
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.on_index_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
        ruby_prism::visit_index_operator_write_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.on_index_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.on_index_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.arguments(),
            node.block().map(|b| b.as_node()),
        );
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        self.on_call_write(node.receiver(), node.read_name().as_slice());
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        self.on_call_write(node.receiver(), node.read_name().as_slice());
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        self.on_call_write(node.receiver(), node.read_name().as_slice());
        ruby_prism::visit_call_and_write_node(self, node);
    }
}
