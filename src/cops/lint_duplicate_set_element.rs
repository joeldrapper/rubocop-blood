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
//!   `nth_ref`/`back_ref`; `it` is an `lvar` only for target Ruby 3.4+
//!   under parser_prism, a `send` before or under parser_whitequark; `_1`
//!   is an `lvar` only for target Ruby 2.7+, a `send` before).
//! * Under parser_whitequark a constant name starting with a non-ASCII
//!   character (`É`, `A::É`; Prism: a constant) is an identifier: `A::É`
//!   is a `send`, `É` an `lvar` once a `É = ...` (Prism's `Constant*Write`
//!   / `ConstantTargetNode`) precedes it in its scope (`def`/`class`/
//!   `module`/`class <<` start a new one, blocks extend the outer one), a
//!   `send` otherwise.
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
    ConstantAndWriteNode, ConstantOperatorWriteNode, ConstantOrWriteNode, ConstantReadNode,
    ConstantTargetNode, ConstantWriteNode, IndexAndWriteNode, IndexOperatorWriteNode,
    IndexOrWriteNode, Node, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateSetElement";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateSetElement),
    notes: "0 diffs (native-confirmed, no options): spec corpus; rails, mastodon, discourse, sinatra, rubocop-rspec with own and default config; difftest -a and -A on rails/mastodon/discourse and the rubocop spec suite, plus a plain spec-suite difftest; edge files (op-assign, csend, blocks and `&blk`, numerics and `- 1`, heredocs, `it`/`_1`, non-ASCII constants and their assignment scopes, CRLF, BOM, ISO-8859-1) at TargetRubyVersion 2.6, 2.7 and 3.4, parser_prism at 3.3 and 3.4 and parser_whitequark at 3.4, offenses and -a/-A output; elements compared with util::ParserEq; a stale-hash `<<~` heredoc pair upstream reports in ~1 run in 256 (8-bit hash hint) is never reported",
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
        let it_lvar = !whitequark && file.config.target_ruby_version() >= 3.4;
        let numparam_lvar = file.config.target_ruby_version() >= 2.7;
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
            },
            it_lvar,
            numparam_lvar,
            whitequark,
            scopes: vec![(vec![], true)],
            reported: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    eq: ParserEq<'a>,
    /// Target Ruby >= 3.4 under parser_prism: `it` is `(lvar :it)`; before
    /// 3.4, or under parser_whitequark (which parses 3.4 as 3.3), it is
    /// `(send nil :it)`.
    it_lvar: bool,
    /// Target Ruby >= 2.7: a numbered parameter (`_1`, Prism's
    /// `LocalVariableReadNode`) is `(lvar :_1)`; Parser before 2.7 has none,
    /// so it is `(send nil :_1)`. (Prism reads `_1` only as a numbered
    /// parameter: a local of that name is a syntax error at its version.)
    numparam_lvar: bool,
    /// parser_whitequark: a constant name starting with a non-ASCII
    /// character is an identifier, so a `send`, or an `lvar` once assigned.
    whitequark: bool,
    /// Parser's static environment for those names: the non-ASCII-initial
    /// constants assigned so far per scope, and whether the scope is hard
    /// (`def`, `class`, `module`, `class <<`) or a block's.
    scopes: Vec<(Vec<Vec<u8>>, bool)>,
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
            if !(self.literal(e) || self.is_const(e) || self.is_variable(e)) {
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

/// A name Parser lexes as an identifier rather than a constant: its first
/// character is not ASCII.
fn non_ascii(name: &[u8]) -> bool {
    name.first().is_some_and(|b| !b.is_ascii())
}

impl Walker<'_> {
    /// `const_type?` (`__ENCODING__` is `Encoding::UTF_8`; under
    /// parser_whitequark `A::É` is a `send`, `É` a `send` or `lvar`).
    fn is_const(&self, node: &Node<'_>) -> bool {
        if let Some(c) = node.as_constant_read_node() {
            return !(self.whitequark && non_ascii(c.name().as_slice()));
        }
        if let Some(p) = node.as_constant_path_node() {
            return !(self.whitequark && p.name().is_some_and(|n| non_ascii(n.as_slice())));
        }
        node.as_source_encoding_node().is_some()
    }

    /// Under parser_whitequark, `É` is an `lvar` when an assignment to it
    /// precedes it in the scope (Parser's static environment).
    fn declared(&self, c: &ConstantReadNode<'_>) -> bool {
        let name = c.name();
        let name = name.as_slice();
        if !(self.whitequark && non_ascii(name)) {
            return false;
        }
        for (names, hard) in self.scopes.iter().rev() {
            if names.iter().any(|n| n == name) {
                return true;
            }
            if *hard {
                break;
            }
        }
        false
    }

    fn declare(&mut self, name: &[u8]) {
        if self.whitequark && non_ascii(name) {
            self.scopes.last_mut().unwrap().0.push(name.to_vec());
        }
    }

    /// `variable?`: `lvar`, `ivar`, `cvar`, `gvar`.
    fn is_variable(&self, node: &Node<'_>) -> bool {
        node.as_local_variable_read_node().is_some_and(|n| {
            let name = n.name();
            let name = name.as_slice();
            self.numparam_lvar
                || !(name.len() == 2 && name[0] == b'_' && matches!(name[1], b'1'..=b'9'))
        }) || (self.it_lvar && node.as_it_local_variable_read_node().is_some())
            || node.as_instance_variable_read_node().is_some()
            || node.as_class_variable_read_node().is_some()
            || node.as_global_variable_read_node().is_some()
            || node
                .as_constant_read_node()
                .is_some_and(|c| self.declared(&c))
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.scopes.push((vec![], true));
        ruby_prism::visit_def_node(self, node);
        self.scopes.pop();
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.scopes.push((vec![], true));
        ruby_prism::visit_class_node(self, node);
        self.scopes.pop();
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.scopes.push((vec![], true));
        ruby_prism::visit_module_node(self, node);
        self.scopes.pop();
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.scopes.push((vec![], true));
        ruby_prism::visit_singleton_class_node(self, node);
        self.scopes.pop();
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.scopes.push((vec![], false));
        ruby_prism::visit_block_node(self, node);
        self.scopes.pop();
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.scopes.push((vec![], false));
        ruby_prism::visit_lambda_node(self, node);
        self.scopes.pop();
    }

    fn visit_constant_write_node(&mut self, node: &ConstantWriteNode<'pr>) {
        self.declare(node.name().as_slice());
        ruby_prism::visit_constant_write_node(self, node);
    }

    fn visit_constant_or_write_node(&mut self, node: &ConstantOrWriteNode<'pr>) {
        self.declare(node.name().as_slice());
        ruby_prism::visit_constant_or_write_node(self, node);
    }

    fn visit_constant_and_write_node(&mut self, node: &ConstantAndWriteNode<'pr>) {
        self.declare(node.name().as_slice());
        ruby_prism::visit_constant_and_write_node(self, node);
    }

    fn visit_constant_operator_write_node(&mut self, node: &ConstantOperatorWriteNode<'pr>) {
        self.declare(node.name().as_slice());
        ruby_prism::visit_constant_operator_write_node(self, node);
    }

    fn visit_constant_target_node(&mut self, node: &ConstantTargetNode<'pr>) {
        self.declare(node.name().as_slice());
        ruby_prism::visit_constant_target_node(self, node);
    }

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// The offense messages and ranges for `src` under `.rubocop.yml`
    /// `options` (which must configure natively, or the runner would bridge
    /// the cop).
    fn offenses(options: &str, src: &str) -> Vec<(String, usize, usize)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-duplicate-set-element-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  NewCops: disable\n{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = DuplicateSetElement
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .expect("configures natively");
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let out = cop
            .investigate(&file)
            .into_iter()
            .map(|o| (o.message, o.begin, o.end))
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    const SRC: &str = "Set[1, 1]\n::SortedSet.new([:a, :a])\n[x, x].to_set\n";

    #[test]
    fn configures_natively() {
        let expected = vec![
            ("Remove the duplicate element in Set.".to_string(), 7, 8),
            (
                "Remove the duplicate element in SortedSet.".to_string(),
                31,
                33,
            ),
        ];
        assert_eq!(offenses("", SRC), expected);
        assert_eq!(
            offenses(
                "  TargetRubyVersion: 3.4\n  ParserEngine: parser_prism\n",
                SRC
            ),
            expected
        );
    }

    #[test]
    fn numbered_parameter_is_a_send_below_ruby_27() {
        let src = "foo { Set[_1, _1] }\n";
        assert_eq!(
            offenses("", src),
            [("Remove the duplicate element in Set.".to_string(), 14, 16)]
        );
        assert_eq!(offenses("  TargetRubyVersion: 2.6\n", src), []);
    }

    #[test]
    fn it_is_a_variable_only_under_parser_prism_for_ruby_34() {
        let src = "foo { Set[it, it] }\n";
        let hit = [("Remove the duplicate element in Set.".to_string(), 14, 16)];
        assert_eq!(offenses("  TargetRubyVersion: 3.4\n", src), hit);
        assert_eq!(offenses("  TargetRubyVersion: 3.3\n", src), []);
        assert_eq!(
            offenses(
                "  TargetRubyVersion: 3.4\n  ParserEngine: parser_whitequark\n",
                src
            ),
            []
        );
    }

    #[test]
    fn non_ascii_constant_is_an_identifier_under_parser_whitequark() {
        let src =
            "Set[\u{c9}, \u{c9}]\nSet[A::\u{c9}, A::\u{c9}]\n\u{c9} = 1\nSet[\u{c9}, \u{c9}]\n";
        let msg = "Remove the duplicate element in Set.".to_string();
        assert_eq!(offenses("", src), [(msg.clone(), 45, 47)]);
        assert_eq!(
            offenses(
                "  TargetRubyVersion: 3.3\n  ParserEngine: parser_prism\n",
                src
            ),
            [(msg.clone(), 8, 10), (msg.clone(), 23, 28), (msg, 45, 47)]
        );
    }
}
