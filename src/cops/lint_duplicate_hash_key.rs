//! `Lint/DuplicateHashKey`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_hash` takes the hash's pair keys that are
//! `recursive_basic_literal?` or `const_type?` and reports every key after
//! the first of each `group_by` group (`Duplication#consecutive_duplicates`).
//!
//! * Parser `hash` and `kwargs` (RuboCop reaches both through `on_hash`) are
//!   Prism's `HashNode` and `KeywordHashNode`; a `kwsplat` is no pair.
//! * `recursive_basic_literal?` is replayed over Prism with Parser's types:
//!   a `send` (no safe navigation, no literal block) of a comparison
//!   operator, `*`, `!` or `<=>` with literal receiver and arguments;
//!   `and`/`or`, `begin` (parentheses, `#{}`), `pair` and the composite
//!   literals (`dstr`, `dsym`, `xstr`, `regexp`, `array`, `hash`, ranges)
//!   whose children all are; the basic literals (`str`, `sym`, `int`,
//!   `float`, `rational`, `complex`, `true`, `false`, `nil`; `__FILE__` and
//!   `__LINE__` are `str`/`int`; under parser_whitequark a sign before a
//!   numeric literal, `- 1`, is part of it). `__ENCODING__` is a `const`.
//! * `group_by` compares with `hash`/`eql?`, i.e. type and children; it is
//!   reproduced with `util::ParserEq` (`'a'` and `"a"`, `1` and `0x1`, `0.0`
//!   and `-0.0` are equal; `1` and `1.0` are not). Under parser_whitequark a
//!   `<<~` heredoc's cached `hash` predates Parser's in-place dedent, so it
//!   only groups with a key equal both before and after the dedent.
//! * The offense is the key's range; a label key (`a:`, `"a":`) ends
//!   before its colon, as Parser's `pair_keyword`/`pair_quoted` maps it.

use super::util::{ParserEq, literal_block, offense, parser_args, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{HashNode, KeywordHashNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateHashKey";
const MSG: &str = "Duplicated key in hash literal.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateHashKey),
    notes: "0 diffs: spec corpus, 10 repos (own/default config), edge cases (empty %q()/heredoc keys, \
            numerics under 2.7/3.4, consts, __FILE__, kwargs); no options, no autocorrect; \
            Parser key equality via util::ParserEq",
};

pub struct DuplicateHashKey;

pub struct Cfg;

impl super::NativeCop for DuplicateHashKey {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut c = Checker {
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: whitequark,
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
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_hash(&mut self, elements: ruby_prism::NodeList<'_>) {
        let mut seen = HashSet::new();
        for e in &elements {
            let Some(pair) = e.as_assoc_node() else {
                continue;
            };
            let key = pair.key();
            if !(recursive_basic_literal(&key, self.eq.fold_signed_numeric) || is_const(&key)) {
                continue;
            }
            if seen.insert(self.eq.sexp(&key)) {
                continue;
            }
            let l = key.location();
            let mut end = l.end() as usize;
            if label_closing(&key).is_some_and(|c| c.ends_with(b":")) {
                end -= 1;
            }
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.into(),
                l.start() as usize,
                end,
                None,
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_hash_node(&mut self, node: &HashNode<'pr>) {
        self.on_hash(node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &KeywordHashNode<'pr>) {
        self.on_hash(node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }
}

/// The closing of a symbol key (`:` or `":` for a label).
fn label_closing<'pr>(key: &Node<'pr>) -> Option<&'pr [u8]> {
    if let Some(s) = key.as_symbol_node() {
        return s.closing_loc().map(|l| l.as_slice());
    }
    key.as_interpolated_symbol_node()
        .and_then(|s| s.closing_loc())
        .map(|l| l.as_slice())
}

/// `const_type?` (`__ENCODING__` is `Encoding::UTF_8`).
fn is_const(node: &Node<'_>) -> bool {
    node.as_constant_read_node().is_some()
        || node.as_constant_path_node().is_some()
        || node.as_source_encoding_node().is_some()
}

/// rubocop-ast's `recursive_basic_literal?` on the Parser node for `node`.
fn recursive_basic_literal(node: &Node<'_>, fold: bool) -> bool {
    const METHODS: &[&[u8]] = &[
        b"==", b"===", b"!=", b"<=", b">=", b">", b"<", b"*", b"!", b"<=>",
    ];
    let all =
        |list: ruby_prism::NodeList<'_>| list.iter().all(|n| recursive_basic_literal(&n, fold));
    let parts = |list: ruby_prism::NodeList<'_>| {
        list.iter().all(|p| {
            if p.as_string_node().is_some() {
                true
            } else if let Some(e) = p.as_embedded_statements_node() {
                e.statements().is_none_or(|s| all(s.body()))
            } else {
                // `#@a` is the variable itself.
                p.as_embedded_variable_node().is_none() && recursive_basic_literal(&p, fold)
            }
        })
    };
    if let Some(c) = node.as_call_node() {
        if fold && signed_numeric(&c).is_some() {
            return true;
        }
        literal_block(&c).is_none()
            && !c.is_safe_navigation()
            && METHODS.contains(&c.name().as_slice())
            && c.receiver()
                .is_some_and(|r| recursive_basic_literal(&r, fold))
            && parser_args(c.arguments(), c.block())
                .iter()
                .all(|a| recursive_basic_literal(a, fold))
    } else if let Some(n) = node.as_and_node() {
        recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
    } else if let Some(n) = node.as_or_node() {
        recursive_basic_literal(&n.left(), fold) && recursive_basic_literal(&n.right(), fold)
    } else if let Some(n) = node.as_interpolated_string_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_symbol_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_x_string_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_interpolated_regular_expression_node() {
        parts(n.parts())
    } else if let Some(n) = node.as_array_node() {
        all(n.elements())
    } else if let Some(n) = node.as_hash_node() {
        all(n.elements())
    } else if let Some(n) = node.as_keyword_hash_node() {
        all(n.elements())
    } else if let Some(n) = node.as_assoc_node() {
        recursive_basic_literal(&n.key(), fold) && recursive_basic_literal(&n.value(), fold)
    } else if let Some(n) = node.as_range_node() {
        n.left().is_none_or(|l| recursive_basic_literal(&l, fold))
            && n.right().is_none_or(|r| recursive_basic_literal(&r, fold))
    } else if let Some(n) = node.as_parentheses_node() {
        n.body().is_none_or(|b| match b.as_statements_node() {
            Some(s) => all(s.body()),
            None => recursive_basic_literal(&b, fold),
        })
    } else {
        node.as_string_node().is_some()
            || node.as_x_string_node().is_some()
            || node.as_regular_expression_node().is_some()
            || node.as_symbol_node().is_some()
            || node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
            || node.as_true_node().is_some()
            || node.as_false_node().is_some()
            || node.as_nil_node().is_some()
            || node.as_source_file_node().is_some()
            || node.as_source_line_node().is_some()
    }
}
