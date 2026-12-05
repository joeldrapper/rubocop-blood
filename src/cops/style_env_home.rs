//! `Style/EnvHome`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches
//! `(send (const {cbase nil?} :ENV) {:[] :fetch} (str "HOME") ...)` in
//! `on_send` (no `on_csend`), skips a call whose two arguments end in
//! something other than `nil`, and a call with a literal block, and
//! replaces the call with `Dir.home`.
//!
//! Parser node shapes this relies on:
//!
//! * `ENV['HOME']` is a `send` of `:[]` (no `index` node). The `send`
//!   inside `ENV['HOME'] ||= x` / `&&=` / `+=` (Prism's `Index*WriteNode`)
//!   is one too, ranging from the receiver to `]`; upstream reports and
//!   corrects it. `ENV['HOME'] = x` and masgn targets are `:[]=`.
//! * A block-pass (`&b`) is an argument in Parser (Prism's `block`), so
//!   `ENV.fetch('HOME', &b)` has two arguments, the second not `nil`.
//! * A literal block (`{}` / `do end`, numbered or `it`) wraps the call:
//!   `node.block_node` is set and the call is skipped.
//! * `(str "HOME")` is a non-interpolated `StringNode` whose value is
//!   `HOME` (escapes resolved); adjacent literals (`"HO" "ME"`) are `dstr`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/EnvHome";

const MSG: &str = "Use `Dir.home` instead.";

pub const COP: super::Cop = super::Cop {
    native: Some(&EnvHome),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus, 5 repos src/default, full rubocop spec suite (4 offenses), Safe/SafeAutoCorrect true and TargetRubyVersion 2.7/3.4 variants, edge cases (`&.` skipped, `::ENV`/`Foo::ENV`, fetch with nil/default/block-pass/splat/kwargs/3 args, literal/numbered/`it` blocks, escaped and adjacent strings, heredoc, `Index*WriteNode` sends like `ENV['HOME'] ||= x`, CRLF, ISO-8859-1, Shift_JIS)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EnvHome;

struct Configured {
    /// `safe_autocorrect?` (`Offense#correction_safe`).
    safe: bool,
}

impl super::NativeCop for EnvHome {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut finder = Finder { ranges: vec![] };
        finder.visit(&file.parse.node());
        finder
            .ranges
            .into_iter()
            .map(|(begin, end)| {
                let mut o = super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.to_string(),
                    begin,
                    end,
                    Some(vec![Edit {
                        begin,
                        end,
                        replacement: b"Dir.home".to_vec(),
                        replacement_json: None,
                    }]),
                );
                o.correction_safe = self.safe;
                o
            })
            .collect()
    }
}

struct Finder {
    ranges: Vec<(usize, usize)>,
}

/// `(str "HOME")`.
fn is_home_str(node: &Node<'_>) -> bool {
    node.as_string_node()
        .is_some_and(|s| s.unescaped() == b"HOME")
}

/// The matcher plus the argument filter, on the Parser `send`'s parts:
/// receiver, method name, Parser arguments (Prism arguments, then a
/// block-pass), and whether a literal block wraps it.
fn offense_at(
    receiver: Option<Node<'_>>,
    name: &[u8],
    args: &[Node<'_>],
    literal_block: bool,
) -> bool {
    let Some(recv) = receiver else {
        return false;
    };
    if !super::util::is_global_const(&recv, &[b"ENV"]) {
        return false;
    }
    if name != b"[]" && name != b"fetch" {
        return false;
    }
    let Some(first) = args.first() else {
        return false;
    };
    if !is_home_str(first) {
        return false;
    }
    if args.len() == 2 && args[1].as_nil_node().is_none() {
        return false;
    }
    !literal_block
}

fn parser_args<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    v.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    v
}

impl Finder {
    /// The `send` of an `Index*WriteNode` (`ENV['HOME'] ||= x`).
    fn index_write<'pr>(
        &mut self,
        safe_nav: bool,
        receiver: Option<Node<'pr>>,
        arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
        block: Option<ruby_prism::BlockArgumentNode<'pr>>,
        closing_end: usize,
    ) {
        if safe_nav {
            return;
        }
        let begin = receiver.as_ref().map(|r| r.location().start() as usize);
        let args = parser_args(arguments, block.map(|b| b.as_node()));
        if offense_at(receiver, b"[]", &args, false) {
            self.ranges.push((begin.unwrap(), closing_end));
        }
    }
}

impl<'pr> Visit<'pr> for Finder {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation() {
            let block = node.block();
            let literal = block.as_ref().is_some_and(|b| b.as_block_node().is_some());
            let args = parser_args(node.arguments(), block);
            if offense_at(node.receiver(), node.name().as_slice(), &args, literal) {
                self.ranges.push(super::util::send_range(node));
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_or_write_node(&mut self, node: &ruby_prism::IndexOrWriteNode<'pr>) {
        self.index_write(
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
        );
        ruby_prism::visit_index_or_write_node(self, node);
    }

    fn visit_index_and_write_node(&mut self, node: &ruby_prism::IndexAndWriteNode<'pr>) {
        self.index_write(
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
        );
        ruby_prism::visit_index_and_write_node(self, node);
    }

    fn visit_index_operator_write_node(&mut self, node: &ruby_prism::IndexOperatorWriteNode<'pr>) {
        self.index_write(
            node.is_safe_navigation(),
            node.receiver(),
            node.arguments(),
            node.block(),
            node.closing_loc().end() as usize,
        );
        ruby_prism::visit_index_operator_write_node(self, node);
    }
}
