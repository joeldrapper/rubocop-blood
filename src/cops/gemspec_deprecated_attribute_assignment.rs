//! `Gemspec/DeprecatedAttributeAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_block` only (no `numblock`/`itblock`
//! alias), matches
//!
//! ```text
//! (block (send (const (const {cbase nil?} :Gem) :Specification) :new) ...)
//! ```
//!
//! takes `block_node.first_argument.source` as the block variable, and
//! reports the first of the block's `descendants` (Parser pre-order) that is
//! a `send` whose receiver's source is that variable and whose method is
//! `test_files=`, `date=`, `specification_version=` or `rubygems_version=`,
//! or an `op_asgn` (`+=`, ...) whose lhs is such a `send` named `test_files`
//! (the loop in `use_deprecated_attributes?` reassigns `node` to the lhs on
//! the first attribute, so `spec.date += x` and the other attributes are
//! never reported as op-assigns: reproduced). `||=`/`&&=` never match. The
//! message is `Do not set `<attribute>` in gemspec.`; the correction removes
//! the offense's whole lines including the final newline.
//!
//! Parser shapes over Prism:
//!
//! * The block is a `BlockNode` on a non-safe-navigation `CallNode` named
//!   `new` without arguments, whose receiver is a `ConstantPathNode`
//!   `Specification` with parent `Gem` / `::Gem`.
//! * Parser makes `_1` blocks `numblock` (target Ruby 2.7+) and `it` blocks
//!   `itblock` (3.4+); those get no callback. Below those versions, and for
//!   blocks without parameters (or with `||`), `first_argument` is `nil` and
//!   upstream raises `NoMethodError` (reproduced as a cop error at the
//!   block, i.e. the call's start).
//! * The first argument is the first parameter by position, shadow
//!   arguments (`|;x|`) included; its source is its Prism location.
//! * Matching `send`s are non-safe-navigation `CallNode`s (range without a
//!   literal block, as Parser's `send`) and `CallTargetNode`s (multiple
//!   assignment, `for` and `rescue =>` targets); the op-assign is a
//!   `CallOperatorWriteNode` (its whole range).
//! * Pre-order follows Parser's child order: Prism's except `unless`, whose
//!   Parser `if` has the `else` branch before the body.

use super::util::{BlockKind, block_kind, literal_block, offense, send_range, whole_lines_removal};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BlockNode, CallNode, CallOperatorWriteNode, CallTargetNode, Location, Node, UnlessNode, Visit,
};

pub const COP_NAME: &str = "Gemspec/DeprecatedAttributeAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DeprecatedAttributeAssignment),
    notes: "0 diffs: spec corpus, 10 corpus variants, -a/-A (corpus + spec mini corpus), fixtures for Include override, TargetRubyVersion 2.6/3.4 (_1/it blocks, nil first_argument errors), cbase, op-asgn/||=, csend, masgn targets, unless/else order, heredoc, CRLF, non-UTF-8/magic encoding, shadow args, directives",
};

const ATTRIBUTES: [&[u8]; 4] = [
    b"test_files",
    b"date",
    b"specification_version",
    b"rubygems_version",
];

pub struct DeprecatedAttributeAssignment;

struct Cfg {
    /// Whether Parser (for the target Ruby) makes `_1`/`it` blocks
    /// `numblock`/`itblock`.
    numblock: bool,
    itblock: bool,
}

impl super::NativeCop for DeprecatedAttributeAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

/// `(send (const (const {cbase nil?} :Gem) :Specification) :new)`.
fn gem_specification_new(call: &CallNode<'_>) -> bool {
    if call.is_safe_navigation()
        || call.name().as_slice() != b"new"
        || call.arguments().is_some()
        || call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return false;
    }
    let Some(path) = call.receiver().and_then(|r| r.as_constant_path_node()) else {
        return false;
    };
    path.name()
        .is_some_and(|n| n.as_slice() == b"Specification")
        && path
            .parent()
            .is_some_and(|p| super::util::is_global_const(&p, &[b"Gem"]))
}

/// The location of the block's Parser `first_argument`, if it has one.
fn first_argument<'pr>(block: &BlockNode<'pr>) -> Option<Location<'pr>> {
    let params = block.parameters()?.as_block_parameters_node()?;
    let mut locs: Vec<Location<'pr>> = vec![];
    if let Some(p) = params.parameters() {
        locs.extend(p.requireds().iter().map(|n| n.location()));
        locs.extend(p.optionals().iter().map(|n| n.location()));
        locs.extend(p.rest().map(|n| n.location()));
        locs.extend(p.posts().iter().map(|n| n.location()));
        locs.extend(p.keywords().iter().map(|n| n.location()));
        locs.extend(p.keyword_rest().map(|n| n.location()));
        locs.extend(p.block().map(|n| n.location()));
    }
    locs.extend(params.locals().iter().map(|n| n.location()));
    locs.into_iter()
        .filter(|l| l.start() < l.end())
        .min_by_key(|l| l.start())
}

impl Walker<'_, '_> {
    fn on_block(&mut self, call: &CallNode<'_>, block: &BlockNode<'_>) {
        match block_kind(block) {
            BlockKind::Numblock if self.cfg.numblock => return,
            BlockKind::Itblock if self.cfg.itblock => return,
            _ => {}
        }
        let src = &self.file.source.raw;
        let Some(arg) = first_argument(block) else {
            let (line, column) = self
                .file
                .source
                .line_index()
                .line_col(call.location().start() as usize);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source' for nil".into(),
            });
            return;
        };
        let param = &src[arg.start() as usize..arg.end() as usize];
        let mut d = Detect {
            src,
            param,
            found: None,
        };
        if let Some(p) = block.parameters() {
            d.visit(&p);
        }
        if let Some(b) = block.body() {
            d.visit(&b);
        }
        let Some((begin, end, attribute)) = d.found else {
            return;
        };
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let msg = format!(
            "Do not set `{}` in gemspec.",
            String::from_utf8_lossy(attribute)
        );
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            msg,
            begin,
            end,
            Some(vec![whole_lines_removal(src, begin, end)]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if gem_specification_new(node)
            && let Some(block) = literal_block(node)
        {
            self.on_block(node, &block);
        }
        ruby_prism::visit_call_node(self, node);
    }
}

/// `descendants.detect { use_deprecated_attributes? }` over a block.
struct Detect<'s> {
    src: &'s [u8],
    param: &'s [u8],
    /// The first match: its range and attribute.
    found: Option<(usize, usize, &'static [u8])>,
}

impl Detect<'_> {
    fn receiver_is_param(&self, recv: Option<Node<'_>>) -> bool {
        recv.is_some_and(|r| {
            let l = r.location();
            &self.src[l.start() as usize..l.end() as usize] == self.param
        })
    }

    /// A Parser `send` named `<attribute>=` on the block variable.
    fn check_setter(&mut self, name: &[u8], recv: Option<Node<'_>>, range: (usize, usize)) {
        let Some(attr) = name.strip_suffix(b"=") else {
            return;
        };
        let Some(attribute) = ATTRIBUTES.iter().find(|a| **a == attr) else {
            return;
        };
        if self.receiver_is_param(recv) {
            self.found = Some((range.0, range.1, attribute));
        }
    }
}

impl<'pr> Visit<'pr> for Detect<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if !node.is_safe_navigation() {
            self.check_setter(node.name().as_slice(), node.receiver(), send_range(node));
            if self.found.is_some() {
                return;
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if !node.is_safe_navigation() {
            let l = node.location();
            self.check_setter(
                node.name().as_slice(),
                Some(node.receiver()),
                (l.start() as usize, l.end() as usize),
            );
            if self.found.is_some() {
                return;
            }
        }
        ruby_prism::visit_call_target_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if !node.is_safe_navigation()
            && node.read_name().as_slice() == b"test_files"
            && self.receiver_is_param(node.receiver())
        {
            let l = node.location();
            self.found = Some((l.start() as usize, l.end() as usize, ATTRIBUTES[0]));
            return;
        }
        ruby_prism::visit_call_operator_write_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        // Parser's `(if cond else_body body)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}
