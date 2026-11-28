//! `Layout/SpaceInsideArrayLiteralBrackets` (rubocop 1.92.3).
//!
//! Upstream's `on_array`/`on_array_pattern` over Prism's nodes, on the
//! token stream, with the shared [`super::mixins::surrounding_space`] port
//! (`SurroundingSpace` and `SpaceCorrector`).
//!
//! The Parser nodes upstream sees, in Prism:
//!
//! - `array` with `square_brackets?`: an `ArrayNode` opened by `[` (not
//!   `%w[`, not an implicit array such as `a = 1, 2`);
//! - `array_pattern`: an `ArrayPatternNode` whose `rest` is not an
//!   `ImplicitRestNode` (a trailing comma, `in [a,]`, makes Parser's
//!   `array_pattern_with_tail`, which upstream does not check);
//! - `const_pattern`: an `ArrayPatternNode`, `FindPatternNode` or
//!   `HashPatternNode` with a `constant`. `Foo[a]` is a `const_pattern`
//!   holding an `array_pattern`, which is checked as the `const_pattern`
//!   (`find_node_with_brackets`), as is every array or array pattern with a
//!   `const_pattern` ancestor (the nearest one): its tokens are the whole
//!   `const_pattern`'s, its `children.first` is the constant, and arrays
//!   resolving to one `const_pattern` share its `ignore_node` state.
//!
//! Quirks kept: the first offense of a node carries the node's whole
//! correction and later ones none (`ignore_node`), so they are
//! uncorrectable; a bracket-less array pattern (`in a, [ b ]`) is checked
//! with the first `[` and last `]` among its tokens.

use super::FileContext;
use super::mixins::surrounding_space::{self as ss, NO_SPACE_COMMAND, Side, SurroundingSpace};
use crate::config::{Config, CopConfig};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::tokens::{Token, Tokens};
use ruby_prism::{ArrayNode, ArrayPatternNode, FindPatternNode, HashPatternNode, Visit};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideArrayLiteralBrackets),
    status: super::Status::Verified,
    notes: "Shares `SurroundingSpace`/`SpaceCorrector` (`src/cops/mixins/surrounding_space.rs`). \
            Native autocorrect off: difftest `-a`/`-A` is clean except rubocop-md Markdown files \
            (rails src), where no native correction is applied yet (runner gap, any cop).",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideArrayLiteralBrackets";
const MSG: &str = "%<command>s space inside array brackets.";
const EMPTY_MSG: &str = "%<command>s space inside empty array brackets.";

/// The native-cop hook.
pub struct SpaceInsideArrayLiteralBrackets;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    NoSpace,
    Space,
    Compact,
}

#[derive(Debug, Clone)]
pub struct Cfg {
    style: Style,
    /// `cop_config['EnforcedStyleForEmptyBrackets']` (compared with
    /// `'space'`/`'no_space'`; anything else reports nothing).
    empty_config: Option<String>,
    /// `closing_bracket_on_new_line_enforced?`.
    closing_on_new_line: bool,
}

impl super::NativeCop for SpaceInsideArrayLiteralBrackets {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises on anything else.
        let style = match cop_config.str("EnforcedStyle") {
            Some("no_space") => Style::NoSpace,
            Some("space") => Style::Space,
            Some("compact") => Style::Compact,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let brace_layout = "Layout/MultilineArrayBraceLayout";
        let closing_on_new_line = config.cop_enabled_in_config(brace_layout)
            && config.for_cop_owned(brace_layout).str("EnforcedStyle") == Some("new_line");
        Ok(Box::new(Cfg {
            style,
            empty_config: cop_config
                .str("EnforcedStyleForEmptyBrackets")
                .map(str::to_string),
            closing_on_new_line,
        }))
    }

    /// `false` until native corrections work on rubocop-md Markdown files
    /// (see `notes`); every other file gives 0 diffs with `-a` and `-A`.
    fn native_autocorrect(&self) -> bool {
        false
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let ctx = Ctx {
            file,
            cfg: self,
            tokens: file.tokens(),
        };
        let mut v = Checker {
            ctx: &ctx,
            ss: SurroundingSpace::new(file, COP_NAME, Severity::Convention),
            const_patterns: vec![],
        };
        v.visit(&file.parse.node());
        v.ss.offenses
    }
}

/// The node upstream's callback works on (after `find_node_with_brackets`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NodeInfo {
    begin: usize,
    end: usize,
    /// `node.array_type?`.
    array: bool,
    /// Where `node.children.first` begins.
    first_child: Option<usize>,
}

impl NodeInfo {
    fn key(&self) -> (usize, usize) {
        (self.begin, self.end)
    }
}

struct Ctx<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    tokens: &'a Tokens<'c>,
}

/// `array_brackets(node)`: the node's tokens and the indices of its first
/// left and last right bracket.
struct Brackets<'t> {
    tokens: Vec<&'t Token>,
    left: usize,
    right: usize,
}

impl<'t> Brackets<'t> {
    fn left(&self) -> &'t Token {
        self.tokens[self.left]
    }

    fn right(&self) -> &'t Token {
        self.tokens[self.right]
    }

    /// `tokens[i]` with Ruby's negative indices.
    fn at(&self, i: isize) -> Option<&'t Token> {
        let i = if i < 0 {
            self.tokens.len() as isize + i
        } else {
            i
        };
        usize::try_from(i)
            .ok()
            .and_then(|i| self.tokens.get(i).copied())
    }

    /// `multi_dimensional_array?(tokens, token, side:)` for the left
    /// (`left_side`) or right bracket: the nearest token inside it, past
    /// newlines, is a bracket of the same side.
    fn multi_dimensional(&self, left_side: bool) -> bool {
        let (step, start) = if left_side {
            (1, self.left)
        } else {
            (-1, self.right)
        };
        let mut i = start as isize + step;
        while let Some(t) = self.at(i) {
            if !t.new_line() {
                return if left_side {
                    t.left_bracket()
                } else {
                    t.right_bracket()
                };
            }
            i += step;
        }
        // Upstream raises (`nil.new_line?`); a bracket pair always stops
        // the walk first.
        false
    }
}

impl<'a, 'c> Ctx<'a, 'c> {
    fn src(&self) -> &'a [u8] {
        &self.file.source.raw
    }

    fn array_brackets(&self, node: &NodeInfo) -> Option<Brackets<'a>> {
        let tokens: Vec<&Token> = self.tokens.within(node.begin, node.end).collect();
        let left = tokens.iter().position(|t| t.left_bracket())?;
        let right = tokens.iter().rposition(|t| t.right_bracket())?;
        Some(Brackets {
            tokens,
            left,
            right,
        })
    }

    fn line(&self, byte: usize) -> usize {
        self.file.source.line_index().line_of(byte)
    }

    /// `end_has_own_line?(token)`: only whitespace precedes it on its line.
    fn end_has_own_line(&self, token: &Token) -> bool {
        super::util::begins_its_line(self.file.source, token.begin)
    }

    /// `closing_bracket_kept_apart?(node, tokens, left, right)`.
    fn closing_bracket_kept_apart(&self, node: &NodeInfo, b: &Brackets<'_>) -> bool {
        if !self.end_has_own_line(b.right()) {
            return false;
        }
        if node.array && self.cfg.closing_on_new_line {
            return true;
        }
        if b.multi_dimensional(true) {
            return false;
        }
        // `!same_line?(left, node.children.first)`.
        node.first_child
            .is_none_or(|c| self.line(c) != self.line(b.left().begin))
    }

    /// `autocorrect(corrector, node)`.
    fn autocorrect(
        &self,
        corrector: &mut Corrector,
        node: &NodeInfo,
    ) -> Result<(), CorrectorError> {
        let Some(b) = self.array_brackets(node) else {
            return Ok(());
        };
        let (left, right) = (b.left(), b.right());
        let src = self.src();
        if ss::empty_brackets(&b.tokens, left, right) {
            ss::empty_corrections(
                src,
                corrector,
                self.cfg.empty_config.as_deref(),
                left,
                right,
            )
        } else {
            match self.cfg.style {
                Style::NoSpace => ss::remove_space(src, corrector, left, right),
                Style::Space => ss::add_space(src, corrector, left, right),
                Style::Compact => self.compact_corrections(corrector, node, &b),
            }
        }
    }

    /// `compact_corrections(corrector, node, tokens, left, right)`.
    fn compact_corrections(
        &self,
        corrector: &mut Corrector,
        node: &NodeInfo,
        b: &Brackets<'_>,
    ) -> Result<(), CorrectorError> {
        let src = self.src();
        let (left, right) = (b.left(), b.right());
        if b.multi_dimensional(true) {
            let (s, e) = ss::side_space_range(src, left.begin, left.end, Side::Right, true);
            corrector.remove(s, e)?;
        } else if !ss::space_after(src, left) {
            corrector.insert_after(left.begin, left.end, " ")?;
        }
        if self.closing_bracket_kept_apart(node, b) {
            return Ok(());
        }
        if b.multi_dimensional(false) {
            let (s, e) = ss::side_space_range(src, right.begin, right.end, Side::Left, true);
            corrector.remove(s, e)?;
        } else if !ss::space_before(src, right) {
            corrector.insert_before(right.begin, right.end, " ")?;
        }
        Ok(())
    }
}

struct Checker<'x, 'a, 'c> {
    ctx: &'x Ctx<'a, 'c>,
    ss: SurroundingSpace<'a, 'c, (usize, usize)>,
    /// The `const_pattern`s enclosing the visit, innermost last.
    const_patterns: Vec<NodeInfo>,
}

impl Checker<'_, '_, '_> {
    /// `on_array`/`on_array_pattern`, with `node` the array itself; the
    /// `square_brackets?` check is the caller's.
    fn on_array(&mut self, own: NodeInfo) {
        // `find_node_with_brackets`.
        let node = self.const_patterns.last().copied().unwrap_or(own);
        // A clobbering correction raises out of `add_offense` upstream and
        // ends the callback; none of this cop's corrections can clobber.
        let _ = self.check(node);
    }

    fn check(&mut self, node: NodeInfo) -> Result<(), CorrectorError> {
        let ctx = self.ctx;
        let Some(b) = ctx.array_brackets(&node) else {
            return Ok(());
        };
        let (left, right) = (b.left(), b.right());
        let autocorrect = |c: &mut Corrector| ctx.autocorrect(c, &node);
        let key = node.key();
        if ss::empty_brackets(&b.tokens, left, right) {
            return self.ss.empty_offenses(
                left,
                right,
                EMPTY_MSG,
                ctx.cfg.empty_config.as_deref(),
                &autocorrect,
            );
        }
        let next = b.tokens[b.left + 1];
        // `next_to_newline?(tokens, left)`.
        let start_ok = ctx.line(next.begin) != ctx.line(left.begin);
        let end_ok = if ctx.line(node.begin) == ctx.line(node.end) {
            false
        } else {
            ctx.end_has_own_line(right)
        };
        match ctx.cfg.style {
            Style::NoSpace => {
                // `next_to_comment?(tokens, left)`.
                let start_ok = next.comment();
                self.ss.no_space_offenses(
                    key,
                    Some(left),
                    Some(right),
                    MSG,
                    start_ok,
                    end_ok,
                    &autocorrect,
                )
            }
            Style::Space => self.ss.space_offenses(
                key,
                Some(left),
                Some(right),
                MSG,
                start_ok,
                end_ok,
                &autocorrect,
            ),
            Style::Compact => self.compact_offenses(&node, &b, start_ok, end_ok, &autocorrect),
        }
    }

    /// `compact_offenses(node, tokens, left, right, start_ok, end_ok)`.
    fn compact_offenses(
        &mut self,
        node: &NodeInfo,
        b: &Brackets<'_>,
        start_ok: bool,
        end_ok: bool,
        autocorrect: ss::Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        let src = self.ss.src();
        let key = node.key();
        let (left, right) = (b.left(), b.right());
        // `qualifies_for_compact?(tokens, left, side: :left)`.
        if b.multi_dimensional(true) {
            if ss::space_after(src, left) {
                self.ss.space_offense(
                    key,
                    left,
                    Side::Right,
                    MSG,
                    NO_SPACE_COMMAND,
                    autocorrect,
                )?;
            }
        } else {
            self.ss
                .space_offenses(key, Some(left), None, MSG, start_ok, true, autocorrect)?;
        }
        if self.ctx.closing_bracket_kept_apart(node, b) {
            return Ok(());
        }
        if b.multi_dimensional(false) {
            if ss::space_before(src, right) {
                self.ss.space_offense(
                    key,
                    right,
                    Side::Left,
                    MSG,
                    NO_SPACE_COMMAND,
                    autocorrect,
                )?;
            }
        } else {
            self.ss
                .space_offenses(key, None, Some(right), MSG, true, end_ok, autocorrect)?;
        }
        Ok(())
    }
}

fn info(loc: &ruby_prism::Location<'_>, array: bool, first_child: Option<usize>) -> NodeInfo {
    NodeInfo {
        begin: loc.start() as usize,
        end: loc.end() as usize,
        array,
        first_child,
    }
}

fn const_pattern(loc: &ruby_prism::Location<'_>, constant: &ruby_prism::Node<'_>) -> NodeInfo {
    info(loc, false, Some(constant.location().start() as usize))
}

impl<'pr> Visit<'pr> for Checker<'_, '_, '_> {
    fn visit_array_node(&mut self, node: &ArrayNode<'pr>) {
        // `square_brackets?`.
        if node.opening_loc().is_some_and(|o| o.as_slice() == b"[") {
            let first = node.elements().iter().next();
            self.on_array(info(
                &node.location(),
                true,
                first.map(|e| e.location().start() as usize),
            ));
        }
        ruby_prism::visit_array_node(self, node);
    }

    fn visit_array_pattern_node(&mut self, node: &ArrayPatternNode<'pr>) {
        let loc = node.location();
        // `array_pattern_with_tail` when the rest is implicit.
        let rest = node.rest().filter(|r| r.as_implicit_rest_node().is_none());
        let checked = node.rest().is_none() || rest.is_some();
        if let Some(constant) = node.constant() {
            let cp = const_pattern(&loc, &constant);
            self.const_patterns.push(cp);
            if checked {
                self.on_array(cp);
            }
            ruby_prism::visit_array_pattern_node(self, node);
            self.const_patterns.pop();
            return;
        }
        if checked {
            let first = node
                .requireds()
                .iter()
                .next()
                .or(rest)
                .or_else(|| node.posts().iter().next());
            self.on_array(info(
                &loc,
                false,
                first.map(|e| e.location().start() as usize),
            ));
        }
        ruby_prism::visit_array_pattern_node(self, node);
    }

    fn visit_find_pattern_node(&mut self, node: &FindPatternNode<'pr>) {
        let Some(constant) = node.constant() else {
            return ruby_prism::visit_find_pattern_node(self, node);
        };
        self.const_patterns
            .push(const_pattern(&node.location(), &constant));
        ruby_prism::visit_find_pattern_node(self, node);
        self.const_patterns.pop();
    }

    fn visit_hash_pattern_node(&mut self, node: &HashPatternNode<'pr>) {
        let Some(constant) = node.constant() else {
            return ruby_prism::visit_hash_pattern_node(self, node);
        };
        self.const_patterns
            .push(const_pattern(&node.location(), &constant));
        ruby_prism::visit_hash_pattern_node(self, node);
        self.const_patterns.pop();
    }
}
