//! `Layout/SpaceAroundBlockParameters` (rubocop 1.92.3).
//!
//! Upstream's `on_block` (no `numblock`/`itblock`) over Prism's `BlockNode`
//! and `LambdaNode` with a `BlockParametersNode` that has both delimiters
//! (`|...|`, or a lambda's `(...)`) and at least one parameter in Parser's
//! sense. Parser's `args` children are, in source order: required (`arg`, or
//! `mlhs` for every `MultiTargetNode`: RuboCop emits no `procarg0`),
//! optional, rest, post, keyword, keyword rest, block parameters, then the
//! block locals (`shadowarg`). A trailing comma's `ImplicitRestNode` is no
//! child.
//!
//! The body's position is Parser's: the first statement, or for a `do` body
//! that is only `rescue`/`ensure` the first of those keywords.
//!
//! Upstream's quirks are kept: the space checks inside the pipes take
//! whatever lies between a pipe and the first/last parameter (a block
//! local's `;` in `|;a|` is "space before first"), the trailing-comma search
//! looks for the first `,` after the last parameter, and a second offense at
//! the same range is dropped (in the `space` style, "Extra space before
//! first" wins over the per-parameter "Extra space before", and
//! "Space after last ... missing" is dropped for a single `|a|`).

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{BlockParametersNode, Node, Visit};
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceAroundBlockParameters),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus (7 groups), 5 repos src+default, both styles x SpaceInsideParens on/off (rails, mastodon), CRLF/BOM/tabs/multibyte/heredoc/__END__ edge files; autocorrect -a/-A 0 diffs (rubocop specs, sinatra, rubocop-rspec)",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceAroundBlockParameters";

/// The native-cop hook.
pub struct SpaceAroundBlockParameters;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    NoSpace,
    Space,
}

#[derive(Debug, Clone)]
struct Cfg {
    style: Style,
    /// `config.cop_enabled?('Layout/SpaceInsideParens')`.
    space_inside_parens: bool,
}

impl super::NativeCop for SpaceAroundBlockParameters {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: an unsupported style raises
        // (lazily, upstream); the bridge reproduces that.
        let raw = cop_config
            .str("EnforcedStyleInsidePipes")
            .ok_or("EnforcedStyleInsidePipes is not a string")?;
        let supported = cop_config.strings("SupportedStylesInsidePipes");
        if !supported.iter().any(|s| s == raw) {
            return Err(format!("unsupported EnforcedStyleInsidePipes {raw}"));
        }
        let style = match raw {
            "no_space" => Style::NoSpace,
            "space" => Style::Space,
            other => return Err(format!("unknown EnforcedStyleInsidePipes {other}")),
        };
        Ok(Box::new(Cfg {
            style,
            space_inside_parens: config.cop_enabled_in_config("Layout/SpaceInsideParens"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

#[derive(Debug, Clone, Copy)]
struct Rng {
    begin: usize,
    end: usize,
}

fn rng(loc: &ruby_prism::Location<'_>) -> Rng {
    Rng {
        begin: loc.start() as usize,
        end: loc.end() as usize,
    }
}

/// One Parser `args` child: its range, and its own children when it is an
/// `mlhs`.
struct Arg<'pr> {
    range: Rng,
    mlhs: Option<ruby_prism::MultiTargetNode<'pr>>,
}

fn arg_of<'pr>(node: Node<'pr>) -> Option<Arg<'pr>> {
    if node.as_implicit_rest_node().is_some() {
        return None;
    }
    Some(Arg {
        range: rng(&node.location()),
        mlhs: node.as_multi_target_node(),
    })
}

/// Parser's `args` children of block parameters, in order.
fn parser_args<'pr>(params: &BlockParametersNode<'pr>) -> Vec<Arg<'pr>> {
    let mut out = vec![];
    if let Some(p) = params.parameters() {
        out.extend(p.requireds().iter().filter_map(arg_of));
        out.extend(p.optionals().iter().filter_map(arg_of));
        out.extend(p.rest().and_then(arg_of));
        out.extend(p.posts().iter().filter_map(arg_of));
        out.extend(p.keywords().iter().filter_map(arg_of));
        out.extend(p.keyword_rest().and_then(arg_of));
        out.extend(p.block().and_then(arg_of));
    }
    out.extend(params.locals().iter().filter_map(arg_of));
    out
}

/// The children of an `mlhs`.
fn mlhs_children<'pr>(m: &ruby_prism::MultiTargetNode<'pr>) -> Vec<Arg<'pr>> {
    let mut out: Vec<Arg<'pr>> = m.lefts().iter().filter_map(arg_of).collect();
    out.extend(m.rest().and_then(arg_of));
    out.extend(m.rights().iter().filter_map(arg_of));
    out
}

/// Parser's `block.body.source_range.begin_pos`.
fn body_begin(body: &Node<'_>) -> usize {
    if let Some(s) = body.as_statements_node() {
        if let Some(first) = s.body().iter().next() {
            return first.location().start() as usize;
        }
    } else if let Some(b) = body.as_begin_node()
        && b.begin_keyword_loc().is_none()
    {
        if let Some(first) = b.statements().and_then(|s| s.body().iter().next()) {
            return first.location().start() as usize;
        }
        if let Some(r) = b.rescue_clause() {
            return r.keyword_loc().start() as usize;
        }
        if let Some(e) = b.else_clause() {
            return e.else_keyword_loc().start() as usize;
        }
        if let Some(e) = b.ensure_clause() {
            return e.ensure_keyword_loc().start() as usize;
        }
    }
    body.location().start() as usize
}

impl Checker<'_, '_> {
    fn on_block(&mut self, params: Option<Node<'_>>, body: Option<Node<'_>>) {
        let Some(params) = params.and_then(|p| p.as_block_parameters_node()) else {
            return;
        };
        let (Some(open), Some(close)) = (params.opening_loc(), params.closing_loc()) else {
            return;
        };
        let args = parser_args(&params);
        if args.is_empty() {
            return;
        }
        let open = rng(&open);
        let close = rng(&close);
        let whole = rng(&params.location());

        let checked_by_parens =
            self.file.source.raw[open.begin] == b'(' && self.cfg.space_inside_parens;
        if !checked_by_parens {
            self.check_inside_pipes(&args, open, close, whole);
        }
        if let Some(body) = body {
            // check_after_closing_pipe
            self.check_space(
                close.end,
                body_begin(&body),
                close,
                "after closing `|`",
                None,
            );
        }
        for a in &args {
            self.check_arg(a);
        }
    }

    fn check_inside_pipes(&mut self, args: &[Arg<'_>], open: Rng, close: Rng, whole: Rng) {
        let first = args[0].range;
        let last = args[args.len() - 1].range;
        let last_end = self.last_end_pos_inside_pipes(whole, last);
        match self.cfg.style {
            Style::NoSpace => {
                self.check_no_space(open.end, first.begin, "Space before first");
                self.check_no_space(last_end, close.begin, "Space after last");
            }
            Style::Space => {
                self.check_space(
                    open.end,
                    first.begin,
                    first,
                    "before first block parameter",
                    Some(first),
                );
                self.check_no_space(
                    open.end,
                    first.begin.wrapping_sub(1),
                    "Extra space before first",
                );
                self.check_space(
                    last_end,
                    close.begin,
                    last,
                    "after last block parameter",
                    None,
                );
                self.check_no_space(last_end + 1, close.begin, "Extra space after last");
            }
        }
    }

    /// `last_end_pos_inside_pipes`: just past the first `,` after the last
    /// parameter (up to the closing delimiter), else the parameter's end.
    fn last_end_pos_inside_pipes(&self, whole: Rng, last: Rng) -> usize {
        let raw = &self.file.source.raw;
        match raw[last.end..whole.end].iter().position(|&b| b == b',') {
            Some(i) => last.end + i + 1,
            None => last.end,
        }
    }

    fn check_arg(&mut self, arg: &Arg<'_>) {
        if let Some(m) = &arg.mlhs {
            for a in mlhs_children(m) {
                self.check_arg(&a);
            }
        }
        let expr = arg.range;
        // range_with_surrounding_space(expr, side: :left): spaces and tabs,
        // then newlines.
        let raw = &self.file.source.raw;
        let mut pos = expr.begin;
        while pos > 0 && matches!(raw[pos - 1], b' ' | b'\t') {
            pos -= 1;
        }
        while pos > 0 && raw[pos - 1] == b'\n' {
            pos -= 1;
        }
        self.check_no_space(pos, expr.begin.wrapping_sub(1), "Extra space before");
    }

    fn check_space(
        &mut self,
        space_begin: usize,
        space_end: usize,
        range: Rng,
        msg: &str,
        node: Option<Rng>,
    ) {
        if space_begin != space_end {
            return;
        }
        let target = node.unwrap_or(range);
        let mut c = Corrector::new(self.file.source.raw.len());
        let _ = match node {
            Some(n) => c.insert_before(n.begin, n.end, " "),
            None => c.insert_after(space_begin, space_begin, " "),
        };
        self.add(target, format!("Space {msg} missing."), c);
    }

    fn check_no_space(&mut self, space_begin: usize, space_end: usize, msg: &str) {
        // `space_end` may be `begin_pos - 1` of a parameter at offset 0,
        // which cannot happen inside delimiters; wrapping keeps it huge.
        if space_begin >= space_end || space_end > self.file.source.raw.len() {
            return;
        }
        if self.file.source.raw[space_begin..space_end].contains(&b'\n') {
            return;
        }
        let mut c = Corrector::new(self.file.source.raw.len());
        let _ = c.remove(space_begin, space_end);
        self.add(
            Rng {
                begin: space_begin,
                end: space_end,
            },
            format!("{msg} block parameter detected."),
            c,
        );
    }

    fn add(&mut self, r: Rng, message: String, corrector: Corrector) {
        if !self.seen.insert((r.begin, r.end)) {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: r.begin,
            end: r.end,
            correctable: true,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.on_block(node.parameters(), node.body());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.on_block(node.parameters(), node.body());
        ruby_prism::visit_lambda_node(self, node);
    }
}
