//! `Style/KeywordParametersOrder`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags each `kwoptarg` followed (among its
//! `args` siblings) by a `kwarg`, and corrects only the first `kwoptarg` of
//! the list: it inserts every `kwarg` after it in front of it, removes those
//! `kwarg`s, and for a `def` without parentheses whose last parameter is a
//! `kwarg` inserts a newline after the last `kwoptarg`.
//!
//! Parser shapes this relies on:
//!
//! * `kwoptarg`/`kwarg` are Prism's `OptionalKeywordParameterNode` /
//!   `RequiredKeywordParameterNode`, which only occur in a
//!   `ParametersNode`'s `keywords` (in source order, as Parser's `args`
//!   children). Their ranges match Parser's expressions.
//! * The defining node (`each_ancestor(:any_def, :block).first`) is the
//!   owner of the parameter list: a `DefNode`, a `BlockNode` or a
//!   `LambdaNode` (a Parser `block`). Its `arguments_range` runs from the
//!   first to the last `args` child, block-local variables (`shadowarg`)
//!   included.
//! * `node.parent.find(&:kwoptarg_type?) == node` is Parser's structural
//!   `==`: a later `kwoptarg` equal to the first (same `_`-prefixed name and
//!   equal default, which Ruby allows) gets a correction too, so
//!   `def m(_a: 1, _a: 1, b:)` becomes `def m(b:, _a: 1, b:, _a: 1)` as
//!   upstream's does.
//! * `processed_source.contains_comment?` is line based: any comment
//!   starting on a line of the range.
//! * `RangeHelp` positions run on `buffer.source`, where `\r\n` is `\n`: on
//!   the raw bytes a CRLF is one newline.

use super::util::{ParserEq, offense};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, ParametersNode, Visit};

pub const COP_NAME: &str = "Style/KeywordParametersOrder";

const MSG: &str = "Place optional keyword parameters at the end of the parameters list.";

pub const COP: super::Cop = super::Cop {
    native: Some(&KeywordParametersOrder),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A: spec corpus, 5 repos own + default config, \
            TargetRubyVersion 2.7/3.2/3.4, Severity, AutoCorrect: false, edge cases \
            (CRLF, BOM, Latin-1, `__END__`, heredoc/multibyte defaults, lambdas, \
            block locals, `_`-duplicated kwoptargs, comments, no-paren defs)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct KeywordParametersOrder;

struct Configured;

impl super::NativeCop for KeywordParametersOrder {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let comment_lines: std::collections::HashSet<usize> = file
            .parse
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        let enc = file.source.encoding();
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let mut w = Walker {
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_encoded_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            comment_lines,
            out: vec![],
        };
        w.visit(&file.parse.node());
        w.out
    }
}

/// What the defining node is, for `append_newline_to_last_kwoptarg`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    /// A `def` with (`true`) or without parenthesized parameters.
    Def(bool),
    /// A block or lambda (Parser `block`).
    Block,
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    eq: ParserEq<'a>,
    comment_lines: std::collections::HashSet<usize>,
    out: Vec<Offense>,
}

/// A keyword parameter: `(is_optional, node)`.
type Kw<'pr> = (bool, Node<'pr>);

impl Walker<'_, '_> {
    fn check(
        &mut self,
        params: &ParametersNode<'_>,
        locals: &[(usize, usize, bool)],
        owner: Owner,
    ) {
        let keywords: Vec<Kw<'_>> = params
            .keywords()
            .iter()
            .map(|k| (k.as_optional_keyword_parameter_node().is_some(), k))
            .collect();
        if !keywords.iter().any(|(opt, _)| *opt) {
            return;
        }
        // The `args` children's ranges, and whether each is a `kwarg`.
        let mut children: Vec<(usize, usize, bool)> = vec![];
        let mut add = |n: &Node<'_>| {
            let l = n.location();
            children.push((
                l.start() as usize,
                l.end() as usize,
                n.as_required_keyword_parameter_node().is_some(),
            ));
        };
        params.requireds().iter().for_each(|n| add(&n));
        params.optionals().iter().for_each(|n| add(&n));
        params.rest().iter().for_each(&mut add);
        params.posts().iter().for_each(|n| add(&n));
        params.keywords().iter().for_each(|n| add(&n));
        params.keyword_rest().iter().for_each(&mut add);
        params.block().iter().for_each(&mut add);
        children.extend(locals.iter().copied());
        let start = children.iter().map(|c| c.0).min().unwrap_or(0);
        let end = children.iter().map(|c| c.1).max().unwrap_or(0);
        let last_is_kwarg = children.iter().max_by_key(|c| c.1).is_some_and(|c| c.2);

        let src = self.file.source;
        let raw: &[u8] = &src.raw;
        let index = src.line_index();
        let has_comment =
            (index.line_of(start)..=index.line_of(end)).any(|l| self.comment_lines.contains(&l));
        let first_sexp = keywords
            .iter()
            .find(|(opt, _)| *opt)
            .map(|(_, n)| kwoptarg_sexp(&self.eq, n));
        let last_kwoptarg = keywords.iter().rev().find(|(opt, _)| *opt).map(|(_, n)| n);

        for (i, (opt, node)) in keywords.iter().enumerate() {
            if !opt {
                continue;
            }
            let kwargs: Vec<&Node<'_>> = keywords[i + 1..]
                .iter()
                .filter(|(o, _)| !o)
                .map(|(_, n)| n)
                .collect();
            if kwargs.is_empty() {
                continue;
            }
            let loc = node.location();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            let mut o = offense(COP_NAME, Severity::Convention, MSG.to_string(), b, e, None);
            let corrects =
                !has_comment && first_sexp.as_deref() == Some(&kwoptarg_sexp(&self.eq, node));
            if corrects {
                let mut c = Corrector::new(raw.len());
                let ok = (|| {
                    let moved: Vec<String> = kwargs
                        .iter()
                        .map(|k| {
                            let l = k.location();
                            src.text(l.start() as usize, l.end() as usize).into_owned()
                        })
                        .collect();
                    c.insert_before(b, e, format!("{}, ", moved.join(", ")))?;
                    // Only a `def` without parentheses whose last parameter
                    // is a `kwarg` gets the newline back.
                    let newline = owner == Owner::Def(false) && last_is_kwarg;
                    if let Some(last) = last_kwoptarg.filter(|_| newline) {
                        let l = last.location();
                        c.insert_after(l.start() as usize, l.end() as usize, "\n")?;
                    }
                    for k in &kwargs {
                        let l = k.location();
                        let (rb, re) = removal_range(raw, l.start() as usize, l.end() as usize);
                        c.remove(rb, re)?;
                    }
                    Ok::<(), crate::corrector::CorrectorError>(())
                })()
                .is_ok();
                if ok && !c.is_empty() {
                    o.correctable = true;
                    o.corrector = Some(c);
                }
            }
            self.out.push(o);
        }
    }
}

/// Parser's `(kwoptarg :name default)` for structural `==`.
fn kwoptarg_sexp(eq: &ParserEq<'_>, node: &Node<'_>) -> Vec<u8> {
    let n = node.as_optional_keyword_parameter_node().expect("kwoptarg");
    let mut out = n.name().as_slice().to_vec();
    out.push(b' ');
    out.extend(eq.sexp(&n.value()));
    out
}

/// `range_with_surrounding_comma(range_with_surrounding_space(
/// range_with_surrounding_space(kwarg, side: :left, whitespace: true),
/// side: :right), :left)`.
fn removal_range(raw: &[u8], mut b: usize, mut e: usize) -> (usize, usize) {
    // Left: `[ \t]*`, `\n*`, then `\s*`: all of `\s` (a CRLF's `\r` is `\s`).
    while b > 0 && super::util::is_space(raw[b - 1]) {
        b -= 1;
    }
    // Right: `[ \t]*`, then newlines (a CRLF is one in Parser's buffer).
    while e < raw.len() && matches!(raw[e], b' ' | b'\t') {
        e += 1;
    }
    loop {
        if raw.get(e) == Some(&b'\n') {
            e += 1;
        } else if raw.get(e) == Some(&b'\r') && raw.get(e + 1) == Some(&b'\n') {
            e += 2;
        } else {
            break;
        }
    }
    // Left commas.
    while b > 0 && raw[b - 1] == b',' {
        b -= 1;
    }
    (b, e)
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if let Some(params) = node.parameters() {
            self.check(&params, &[], Owner::Def(node.rparen_loc().is_some()));
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.block_params(node.parameters());
        ruby_prism::visit_block_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.block_params(node.parameters());
        ruby_prism::visit_lambda_node(self, node);
    }
}

impl Walker<'_, '_> {
    fn block_params(&mut self, params: Option<Node<'_>>) {
        let Some(bp) = params.and_then(|p| p.as_block_parameters_node()) else {
            return;
        };
        if let Some(ps) = bp.parameters() {
            let locals: Vec<(usize, usize, bool)> = bp
                .locals()
                .iter()
                .map(|n| {
                    (
                        n.location().start() as usize,
                        n.location().end() as usize,
                        false,
                    )
                })
                .collect();
            self.check(&ps, &locals, Owner::Block);
        }
    }
}
