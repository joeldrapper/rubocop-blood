//! `Gemspec/RequireMFA`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works in `on_block`, i.e. on every Parser
//! `block` (not `numblock`/`itblock`), whether or not it is the gemspec
//! block itself. For each block `B`:
//!
//! * `gem_specification(B)` searches `B` and its descendants for a
//!   `Gem::Specification.new do |var|` block (the `GemspecHelp` mixin,
//!   [`gem_specifications`]). Each match runs the body again, but with the
//!   same offense ranges, so only the first one (in pre-order) counts: its
//!   block variable is the one the inserted directive names. So a block
//!   that merely *contains* a gemspec block (`Dir.chdir(x) do ... end`)
//!   gets an offense of its own on its whole range, and a correction
//!   before its own `end`.
//! * `metadata(B)` is the first Parser `send` in `B` (pre-order, self
//!   included) that is `(send _ :metadata= $_)` (any receiver, one
//!   argument) or `(send (send _ :metadata) :[]= {(str
//!   "rubygems_mfa_required") (sym :rubygems_mfa_required)} $_)`, capturing
//!   the value.
//! * The MFA value is that capture when it is a `str`, else the value of
//!   the first `(pair {(str "rubygems_mfa_required") (sym ...)} $_)` in it.
//!   A value other than `(str "true")` gets an offense on it, corrected by
//!   replacing it with `'true'` (`spec.metadata = 'x'` too). With no MFA
//!   value, `B` gets the offense. The correction: a `hash` capture gets
//!   `,\n'rubygems_mfa_required' => 'true'` after its last pair, or the
//!   pair before its `}` when it has none (a brace-less hash with only
//!   `**x` has no `}`: upstream raises `TypeError`, reproduced as a cop
//!   error); another capture is left alone (`spec.metadata = M.new`, or
//!   `spec.metadata['rubygems_mfa_required'] = true`, which flags `B`); no
//!   capture inserts `\n<var>.metadata['rubygems_mfa_required'] = 'true'`
//!   after the last `metadata_assignment` in `B` (the last `(send _
//!   :metadata= _)` or `(send (send _ :metadata) :[]= {str sym} _)` in
//!   pre-order: the search yields every node with such a descendant, and
//!   the last of those is the last match itself), or
//!   `<var>.metadata['rubygems_mfa_required'] = 'true'\n` before `B`'s
//!   `end`/`}`.
//!
//! Parser shapes over Prism:
//!
//! * `block`: a `CallNode`, `SuperNode` or `ForwardingSuperNode` with a
//!   `BlockNode`, or a `LambdaNode`, unless its parameters are numbered
//!   (`_1`, from target Ruby 2.7; before, Parser reads `_1` as a call) or
//!   `it` (from target Ruby 3.4). Its range is the whole call, its `end`
//!   the block's closing.
//! * `send`: a non-`&.` `CallNode` (Parser arguments include a `&blk`),
//!   and for the `[]=` shape also a multiple-assignment target `a.metadata[k,
//!   v], x = ...` (`IndexTargetNode`, its index arguments only; `[]=` with
//!   one index never has two arguments). Prism wraps `a.metadata = 1, 2` in
//!   an `ArrayNode`, as Parser does. Operator assignments read `metadata` /
//!   `[]`, so they never match. The inner `(send _ :metadata)` is a
//!   non-`&.` `CallNode` without arguments or literal block.
//! * `str`: see [`is_parser_str`] (a multi-line literal or heredoc is a
//!   `dstr`), plus `__FILE__`; `sym`: a `SymbolNode` other than a quoted
//!   one that is empty or spans lines (`dsym`).
//! * `pair`: an `AssocNode`, except a hash pattern's `{k:}` (Parser's
//!   `match_var`). A shorthand `{k:}` value (`ImplicitNode`) is the name
//!   without the `:`.

use super::bundler_gem_comment::gem_declaration::{is_parser_str, utf8_bytes};
use super::gemspec_attribute_assignment::gemspec_help::{self, gem_specifications};
use super::style_percent_literal_delimiters::percent_literal::line_chunks;
use super::util::{BlockKind, block_kind, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{
    CallNode, ForwardingSuperNode, IndexTargetNode, LambdaNode, Node, SuperNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Gemspec/RequireMFA";

const MSG: &str = "`metadata['rubygems_mfa_required']` must be set to `'true'`.";
const KEY: &[u8] = b"rubygems_mfa_required";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireMfa),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A (corpus + spec mini-corpus), fixtures with TargetRubyVersion 2.6/3.4 and Include/Severity overrides for outer blocks, lambdas/super/zsuper/numbered/it blocks, masgn/`.[]=` shapes, dstr/dsym/heredoc keys, shorthand pairs, kwsplat-only hash TypeError, CRLF, iso-8859-1 (non-ASCII block variable), directives",
};

pub struct RequireMfa;

struct Cfg {
    options: gemspec_help::Options,
}

impl super::NativeCop for RequireMfa {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            options: gemspec_help::Options::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: &file.source.raw,
            options: self.options,
            seen: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    options: gemspec_help::Options,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// Whether a block with these parameters is a Parser `block` for the
/// target Ruby.
fn parser_block(kind: BlockKind, options: gemspec_help::Options) -> bool {
    match kind {
        BlockKind::Block => true,
        BlockKind::Numblock => !options.numbered_parameters,
        BlockKind::Itblock => !options.it_parameter,
    }
}

fn params_kind(params: Option<Node<'_>>) -> BlockKind {
    match params {
        Some(p) if p.as_numbered_parameters_node().is_some() => BlockKind::Numblock,
        Some(p) if p.as_it_parameters_node().is_some() => BlockKind::Itblock,
        _ => BlockKind::Block,
    }
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// A Parser `str`: [`is_parser_str`] or `__FILE__`.
fn is_str(node: &Node<'_>) -> bool {
    is_parser_str(node) || node.as_source_file_node().is_some()
}

/// `(str "<value>")` (`__FILE__` is the absolute path, never one of ours).
fn is_str_value(node: &Node<'_>, value: &[u8]) -> bool {
    is_parser_str(node)
        && node
            .as_string_node()
            .is_some_and(|s| s.unescaped() == value)
}

/// A Parser `sym` (not `dsym`).
fn is_sym(src: &[u8], node: &Node<'_>) -> bool {
    let Some(s) = node.as_symbol_node() else {
        return false;
    };
    let Some(open) = s.opening_loc() else {
        return true;
    };
    let open = open.as_slice();
    if open == b":" {
        return true;
    }
    if s.unescaped().is_empty() {
        return false;
    }
    let interpolating = !(open == b":'" || open == b"'" || open.starts_with(b"%s"));
    let c = s.content_loc();
    line_chunks(src, c.start() as usize, c.end() as usize, interpolating).len() == 1
}

/// `(sym :rubygems_mfa_required)`.
fn is_sym_value(src: &[u8], node: &Node<'_>, value: &[u8]) -> bool {
    is_sym(src, node)
        && node
            .as_symbol_node()
            .is_some_and(|s| s.unescaped() == value)
}

fn is_key(src: &[u8], node: &Node<'_>) -> bool {
    is_str_value(node, KEY) || is_sym_value(src, node, KEY)
}

/// A Parser `send` that the `metadata` / `metadata_assignment` patterns
/// can match.
struct MetadataSend<'pr> {
    /// `metadata`'s capture, when it matches.
    capture: Option<Node<'pr>>,
    /// Whether `metadata_assignment` matches.
    assignment: bool,
    begin: usize,
    end: usize,
}

struct MetadataSearch<'s, 'pr> {
    src: &'s [u8],
    out: Vec<MetadataSend<'pr>>,
}

/// `(send _ :metadata)`.
fn is_metadata_read(node: &Node<'_>) -> bool {
    node.as_call_node().is_some_and(|c| {
        c.name().as_slice() == b"metadata"
            && !c.is_safe_navigation()
            && c.arguments().is_none()
            && c.block().is_none()
    })
}

impl<'pr> MetadataSearch<'_, 'pr> {
    /// `(send (send _ :metadata) :[]= key value)`.
    fn index_assign(
        &mut self,
        recv: &Node<'pr>,
        mut args: Vec<Node<'pr>>,
        (begin, end): (usize, usize),
    ) {
        if args.len() != 2 || !is_metadata_read(recv) {
            return;
        }
        let key = &args[0];
        let assignment = is_str(key) || is_sym(self.src, key);
        let capture = if is_key(self.src, key) {
            args.pop()
        } else {
            None
        };
        if assignment || capture.is_some() {
            self.out.push(MetadataSend {
                capture,
                assignment,
                begin,
                end,
            });
        }
    }
}

fn parser_args<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    args
}

impl<'pr> Visit<'pr> for MetadataSearch<'_, 'pr> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if !node.is_safe_navigation() {
            let name = node.name().as_slice();
            if name == b"metadata=" || name == b"[]=" {
                let mut args = parser_args(node.arguments(), node.block());
                let r = send_range(node);
                if name == b"metadata=" {
                    if args.len() == 1 {
                        self.out.push(MetadataSend {
                            capture: args.pop(),
                            assignment: true,
                            begin: r.0,
                            end: r.1,
                        });
                    }
                } else if let Some(recv) = node.receiver() {
                    self.index_assign(&recv, args, r);
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        let recv = node.receiver();
        let r = (range(&recv).0, node.location().end() as usize);
        let args = parser_args(node.arguments(), node.block().map(|b| b.as_node()));
        self.index_assign(&recv, args, r);
        ruby_prism::visit_index_target_node(self, node);
    }
}

/// The MFA value: its range and whether it is `(str "true")`.
struct MfaValue {
    begin: usize,
    end: usize,
    is_true: bool,
}

/// `rubygems_mfa_required(node).first`.
fn mfa_pair(src: &[u8], node: &Node<'_>) -> Option<MfaValue> {
    struct Search<'s> {
        src: &'s [u8],
        found: Option<MfaValue>,
        in_pattern: usize,
    }
    impl<'pr> Visit<'pr> for Search<'_> {
        fn visit_hash_pattern_node(&mut self, node: &ruby_prism::HashPatternNode<'pr>) {
            self.in_pattern += 1;
            ruby_prism::visit_hash_pattern_node(self, node);
            self.in_pattern -= 1;
        }

        fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
            let saved = std::mem::replace(&mut self.in_pattern, 0);
            ruby_prism::visit_hash_node(self, node);
            self.in_pattern = saved;
        }

        fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
            let saved = std::mem::replace(&mut self.in_pattern, 0);
            ruby_prism::visit_keyword_hash_node(self, node);
            self.in_pattern = saved;
        }

        fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
            if self.found.is_some() {
                return;
            }
            let value = node.value();
            let implicit = value.as_implicit_node();
            // `in {k:}` is a `match_var`, not a `pair`.
            let match_var = self.in_pattern > 0 && implicit.is_some();
            if !match_var && is_key(self.src, &node.key()) {
                let (begin, end) = match (&implicit, node.key().as_symbol_node()) {
                    (Some(_), Some(k)) => {
                        let c = k.content_loc();
                        (c.start() as usize, c.end() as usize)
                    }
                    _ => range(&value),
                };
                self.found = Some(MfaValue {
                    begin,
                    end,
                    is_true: is_str_value(&value, b"true"),
                });
                return;
            }
            ruby_prism::visit_assoc_node(self, node);
        }
    }
    let mut s = Search {
        src,
        found: None,
        in_pattern: 0,
    };
    s.visit(node);
    s.found
}

impl Walker<'_, '_> {
    /// `on_block` for a Parser block: `node` is the Prism node holding it,
    /// `(begin, end)` its range, `end_kw` its `end`/`}`.
    fn on_block(&mut self, node: &Node<'_>, (begin, end): (usize, usize), end_kw: (usize, usize)) {
        let specs = gem_specifications(node);
        let Some(spec) = specs.first() else {
            return;
        };
        let mut search = MetadataSearch {
            src: self.src,
            out: vec![],
        };
        search.visit(node);
        let metadata = search.out.iter().find_map(|s| s.capture.as_ref());
        let mfa = metadata.and_then(|m| {
            if is_str(m) {
                let (b, e) = range(m);
                Some(MfaValue {
                    begin: b,
                    end: e,
                    is_true: is_str_value(m, b"true"),
                })
            } else {
                mfa_pair(self.src, m)
            }
        });
        if let Some(v) = mfa {
            if v.is_true || !self.seen.insert((v.begin, v.end)) {
                return;
            }
            let mut c = Corrector::new(self.src.len());
            let _ = c.replace(v.begin, v.end, "'true'");
            self.push(v.begin, v.end, Some(c));
            return;
        }
        if !self.seen.insert((begin, end)) {
            return;
        }
        let mut c = Corrector::new(self.src.len());
        match metadata {
            Some(m) => {
                let (elements, closing) = if let Some(h) = m.as_hash_node() {
                    (Some(h.elements()), Some(h.closing_loc()))
                } else if let Some(h) = m.as_keyword_hash_node() {
                    (Some(h.elements()), None)
                } else {
                    (None, None)
                };
                if let Some(elements) = elements {
                    let last_pair = elements
                        .iter()
                        .filter(|e| e.as_assoc_node().is_some())
                        .last();
                    if let Some(p) = last_pair {
                        let (b, e) = range(&p);
                        let _ = c.insert_after(b, e, ",\n'rubygems_mfa_required' => 'true'");
                    } else if let Some(cl) = closing {
                        let _ = c.insert_before(
                            cl.start() as usize,
                            cl.end() as usize,
                            "'rubygems_mfa_required' => 'true'",
                        );
                    } else if self.file.enabled_lines(COP_NAME, begin, end) {
                        // `insert_before(nil, ...)`: the corrector block raises,
                        // so `add_offense` adds nothing.
                        let (line, column) = self.file.source.line_index().line_col(begin);
                        self.file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: Some(line as u64),
                            column: Some(column as u64),
                            class: "TypeError".into(),
                            message: "Expected a Parser::Source::Range, Comment or RuboCop::AST::Node, got NilClass".into(),
                        });
                        return;
                    }
                }
            }
            None => {
                // Parser's block variable is UTF-8, and so is the inserted
                // text (the corrected file is written as UTF-8).
                let mut directive = utf8_bytes(self.file.source, spec.block_var, false);
                directive.extend_from_slice(b".metadata['rubygems_mfa_required'] = 'true'");
                if let Some(last) = search.out.iter().rev().find(|s| s.assignment) {
                    let mut text = b"\n".to_vec();
                    text.extend_from_slice(&directive);
                    let _ = c.insert_after(last.begin, last.end, text);
                } else {
                    directive.push(b'\n');
                    let _ = c.insert_before(end_kw.0, end_kw.1, directive);
                }
            }
        }
        let c = (!c.is_empty()).then_some(c);
        self.push(begin, end, c);
    }

    fn push(&mut self, begin: usize, end: usize, corrector: Option<Corrector>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG.to_string(),
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node())
            && parser_block(block_kind(&b), self.options)
        {
            let cl = b.closing_loc();
            self.on_block(
                &node.as_node(),
                (
                    node.location().start() as usize,
                    b.location().end() as usize,
                ),
                (cl.start() as usize, cl.end() as usize),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        if let Some(b) = node.block().and_then(|b| b.as_block_node())
            && parser_block(block_kind(&b), self.options)
        {
            let cl = b.closing_loc();
            self.on_block(
                &node.as_node(),
                (
                    node.location().start() as usize,
                    b.location().end() as usize,
                ),
                (cl.start() as usize, cl.end() as usize),
            );
        }
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_forwarding_super_node(&mut self, node: &ForwardingSuperNode<'pr>) {
        if let Some(b) = node.block()
            && parser_block(block_kind(&b), self.options)
        {
            let cl = b.closing_loc();
            self.on_block(
                &node.as_node(),
                (
                    node.location().start() as usize,
                    b.location().end() as usize,
                ),
                (cl.start() as usize, cl.end() as usize),
            );
        }
        ruby_prism::visit_forwarding_super_node(self, node);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        if parser_block(params_kind(node.parameters()), self.options) {
            let cl = node.closing_loc();
            self.on_block(
                &node.as_node(),
                range(&node.as_node()),
                (cl.start() as usize, cl.end() as usize),
            );
        }
        ruby_prism::visit_lambda_node(self, node);
    }
}
