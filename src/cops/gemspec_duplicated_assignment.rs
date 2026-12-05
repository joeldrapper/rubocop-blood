//! `Gemspec/DuplicatedAssignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3), in `on_new_investigation` over the whole file:
//!
//! * the `GemspecHelp#assignment_method_declarations` that are
//!   `assignment_method?` (`spec.name = ...`, `spec[0] = ...`, multiple-
//!   assignment targets `spec.a, spec[0] = ...`) are grouped by
//!   `[enclosing_specification(node), node.method_name]`;
//! * the `GemspecHelp#indexed_assignment_method_declarations`
//!   (`spec.metadata['k'] = v`) are grouped by `[enclosing_specification,
//!   inner method name, node.first_argument]`;
//! * every member of a group but the first gets an offense, with the first
//!   member's line in the message (`name=`, or
//!   `metadata[<key source>]=` with the offending node's own key source).
//!
//! The receivers and shapes are [`gemspec_help`]'s (shared with the other
//! `Gemspec` cops): any Parser `lvar` named like the *first* gemspec block's
//! variable anywhere in the file, or `_1` / `it`.
//!
//! Quirks reproduced:
//!
//! * `enclosing_specification` is the innermost ancestor Parser `block` that
//!   is `gem_specification?` (or `nil`): the Prism `CallNode` carrying the
//!   block is the ancestor (its receiver and arguments are inside Parser's
//!   `block` too), and heredoc bodies belong to the node that opens them,
//!   whatever their byte position. Group keys use Parser's structural
//!   `Node#eql?`, so two separate `Gem::Specification.new` blocks with
//!   identical ASTs are one group, and `'k'` / `"k"` are the same key while
//!   `:k` is not. This is a structural fingerprint here ([`Fingerprint`]):
//!   exact for calls, variables, constants, literals, blocks and
//!   parentheses, and the source text for anything else (unique when that
//!   text holds a heredoc or `__LINE__`, whose AST the text does not show).
//!   A string spanning lines is a `dstr` of its lines, as in Parser.
//! * With `parser_whitequark`, a squiggly heredoc's strings are dedented in
//!   place after their nodes cached `hash`, so `group_by` keeps apart
//!   heredocs (and plain strings) that are `eql?` but differ before
//!   dedenting; the fingerprint then also holds that pre-dedent text (the
//!   heredoc body's source). `parser_prism` builds the final strings, so
//!   there `<<~K` bodies group with equal plain strings.
//! * The offense range is `source_range(buffer, node.first_line,
//!   node.loc.column...node.loc.last_column)`: it starts at the node and is
//!   as many characters long as the end column minus the start column, so
//!   for a multi-line node it can stop short of, or run past, the first
//!   line's end, and it is empty when the end column is not past the start
//!   column (`Range#size` of a backwards range is 0; no error).

use super::bundler_gem_comment::gem_declaration::utf8_bytes;
use super::gemspec_attribute_assignment::gemspec_help::{self, GemspecHelp};
use super::util::{byte_at_char, literal_block, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Gemspec/DuplicatedAssignment";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicatedAssignment),
    notes: "0 diffs: spec corpus (g01-g02), 10 corpus variants (copdiff), difftest --only; fixtures (default, TargetRubyVersion 2.6/3.4, parser_prism 3.3, Include override, Severity override) for duplicate attrs/`[]=`/masgn/csend, separate/identical/nested spec blocks, first-block variable name, non-spec `_1`/`it` blocks, every literal key kind (str/dstr/xstr/sym/dsym/%w/array/hash/range/regexp/rational/negative/float/nil/true/heredoc/__FILE__), squiggly heredoc keys/values, multi-line nodes (odd ranges), CRLF, ISO-8859-1, disable directives; no autocorrect upstream",
};

pub struct DuplicatedAssignment;

struct Cfg {
    help: gemspec_help::Options,
    stale_heredoc_hash: bool,
}

impl super::NativeCop for DuplicatedAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            help: gemspec_help::Options::from_config(config),
            stale_heredoc_hash: config.parser_engine() == "parser_whitequark",
        }))
    }
}

fn span(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let root = file.parse.node();
        let help = GemspecHelp::new(&root, self.help);
        let assignments: Vec<_> = help
            .assignment_method_declarations(&root)
            .into_iter()
            .filter(|s| gemspec_help::is_assignment_method(s.method_name))
            .collect();
        let indexed = help.indexed_assignment_method_declarations(&root);
        if assignments.is_empty() && indexed.is_empty() {
            return vec![];
        }
        let fpr = Fingerprint {
            src: &file.source.raw,
            source: file.source,
            path: file.path.to_string_lossy().into_owned().into_bytes(),
            options: self.help,
            stale_heredoc_hash: self.stale_heredoc_hash,
        };
        let enclosing = Enclosing::build(&root, &fpr);
        let spec_of = |n: &Node<'_>| enclosing.map.get(&span(n)).copied().flatten();

        let idx = file.source.line_index();
        let mut out = vec![];
        let mut seen = HashSet::new();
        let mut report = |begin: usize, end: usize, message: String| {
            let (_, c1) = idx.line_col(begin);
            let (_, c2) = idx.line_col(end);
            let len = c2.saturating_sub(c1);
            let stop = byte_at_char(file.source, idx.char_offset(begin) + len);
            if seen.insert((begin, stop)) {
                out.push(offense(
                    COP_NAME,
                    Severity::Convention,
                    message,
                    begin,
                    stop,
                    None,
                ));
            }
        };
        let line = |b: usize| idx.line_col(b).0;

        let mut first: HashMap<(Option<usize>, &[u8]), usize> = HashMap::new();
        for s in &assignments {
            let key = (spec_of(&s.node), s.method_name);
            match first.get(&key) {
                None => {
                    first.insert(key, line(s.begin));
                }
                Some(&l) => report(s.begin, s.end, message(s.method_name, l)),
            }
        }

        let mut first: HashMap<IndexedKey<'_>, usize> = HashMap::new();
        for ia in &indexed {
            let mut key_fp = vec![];
            fpr.fp(&ia.key, &mut key_fp);
            let key = (spec_of(&ia.call.as_node()), ia.attribute, key_fp);
            match first.get(&key) {
                None => {
                    first.insert(key, line(ia.begin));
                }
                Some(&l) => {
                    let (kb, ke) = span(&ia.key);
                    let mut assignment = ia.attribute.to_vec();
                    assignment.push(b'[');
                    assignment.extend_from_slice(file.source.text(kb, ke).as_bytes());
                    assignment.extend_from_slice(b"]=");
                    report(ia.begin, ia.end, message(&assignment, l));
                }
            }
        }
        out
    }
}

/// `indexed_assignment_key`: the specification's group, the attribute and
/// the key's fingerprint.
type IndexedKey<'a> = (Option<usize>, &'a [u8], Vec<u8>);

fn message(assignment: &[u8], line: usize) -> String {
    format!(
        "`{}` method calls already given on line {line} of the gemspec.",
        String::from_utf8_lossy(assignment)
    )
}

/// `enclosing_specification` for every branch node, keyed by its range: the
/// structural group of the innermost `gem_specification?` block around it.
struct Enclosing<'f, 'a> {
    fpr: &'f Fingerprint<'a>,
    map: HashMap<(usize, usize), Option<usize>>,
    /// Structural fingerprint of each specification block seen, to its group.
    groups: HashMap<Vec<u8>, usize>,
    stack: Vec<usize>,
    pushed: Vec<bool>,
}

impl<'f, 'a> Enclosing<'f, 'a> {
    fn build(root: &Node<'_>, fpr: &'f Fingerprint<'a>) -> Enclosing<'f, 'a> {
        let mut e = Enclosing {
            fpr,
            map: HashMap::new(),
            groups: HashMap::new(),
            stack: vec![],
            pushed: vec![],
        };
        e.visit(root);
        e
    }
}

impl<'pr> Visit<'pr> for Enclosing<'_, '_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        // Ancestors only: record before this node's own block is pushed.
        self.map
            .entry(span(&node))
            .or_insert(self.stack.last().copied());
        let spec = node
            .as_call_node()
            .filter(|c| gemspec_help::gem_specification_call(c).is_some());
        match spec {
            Some(call) => {
                let mut fp = vec![];
                self.fpr.fp(&call.as_node(), &mut fp);
                let n = self.groups.len();
                let id = *self.groups.entry(fp).or_insert(n);
                self.stack.push(id);
                self.pushed.push(true);
            }
            None => self.pushed.push(false),
        }
    }

    fn visit_branch_node_leave(&mut self) {
        if self.pushed.pop() == Some(true) {
            self.stack.pop();
        }
    }
}

/// A structural fingerprint standing in for Parser's `Node#eql?`: equal
/// fingerprints for nodes whose Parser ASTs are equal (ignoring locations).
struct Fingerprint<'a> {
    src: &'a [u8],
    source: &'a crate::source::SourceFile,
    /// The buffer name, which Parser's `__FILE__` (a `str`) holds.
    path: Vec<u8>,
    options: gemspec_help::Options,
    /// `parser_whitequark` dedents a squiggly heredoc's strings in place
    /// after their nodes cached `hash`, so `group_by` also tells apart
    /// heredocs whose text differs before dedenting.
    stale_heredoc_hash: bool,
}

impl Fingerprint<'_> {
    /// The pre-dedent text of a squiggly heredoc, as its stale hash sees it
    /// (its source; a plain string's is its value, `unescaped`).
    fn heredoc_raw(
        &self,
        opening: Option<ruby_prism::Location<'_>>,
        body: (usize, usize),
        unescaped: Option<&[u8]>,
        out: &mut Vec<u8>,
    ) {
        if !self.stale_heredoc_hash {
            return;
        }
        if opening.is_some_and(|o| o.as_slice().starts_with(b"<<~")) {
            self.tagged(b"raw", &self.src[body.0..body.1.max(body.0)], out);
        } else if let Some(u) = unescaped {
            self.tagged(b"raw", u, out);
        }
    }

    fn parts_span<'pr>(parts: impl Iterator<Item = Node<'pr>>) -> (usize, usize) {
        let spans: Vec<_> = parts.map(|p| span(&p)).collect();
        match (spans.first(), spans.last()) {
            (Some(f), Some(l)) => (f.0, l.1),
            _ => (0, 0),
        }
    }

    fn text(&self, n: &Node<'_>) -> &[u8] {
        let (b, e) = span(n);
        &self.src[b..e]
    }

    fn list<'pr>(&self, nodes: impl Iterator<Item = Node<'pr>>, out: &mut Vec<u8>) {
        for n in nodes {
            out.push(b' ');
            self.fp(&n, out);
        }
    }

    fn opt(&self, node: Option<Node<'_>>, out: &mut Vec<u8>) {
        match node {
            Some(n) => self.fp(&n, out),
            None => out.extend_from_slice(b"nil"),
        }
    }

    fn tagged(&self, tag: &[u8], value: &[u8], out: &mut Vec<u8>) {
        out.extend_from_slice(tag);
        out.push(b'(');
        out.extend_from_slice(&value.len().to_le_bytes());
        out.extend_from_slice(value);
        out.push(b')');
    }

    /// A body slot: one statement is itself, several are a `begin`, none is
    /// `nil`.
    fn body(&self, body: Option<Node<'_>>, out: &mut Vec<u8>) {
        match body {
            Some(b) => match b.as_statements_node() {
                Some(s) => {
                    let stmts: Vec<_> = s.body().iter().collect();
                    if stmts.len() == 1 {
                        self.fp(&stmts[0], out);
                    } else {
                        out.extend_from_slice(b"begin(");
                        self.list(stmts.into_iter(), out);
                        out.push(b')');
                    }
                }
                None => self.fp(&b, out),
            },
            None => out.extend_from_slice(b"nil"),
        }
    }

    /// A string's content: `str`, or a `dstr` of its lines when it spans
    /// several (Parser splits string tokens at line breaks).
    fn string(&self, content: (usize, usize), unescaped: &[u8], out: &mut Vec<u8>) {
        let raw = &self.src[content.0..content.1];
        let inner = raw.strip_suffix(b"\n").unwrap_or(raw);
        if !inner.contains(&b'\n') {
            self.tagged(b"str", unescaped, out);
            return;
        }
        out.extend_from_slice(b"dstr(");
        for part in unescaped.split_inclusive(|&b| b == b'\n') {
            // As `list` separates an `InterpolatedStringNode`'s parts.
            out.push(b' ');
            self.tagged(b"str", part, out);
        }
        out.push(b')');
    }

    fn integer(&self, value: ruby_prism::Integer<'_>, negate: bool, out: &mut Vec<u8>) {
        let (negative, digits) = value.to_u32_digits();
        let mut digits = digits.to_vec();
        while digits.len() > 1 && digits.last() == Some(&0) {
            digits.pop();
        }
        let zero = digits.iter().all(|&d| d == 0);
        out.extend_from_slice(b"int(");
        out.push(if (negative != negate) && !zero {
            b'-'
        } else {
            b'+'
        });
        for d in digits {
            out.extend_from_slice(&d.to_le_bytes());
        }
        out.push(b')');
    }

    /// A numeric literal, negated for Parser's `- 1` (target Ruby <= 3.2).
    fn numeric(&self, node: &Node<'_>, negate: bool, out: &mut Vec<u8>) -> bool {
        if let Some(i) = node.as_integer_node() {
            self.integer(i.value(), negate, out);
        } else if let Some(f) = node.as_float_node() {
            let mut v = if negate { -f.value() } else { f.value() };
            if v == 0.0 {
                v = 0.0;
            }
            out.extend_from_slice(b"float(");
            out.extend_from_slice(&v.to_bits().to_le_bytes());
            out.push(b')');
        } else if let Some(r) = node.as_rational_node() {
            out.extend_from_slice(b"rational(");
            self.integer(r.numerator(), negate, out);
            self.integer(r.denominator(), false, out);
            out.push(b')');
        } else if let Some(c) = node.as_imaginary_node() {
            out.extend_from_slice(b"complex(");
            if !self.numeric(&c.numeric(), negate, out) {
                return false;
            }
            out.push(b')');
        } else {
            return false;
        }
        true
    }

    fn block_params(&self, block: &ruby_prism::BlockNode<'_>, out: &mut Vec<u8>) {
        let Some(params) = block.parameters() else {
            out.extend_from_slice(b"args()");
            return;
        };
        if let Some(n) = params.as_numbered_parameters_node() {
            out.extend_from_slice(b"numargs(");
            out.push(n.maximum());
            out.push(b')');
            return;
        }
        if params.as_it_parameters_node().is_some() {
            out.extend_from_slice(b"itargs");
            return;
        }
        // Plain required parameters by name; anything else by its text.
        if let Some(bp) = params.as_block_parameters_node()
            && bp.locals().iter().next().is_none()
            && let Some(p) = bp.parameters()
            && p.optionals().iter().next().is_none()
            && p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some())
            && p.posts().iter().next().is_none()
            && p.keywords().iter().next().is_none()
            && p.keyword_rest().is_none()
            && p.block().is_none()
        {
            let names: Option<Vec<&[u8]>> = p
                .requireds()
                .iter()
                .map(|r| r.as_required_parameter_node().map(|r| r.name().as_slice()))
                .collect();
            if let Some(names) = names {
                out.extend_from_slice(b"args(");
                for n in names {
                    self.tagged(b"arg", n, out);
                }
                out.push(b')');
                return;
            }
        }
        self.fallback(&params, out);
    }

    fn call(&self, c: &CallNode<'_>, out: &mut Vec<u8>) {
        let blk = literal_block(c);
        out.extend_from_slice(if c.is_safe_navigation() {
            b"csend("
        } else {
            b"send("
        });
        self.opt(c.receiver(), out);
        self.tagged(b"name", c.name().as_slice(), out);
        if let Some(a) = c.arguments() {
            self.list(a.arguments().iter(), out);
        }
        if let Some(b) = c.block().filter(|b| b.as_block_argument_node().is_some()) {
            out.push(b' ');
            self.fp(&b, out);
        }
        out.push(b')');
        if let Some(b) = blk {
            out.extend_from_slice(b" block(");
            self.block_params(&b, out);
            out.push(b' ');
            self.body(b.body(), out);
            out.push(b')');
        }
    }

    fn fp(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        if let Some(c) = node.as_call_node() {
            // Parser's `- 1` literal for target Ruby <= 3.2.
            if gemspec_help::is_literal(node, self.options)
                && let Some(r) = c.receiver()
            {
                let at = out.len();
                if self.numeric(&r, c.name().as_slice() == b"-@", out) {
                    return;
                }
                out.truncate(at);
            }
            self.call(&c, out);
            return;
        }
        if self.numeric(node, false, out) {
            return;
        }
        let name = |tag: &[u8], n: &[u8], out: &mut Vec<u8>| self.tagged(tag, n, out);
        match node {
            Node::LocalVariableReadNode { .. } => name(
                b"lvar",
                node.as_local_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
                out,
            ),
            Node::ItLocalVariableReadNode { .. } => name(b"lvar", b"it", out),
            Node::InstanceVariableReadNode { .. } => name(
                b"ivar",
                node.as_instance_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
                out,
            ),
            Node::ClassVariableReadNode { .. } => name(
                b"cvar",
                node.as_class_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
                out,
            ),
            Node::GlobalVariableReadNode { .. } => name(
                b"gvar",
                node.as_global_variable_read_node()
                    .unwrap()
                    .name()
                    .as_slice(),
                out,
            ),
            Node::LocalVariableWriteNode { .. } => {
                let w = node.as_local_variable_write_node().unwrap();
                name(b"lvasgn", w.name().as_slice(), out);
                self.fp(&w.value(), out);
            }
            Node::ConstantReadNode { .. } => {
                out.extend_from_slice(b"const(nil");
                name(
                    b"",
                    node.as_constant_read_node().unwrap().name().as_slice(),
                    out,
                );
                out.push(b')');
            }
            Node::ConstantPathNode { .. } => {
                let p = node.as_constant_path_node().unwrap();
                out.extend_from_slice(b"const(");
                match p.parent() {
                    Some(parent) => self.fp(&parent, out),
                    None => out.extend_from_slice(b"cbase"),
                }
                name(b"", p.name().map_or(&b""[..], |n| n.as_slice()), out);
                out.push(b')');
            }
            Node::SelfNode { .. } => out.extend_from_slice(b"self"),
            Node::NilNode { .. } => out.extend_from_slice(b"nil"),
            Node::TrueNode { .. } => out.extend_from_slice(b"true"),
            Node::FalseNode { .. } => out.extend_from_slice(b"false"),
            Node::StringNode { .. } => {
                let s = node.as_string_node().unwrap();
                let c = s.content_loc();
                let body = (c.start() as usize, c.end() as usize);
                let v = utf8_bytes(self.source, s.unescaped(), s.is_forced_utf8_encoding());
                self.string(body, &v, out);
                self.heredoc_raw(s.opening_loc(), body, Some(&v), out);
            }
            Node::XStringNode { .. } => {
                let s = node.as_x_string_node().unwrap();
                let c = s.content_loc();
                let body = (c.start() as usize, c.end() as usize);
                out.extend_from_slice(b"xstr(");
                let v = utf8_bytes(self.source, s.unescaped(), s.is_forced_utf8_encoding());
                self.string(body, &v, out);
                out.push(b')');
                self.heredoc_raw(Some(s.opening_loc()), body, Some(&v), out);
            }
            Node::SymbolNode { .. } => {
                let sym = node.as_symbol_node().unwrap();
                let v = utf8_bytes(self.source, sym.unescaped(), sym.is_forced_utf8_encoding());
                name(b"sym", &v, out)
            }
            Node::SourceFileNode { .. } => self.tagged(b"str", &self.path, out),
            Node::InterpolatedStringNode { .. } => {
                let s = node.as_interpolated_string_node().unwrap();
                out.extend_from_slice(b"dstr(");
                self.parts(s.parts().iter(), out);
                out.push(b')');
                self.heredoc_raw(
                    s.opening_loc(),
                    Self::parts_span(s.parts().iter()),
                    None,
                    out,
                );
            }
            Node::InterpolatedSymbolNode { .. } => {
                out.extend_from_slice(b"dsym(");
                self.parts(
                    node.as_interpolated_symbol_node().unwrap().parts().iter(),
                    out,
                );
                out.push(b')');
            }
            Node::InterpolatedXStringNode { .. } => {
                let s = node.as_interpolated_x_string_node().unwrap();
                out.extend_from_slice(b"xstr(");
                self.parts(s.parts().iter(), out);
                out.push(b')');
                self.heredoc_raw(
                    Some(s.opening_loc()),
                    Self::parts_span(s.parts().iter()),
                    None,
                    out,
                );
            }
            Node::EmbeddedStatementsNode { .. } => {
                let e = node.as_embedded_statements_node().unwrap();
                out.extend_from_slice(b"begin(");
                if let Some(s) = e.statements() {
                    self.list(s.body().iter(), out);
                }
                out.push(b')');
            }
            Node::EmbeddedVariableNode { .. } => {
                self.fp(&node.as_embedded_variable_node().unwrap().variable(), out)
            }
            Node::RegularExpressionNode { .. } => {
                let r = node.as_regular_expression_node().unwrap();
                let c = r.content_loc();
                let mut opts: Vec<u8> = r.closing_loc().as_slice()[1..].to_vec();
                opts.sort_unstable();
                opts.dedup();
                self.tagged(
                    b"regexp",
                    &self.src[c.start() as usize..c.end() as usize],
                    out,
                );
                self.tagged(b"regopt", &opts, out);
            }
            Node::ArrayNode { .. } => {
                out.extend_from_slice(b"array(");
                self.list(node.as_array_node().unwrap().elements().iter(), out);
                out.push(b')');
            }
            Node::HashNode { .. } => {
                out.extend_from_slice(b"hash(");
                self.list(node.as_hash_node().unwrap().elements().iter(), out);
                out.push(b')');
            }
            Node::KeywordHashNode { .. } => {
                out.extend_from_slice(b"hash(");
                self.list(node.as_keyword_hash_node().unwrap().elements().iter(), out);
                out.push(b')');
            }
            Node::AssocNode { .. }
                if !node
                    .as_assoc_node()
                    .unwrap()
                    .value()
                    .as_implicit_node()
                    .is_some() =>
            {
                let a = node.as_assoc_node().unwrap();
                out.extend_from_slice(b"pair(");
                self.fp(&a.key(), out);
                out.push(b' ');
                self.fp(&a.value(), out);
                out.push(b')');
            }
            Node::AssocSplatNode { .. } => {
                out.extend_from_slice(b"kwsplat(");
                self.opt(node.as_assoc_splat_node().unwrap().value(), out);
                out.push(b')');
            }
            Node::SplatNode { .. } => {
                out.extend_from_slice(b"splat(");
                self.opt(node.as_splat_node().unwrap().expression(), out);
                out.push(b')');
            }
            Node::BlockArgumentNode { .. } => {
                out.extend_from_slice(b"block_pass(");
                self.opt(node.as_block_argument_node().unwrap().expression(), out);
                out.push(b')');
            }
            Node::RangeNode { .. } => {
                let r = node.as_range_node().unwrap();
                out.extend_from_slice(if r.is_exclude_end() {
                    b"erange("
                } else {
                    b"irange("
                });
                self.opt(r.left(), out);
                out.push(b' ');
                self.opt(r.right(), out);
                out.push(b')');
            }
            Node::ParenthesesNode { .. } => {
                let p = node.as_parentheses_node().unwrap();
                out.extend_from_slice(b"begin(");
                if let Some(b) = p.body() {
                    match b.as_statements_node() {
                        Some(s) => self.list(s.body().iter(), out),
                        None => self.list(std::iter::once(b), out),
                    }
                }
                out.push(b')');
            }
            Node::StatementsNode { .. } => {
                let stmts: Vec<_> = node.as_statements_node().unwrap().body().iter().collect();
                if stmts.len() == 1 {
                    self.fp(&stmts[0], out);
                } else {
                    out.extend_from_slice(b"begin(");
                    self.list(stmts.into_iter(), out);
                    out.push(b')');
                }
            }
            _ => self.fallback(node, out),
        }
    }

    fn parts<'pr>(&self, parts: impl Iterator<Item = Node<'pr>>, out: &mut Vec<u8>) {
        self.list(parts, out);
    }

    /// Anything else by its source text, which shows its AST unless it holds
    /// a heredoc (whose body is elsewhere) or `__LINE__`: those are unique.
    fn fallback(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        if opaque(node) {
            let (b, _) = span(node);
            out.extend_from_slice(b"unique(");
            out.extend_from_slice(&b.to_le_bytes());
            out.push(b')');
            return;
        }
        self.tagged(b"src", self.text(node), out);
    }
}

/// Whether a heredoc opens, or `__LINE__` is, anywhere in `node`.
fn opaque(node: &Node<'_>) -> bool {
    struct Find(bool);
    impl<'pr> Visit<'pr> for Find {
        fn visit_source_line_node(&mut self, _: &ruby_prism::SourceLineNode<'pr>) {
            self.0 = true;
        }
        fn visit_string_node(&mut self, n: &ruby_prism::StringNode<'pr>) {
            if n.opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            {
                self.0 = true;
            }
        }
        fn visit_x_string_node(&mut self, n: &ruby_prism::XStringNode<'pr>) {
            if n.opening_loc().as_slice().starts_with(b"<<") {
                self.0 = true;
            }
        }
        fn visit_interpolated_string_node(&mut self, n: &ruby_prism::InterpolatedStringNode<'pr>) {
            if n.opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            {
                self.0 = true;
            }
            ruby_prism::visit_interpolated_string_node(self, n);
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            n: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            if n.opening_loc().as_slice().starts_with(b"<<") {
                self.0 = true;
            }
            ruby_prism::visit_interpolated_x_string_node(self, n);
        }
    }
    let mut f = Find(false);
    f.visit(node);
    f.0
}
