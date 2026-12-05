//! Parser node equality over Prism: a Parser-shaped serialization of a node
//! (`type` and `children`, not locations), so that two Prism nodes
//! serialize alike exactly when the Parser nodes upstream builds for them
//! are equal.
//!
//! Parser shapes reproduced: a call (`super`, `zsuper`) with a literal block
//! is a `block` of the call, its `args` (`|a,|` is `|a|`) and body, a
//! `numblock` with the highest numbered parameter, or an `itblock` (equal
//! to the `it` blocks of the same structure; the `it` read itself stays
//! its source text, `(? 2:it)`, as Parser's node for it depends on the
//! engine and target); `->` is a block of
//! `(send nil :lambda)`; a body of several statements is a `begin`, an
//! empty one nil; `if`, `elsif`, `unless` (branches swapped), modifiers and
//! the ternary are all `if`; `while`/`until` and their modifiers, `case`/
//! `when`, `begin`/`end` without clauses (`kwbegin`), `yield`, `return`,
//! `next`, `break`, variable operator assignments (`op_asgn`, `or_asgn`,
//! `and_asgn`), flip-flops and `match_current_line` (Prism already applies
//! Parser's `check_condition` rewrites). `&blk` is a Parser argument,
//! parentheses are `begin`, a string literal spanning source lines is a
//! `dstr` of one `str` per line (a line continuation `\` inside an
//! interpolating literal does not split), `__FILE__`/`__LINE__` are
//! `str`/`int` literals, `__ENCODING__` is `Encoding::UTF_8`, `- 1` is
//! `(int -1)` under parser_whitequark (`fold_signed_numeric`), `-0.0` equals
//! `0.0` (as `Float#eql?`/`#hash` treat them), simple variable and constant
//! assignments are `*asgn` nodes.
//!
//! Node kinds without a dedicated case fall back to their source text, so
//! they only equal the same text: among others block parameters other
//! than the ones above, a `begin` with `rescue`/`else`/`ensure` (and
//! such a block body), `begin ... end while`, `case`/`in`, multiple and
//! constant/attribute operator assignments, `def`, `class`, `module`.
//!
//! `stale_heredoc_hash` reproduces a parser_whitequark quirk for `eql?`/
//! `hash` based grouping (`group_by`, `uniq`): Parser dedents a `<<~`
//! heredoc's `str` children in place after the node computed its cached
//! `hash`, so such a node only groups with one whose content was the same
//! both before and after the dedent.

use super::literal_block;
use ruby_prism::{ArgumentsNode, Node, StringNode};

/// How to serialize: the source, the file path `__FILE__` stands for
/// (`None` compares `__FILE__` by its source text) and the heredoc quirk.
pub struct ParserEq<'a> {
    pub src: &'a [u8],
    pub file_path: Option<&'a [u8]>,
    /// parser_whitequark lexes `- 1` as one literal (Prism's translation
    /// keeps the `-@` send).
    pub fold_signed_numeric: bool,
    pub stale_heredoc_hash: bool,
    /// The source is neither UTF-8 nor binary, so Parser sees it transcoded
    /// to UTF-8: a literal non-ASCII character changes bytes, a byte from an
    /// escape (`"\xE9"`) does not. Prism's values hold both as source bytes,
    /// so a non-ASCII value whose source has an escape is compared by its
    /// source text instead. (This misses `"\u00e9" == "é"`-style equalities
    /// in such files.)
    pub transcoded: bool,
}

/// Parser `==` for nodes of `src` (`__FILE__` by source text).
pub fn parser_sexp(src: &[u8], node: &Node<'_>) -> Vec<u8> {
    ParserEq {
        src,
        file_path: None,
        fold_signed_numeric: false,
        stale_heredoc_hash: false,
        transcoded: false,
    }
    .sexp(node)
}

/// A call's Parser arguments: its arguments, then a `&blk` block pass.
pub fn parser_args<'pr>(
    args: Option<ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut v: Vec<Node<'pr>> = args
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    v.extend(block.filter(|b| b.as_block_argument_node().is_some()));
    v
}

fn open(out: &mut Vec<u8>, tag: &[u8]) {
    out.push(b'(');
    out.extend_from_slice(tag);
}

fn bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.push(b' ');
    out.extend_from_slice(format!("{}:", b.len()).as_bytes());
    out.extend_from_slice(b);
}

/// How a string-like literal's raw content maps to Parser `str` children.
#[derive(Clone, Copy, PartialEq)]
enum Lit {
    /// `'...'`, `%q`: backslash-newline is no line continuation.
    Plain,
    /// `"..."`, `%Q`, parts of an interpolated literal.
    Interp,
    /// A part of a `<<~` heredoc (Parser dedents it in place).
    Squiggly,
    /// Regexp content: Parser keeps the source text.
    Regexp,
}

impl ParserEq<'_> {
    pub fn sexp(&self, node: &Node<'_>) -> Vec<u8> {
        let mut out = vec![];
        self.sx(node, &mut out);
        out
    }

    fn opt(&self, out: &mut Vec<u8>, n: Option<Node<'_>>) {
        match n {
            Some(n) => {
                out.push(b' ');
                self.sx(&n, out);
            }
            None => out.extend_from_slice(b" nil"),
        }
    }

    /// A branch body: `nil` when empty, the statement when single, else a
    /// `begin` of them.
    fn body(&self, out: &mut Vec<u8>, stmts: Option<ruby_prism::StatementsNode<'_>>) {
        let Some(s) = stmts.filter(|s| !s.body().is_empty()) else {
            out.extend_from_slice(b" nil");
            return;
        };
        let body = s.body();
        if body.len() == 1 {
            self.opt(out, body.iter().next());
            return;
        }
        out.push(b' ');
        open(out, b"begin");
        for c in &body {
            self.opt(out, Some(c));
        }
        out.push(b')');
    }

    fn sx(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        if let Some(n) = node.as_local_variable_read_node() {
            open(out, b"lvar");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_instance_variable_read_node() {
            open(out, b"ivar");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_class_variable_read_node() {
            open(out, b"cvar");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_global_variable_read_node() {
            open(out, b"gvar");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_back_reference_read_node() {
            open(out, b"back_ref");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_numbered_reference_read_node() {
            open(out, b"nth_ref");
            bytes(out, n.number().to_string().as_bytes());
        } else if node.as_self_node().is_some() {
            open(out, b"self");
        } else if node.as_nil_node().is_some() {
            open(out, b"nil");
        } else if node.as_true_node().is_some() {
            open(out, b"true");
        } else if node.as_false_node().is_some() {
            open(out, b"false");
        } else if let Some(n) = node
            .as_call_node()
            .filter(|c| self.fold_signed_numeric && signed_numeric(c).is_some())
        {
            // Parser folds the sign into the literal (`- 1` is `(int -1)`).
            let neg = n.name().as_slice() == b"-@";
            self.numeric(&n.receiver().expect("numeric receiver"), neg, out);
            return;
        } else if node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
        {
            self.numeric(node, false, out);
            return;
        } else if node.as_source_line_node().is_some() {
            let line = 1 + self.src[..node.location().start() as usize]
                .iter()
                .filter(|&&b| b == b'\n')
                .count();
            open(out, b"int +");
            bytes(out, line.to_string().as_bytes());
        } else if let (Some(_), Some(path)) = (node.as_source_file_node(), self.file_path) {
            open(out, b"str");
            bytes(out, path);
        } else if node.as_source_encoding_node().is_some() {
            out.extend_from_slice(b"(const (const nil 8:Encoding) 5:UTF_8");
        } else if let Some(n) = node.as_string_node() {
            self.string(&n, out);
            return;
        } else if let Some(n) = node.as_interpolated_string_node() {
            open(out, b"dstr");
            let kind = if heredoc_kind(n.opening_loc().map(|l| l.as_slice())) == Some(b'~') {
                Lit::Squiggly
            } else {
                Lit::Interp
            };
            self.parts(&n.parts(), kind, out);
        } else if let Some(n) = node.as_symbol_node() {
            open(out, b"sym");
            bytes(out, n.unescaped());
        } else if let Some(n) = node.as_interpolated_symbol_node() {
            open(out, b"dsym");
            self.parts(&n.parts(), Lit::Interp, out);
        } else if let Some(n) = node.as_x_string_node() {
            open(out, b"xstr");
            if !n.unescaped().is_empty() {
                self.str_parts(n.content_loc().as_slice(), n.unescaped(), Lit::Interp, out);
            }
        } else if let Some(n) = node.as_interpolated_x_string_node() {
            open(out, b"xstr");
            self.parts(&n.parts(), Lit::Interp, out);
        } else if let Some(n) = node.as_regular_expression_node() {
            open(out, b"regexp");
            let c = n.content_loc().as_slice();
            self.str_parts(c, c, Lit::Regexp, out);
            regopt(out, n.closing_loc().as_slice());
        } else if let Some(n) = node.as_interpolated_regular_expression_node() {
            open(out, b"regexp");
            self.parts(&n.parts(), Lit::Regexp, out);
            regopt(out, n.closing_loc().as_slice());
        } else if let Some(n) = node.as_local_variable_write_node() {
            open(out, b"lvasgn");
            bytes(out, n.name().as_slice());
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_instance_variable_write_node() {
            open(out, b"ivasgn");
            bytes(out, n.name().as_slice());
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_class_variable_write_node() {
            open(out, b"cvasgn");
            bytes(out, n.name().as_slice());
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_global_variable_write_node() {
            open(out, b"gvasgn");
            bytes(out, n.name().as_slice());
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_constant_write_node() {
            open(out, b"casgn nil");
            bytes(out, n.name().as_slice());
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_constant_read_node() {
            open(out, b"const nil");
            bytes(out, n.name().as_slice());
        } else if let Some(n) = node.as_constant_path_node() {
            open(out, b"const");
            match n.parent() {
                Some(p) => self.opt(out, Some(p)),
                None => out.extend_from_slice(b" (cbase)"),
            }
            bytes(out, n.name().map_or(&[][..], |c| c.as_slice()));
        } else if let Some(n) = node.as_call_node() {
            let send = |out: &mut Vec<u8>| {
                open(
                    out,
                    if n.is_safe_navigation() {
                        b"csend"
                    } else {
                        b"send"
                    },
                );
                self.opt(out, n.receiver());
                bytes(out, n.name().as_slice());
                for a in parser_args(n.arguments(), n.block()) {
                    self.opt(out, Some(a));
                }
                out.push(b')');
            };
            match literal_block(&n) {
                Some(b) => self.block(node, send, b.parameters(), b.body(), out),
                None => send(out),
            }
            return;
        } else if let Some(n) = node.as_lambda_node() {
            // `->` is `(block (send nil :lambda) ...)` (no `emit_lambda`).
            let send = |out: &mut Vec<u8>| out.extend_from_slice(b"(send nil 6:lambda)");
            self.block(node, send, n.parameters(), n.body(), out);
            return;
        } else if let Some(n) = node.as_super_node() {
            let send = |out: &mut Vec<u8>| {
                open(out, b"super");
                for a in parser_args(n.arguments(), n.block()) {
                    self.opt(out, Some(a));
                }
                out.push(b')');
            };
            match n.block().and_then(|b| b.as_block_node()) {
                Some(b) => self.block(node, send, b.parameters(), b.body(), out),
                None => send(out),
            }
            return;
        } else if let Some(n) = node.as_forwarding_super_node() {
            let send = |out: &mut Vec<u8>| out.extend_from_slice(b"(zsuper)");
            match n.block() {
                Some(b) => self.block(node, send, b.parameters(), b.body(), out),
                None => send(out),
            }
            return;
        } else if let Some(n) = node.as_yield_node() {
            open(out, b"yield");
            for a in parser_args(n.arguments(), None) {
                self.opt(out, Some(a));
            }
        } else if let Some(n) = node.as_return_node() {
            open(out, b"return");
            for a in parser_args(n.arguments(), None) {
                self.opt(out, Some(a));
            }
        } else if let Some(n) = node.as_next_node() {
            open(out, b"next");
            for a in parser_args(n.arguments(), None) {
                self.opt(out, Some(a));
            }
        } else if let Some(n) = node.as_break_node() {
            open(out, b"break");
            for a in parser_args(n.arguments(), None) {
                self.opt(out, Some(a));
            }
        } else if node.as_redo_node().is_some() {
            open(out, b"redo");
        } else if node.as_retry_node().is_some() {
            open(out, b"retry");
        } else if let Some(n) = node.as_if_node() {
            // `if`, `elsif`, modifier `if` and the ternary are all `if`.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            self.body(out, n.statements().map(|s| s.as_node()));
            match n.subsequent() {
                Some(s) => match s.as_else_node() {
                    Some(e) => self.body(out, e.statements().map(|s| s.as_node())),
                    None => self.opt(out, Some(s)),
                },
                None => out.extend_from_slice(b" nil"),
            }
        } else if let Some(n) = node.as_unless_node() {
            // `(if cond else_body body)`.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            self.body(
                out,
                n.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
            self.body(out, n.statements().map(|s| s.as_node()));
        } else if let Some(n) = node.as_case_node() {
            open(out, b"case");
            self.opt(out, n.predicate());
            // A `case`'s conditions are `when`s (`case`/`in` is a
            // CaseMatchNode).
            for w in n.conditions().iter().filter_map(|w| w.as_when_node()) {
                out.extend_from_slice(b" (when");
                for c in &w.conditions() {
                    self.opt(out, Some(c));
                }
                self.body(out, w.statements().map(|s| s.as_node()));
                out.push(b')');
            }
            self.body(
                out,
                n.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
        } else if let Some(n) = node.as_while_node().filter(|n| !n.is_begin_modifier()) {
            open(out, b"while");
            self.opt(out, Some(n.predicate()));
            self.body(out, n.statements().map(|s| s.as_node()));
        } else if let Some(n) = node.as_until_node().filter(|n| !n.is_begin_modifier()) {
            open(out, b"until");
            self.opt(out, Some(n.predicate()));
            self.body(out, n.statements().map(|s| s.as_node()));
        } else if let Some(n) = node.as_begin_node().filter(|n| {
            n.begin_keyword_loc().is_some()
                && n.rescue_clause().is_none()
                && n.else_clause().is_none()
                && n.ensure_clause().is_none()
        }) {
            open(out, b"kwbegin");
            if let Some(s) = n.statements() {
                for c in &s.body() {
                    self.opt(out, Some(c));
                }
            }
        } else if let Some(n) = node.as_flip_flop_node() {
            open(
                out,
                if n.is_exclude_end() {
                    b"eflipflop"
                } else {
                    b"iflipflop"
                },
            );
            self.opt(out, n.left());
            self.opt(out, n.right());
        } else if let Some(n) = node.as_match_last_line_node() {
            open(out, b"match_current_line (regexp");
            let c = n.content_loc().as_slice();
            self.str_parts(c, c, Lit::Regexp, out);
            regopt(out, n.closing_loc().as_slice());
            out.push(b')');
        } else if let Some((tag, var, name, op, value)) = var_op_asgn(node) {
            // `x += 1` is `(op_asgn (lvasgn :x) :+ (int 1))`, `x ||= 1`
            // `(or_asgn (lvasgn :x) (int 1))`.
            open(out, tag);
            out.extend_from_slice(b" (");
            out.extend_from_slice(var);
            bytes(out, name);
            out.push(b')');
            if let Some(op) = op {
                bytes(out, op);
            }
            self.opt(out, Some(value));
        } else if let Some(n) = node.as_block_argument_node() {
            open(out, b"block_pass");
            self.opt(out, n.expression());
        } else if let Some(n) = node.as_array_node() {
            open(out, b"array");
            for e in &n.elements() {
                self.opt(out, Some(e));
            }
        } else if let Some(n) = node.as_hash_node() {
            open(out, b"hash");
            for e in &n.elements() {
                self.opt(out, Some(e));
            }
        } else if let Some(n) = node.as_keyword_hash_node() {
            open(out, b"hash");
            for e in &n.elements() {
                self.opt(out, Some(e));
            }
        } else if let Some(n) = node.as_assoc_node() {
            open(out, b"pair");
            self.opt(out, Some(n.key()));
            self.opt(out, Some(n.value()));
        } else if let Some(n) = node.as_assoc_splat_node() {
            open(out, b"kwsplat");
            self.opt(out, n.value());
        } else if let Some(n) = node.as_splat_node() {
            open(out, b"splat");
            self.opt(out, n.expression());
        } else if let Some(n) = node.as_range_node() {
            open(
                out,
                if n.is_exclude_end() {
                    b"erange"
                } else {
                    b"irange"
                },
            );
            self.opt(out, n.left());
            self.opt(out, n.right());
        } else if let Some(n) = node.as_parentheses_node() {
            open(out, b"begin");
            if let Some(b) = n.body() {
                match b.as_statements_node() {
                    Some(s) => {
                        for c in &s.body() {
                            self.opt(out, Some(c));
                        }
                    }
                    None => self.opt(out, Some(b)),
                }
            }
        } else if let Some(n) = node.as_and_node() {
            open(out, b"and");
            self.opt(out, Some(n.left()));
            self.opt(out, Some(n.right()));
        } else if let Some(n) = node.as_or_node() {
            open(out, b"or");
            self.opt(out, Some(n.left()));
            self.opt(out, Some(n.right()));
        } else if let Some(n) = node.as_if_node() {
            // `(if cond then else)`; ternaries and modifiers too. An `elsif`
            // is the nested `if` in the else slot.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            self.body(out, n.statements());
            match n.subsequent() {
                Some(e) => match e.as_else_node() {
                    Some(e) => self.body(out, e.statements()),
                    None => self.opt(out, Some(e)),
                },
                None => out.extend_from_slice(b" nil"),
            }
        } else if let Some(n) = node.as_unless_node() {
            // `(if cond else then)`: Parser swaps the branches.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            self.body(out, n.else_clause().and_then(|e| e.statements()));
            self.body(out, n.statements());
        } else if let Some(n) = node.as_defined_node() {
            open(out, b"defined?");
            self.opt(out, Some(n.value()));
        } else {
            return self.fallback(node, out);
        }
        out.push(b')');
    }

    /// A Parser `block`/`numblock` of the call `send` writes. A block
    /// reading `it` is an `itblock` to parser_prism from 3.4 and a `block`
    /// calling the method `it` to the Parser gem; either way it equals the
    /// `it` blocks of the same structure, which is what its own tag gives
    /// (the `it` reads stay `(? 2:it)`). Not reproduced: the Parser gem's
    /// equality with a block calling `it` explicitly (`foo { || it }`).
    fn block(
        &self,
        node: &Node<'_>,
        send: impl FnOnce(&mut Vec<u8>),
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
        out: &mut Vec<u8>,
    ) {
        if let Some(p) = &params {
            if p.as_it_parameters_node().is_some() {
                open(out, b"itblock ");
                send(out);
                self.body(out, body);
                out.push(b')');
                return;
            }
            if let Some(num) = p.as_numbered_parameters_node() {
                open(out, b"numblock ");
                send(out);
                bytes(out, num.maximum().to_string().as_bytes());
                self.body(out, body);
                out.push(b')');
                return;
            }
        }
        let mut args = vec![];
        if !self.block_args(params, &mut args) {
            return self.fallback(node, out);
        }
        open(out, b"block ");
        send(out);
        out.extend_from_slice(&args);
        self.body(out, body);
        out.push(b')');
    }

    /// ` (args ...)` for a block's or lambda's parameters; false for a shape
    /// not reproduced.
    fn block_args(&self, params: Option<Node<'_>>, out: &mut Vec<u8>) -> bool {
        out.extend_from_slice(b" (args");
        if let Some(p) = params {
            let Some(bp) = p.as_block_parameters_node() else {
                return false;
            };
            if let Some(ps) = bp.parameters() {
                // Source order (Ruby fixes the order of the kinds).
                let all = ps
                    .requireds()
                    .iter()
                    .chain(&ps.optionals())
                    .chain(ps.rest())
                    .chain(&ps.posts())
                    .chain(&ps.keywords())
                    .chain(ps.keyword_rest())
                    .chain(ps.block());
                for p in all {
                    // `|a,|` is `|a|` to Parser.
                    if p.as_implicit_rest_node().is_none() && !self.param(&p, out) {
                        return false;
                    }
                }
            }
            for l in &bp.locals() {
                if !self.param(&l, out) {
                    return false;
                }
            }
        }
        out.push(b')');
        true
    }

    /// One Parser argument node; false for a shape not reproduced.
    fn param(&self, n: &Node<'_>, out: &mut Vec<u8>) -> bool {
        let named = |out: &mut Vec<u8>, tag: &[u8], name: Option<ruby_prism::ConstantId<'_>>| {
            out.push(b' ');
            open(out, tag);
            if let Some(name) = name {
                bytes(out, name.as_slice());
            }
        };
        if let Some(p) = n.as_required_parameter_node() {
            named(out, b"arg", Some(p.name()));
        } else if let Some(p) = n.as_optional_parameter_node() {
            named(out, b"optarg", Some(p.name()));
            self.opt(out, Some(p.value()));
        } else if let Some(p) = n.as_rest_parameter_node() {
            named(out, b"restarg", p.name());
        } else if let Some(p) = n.as_required_keyword_parameter_node() {
            named(out, b"kwarg", Some(p.name()));
        } else if let Some(p) = n.as_optional_keyword_parameter_node() {
            named(out, b"kwoptarg", Some(p.name()));
            self.opt(out, Some(p.value()));
        } else if let Some(p) = n.as_keyword_rest_parameter_node() {
            named(out, b"kwrestarg", p.name());
        } else if n.as_no_keywords_parameter_node().is_some() {
            named(out, b"kwnilarg", None);
        } else if let Some(p) = n.as_block_parameter_node() {
            // `&` is `(blockarg nil)`.
            named(out, b"blockarg", None);
            match p.name() {
                Some(name) => bytes(out, name.as_slice()),
                None => out.extend_from_slice(b" nil"),
            }
        } else if let Some(p) = n.as_block_local_variable_node() {
            named(out, b"shadowarg", Some(p.name()));
        } else if let Some(p) = n.as_splat_node() {
            // `*a` inside `|(...)|`.
            let name = match p.expression() {
                None => None,
                Some(e) => match e.as_required_parameter_node() {
                    Some(r) => Some(r.name()),
                    None => return false,
                },
            };
            named(out, b"restarg", name);
        } else if let Some(m) = n.as_multi_target_node() {
            named(out, b"mlhs", None);
            for p in m.lefts().iter().chain(m.rest()).chain(&m.rights()) {
                // `|(a,)|` does not parse with Parser.
                if p.as_implicit_rest_node().is_some() || !self.param(&p, out) {
                    return false;
                }
            }
        } else {
            return false;
        }
        out.push(b')');
        true
    }

    /// A Parser body (` ` and a node, or ` nil`): no statements are nil,
    /// one is that statement, several a `begin`.
    fn body(&self, out: &mut Vec<u8>, body: Option<Node<'_>>) {
        let Some(b) = body else {
            return out.extend_from_slice(b" nil");
        };
        let Some(s) = b.as_statements_node() else {
            return self.opt(out, Some(b));
        };
        let stmts = s.body();
        match stmts.len() {
            0 => out.extend_from_slice(b" nil"),
            1 => self.opt(out, stmts.iter().next()),
            _ => {
                out.extend_from_slice(b" (begin");
                for c in &stmts {
                    self.opt(out, Some(c));
                }
                out.push(b')');
            }
        }
    }

    /// A node kind (or shape) without a dedicated case: its source text.
    fn fallback(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        open(out, b"?");
        bytes(out, node.location().as_slice());
        out.push(b')');
    }

    /// A numeric literal, negated if `neg`.
    fn numeric(&self, node: &Node<'_>, neg: bool, out: &mut Vec<u8>) {
        if let Some(n) = node.as_integer_node() {
            open(out, b"int");
            int_digits(out, &n.value(), neg);
        } else if let Some(n) = node.as_float_node() {
            open(out, b"float");
            float_bits(out, if neg { -n.value() } else { n.value() });
        } else if let Some(n) = node.as_rational_node() {
            open(out, b"rational");
            int_digits(out, &n.numerator(), neg);
            int_digits(out, &n.denominator(), false);
        } else if let Some(n) = node.as_imaginary_node() {
            // `Complex(0, imag)`: grouped by the imaginary part's class and
            // value.
            open(out, b"complex ");
            self.numeric(&n.numeric(), neg, out);
        } else {
            open(out, b"?");
            bytes(out, node.location().as_slice());
        }
        out.push(b')');
    }

    /// A string literal: a `str`, or the `dstr` Parser makes of one that
    /// spans source lines.
    fn string(&self, n: &StringNode<'_>, out: &mut Vec<u8>) {
        let opening = n.opening_loc().map(|l| l.as_slice());
        let kind = match heredoc_kind(opening) {
            Some(b'~') => Lit::Squiggly,
            Some(_) if opening.is_some_and(|o| o.contains(&b'\'')) => Lit::Plain,
            Some(_) => Lit::Interp,
            None => match opening {
                Some(o) if o.starts_with(b"'") || o.starts_with(b"%q") => Lit::Plain,
                _ => Lit::Interp,
            },
        };
        let mut parts = vec![];
        let count = self.str_parts(n.content_loc().as_slice(), n.unescaped(), kind, &mut parts);
        if count == 1 {
            out.extend_from_slice(&parts[1..]);
        } else {
            out.extend_from_slice(b"(dstr");
            out.extend_from_slice(&parts);
            out.push(b')');
        }
    }

    /// The `str` children (each preceded by a space) for a literal's
    /// `content` (raw source) and its `unescaped` value: one per source
    /// line (a `<<~` line keeps its pre-dedent value too, see the module doc).
    fn str_parts(&self, content: &[u8], unescaped: &[u8], kind: Lit, out: &mut Vec<u8>) -> usize {
        if kind == Lit::Regexp && content.is_empty() {
            return 0;
        }
        if self.transcoded && !unescaped.is_ascii() && content.contains(&b'\\') {
            out.extend_from_slice(b" (str?raw");
            bytes(out, content);
            out.push(b')');
            return 1;
        }
        if kind == Lit::Squiggly {
            let lines = |s: &[u8]| s.split_inclusive(|&b| b == b'\n').count();
            if lines(content) > 1 && lines(content) == lines(unescaped) {
                let pairs = content
                    .split_inclusive(|&b| b == b'\n')
                    .zip(unescaped.split_inclusive(|&b| b == b'\n'));
                return pairs.map(|(c, u)| self.str_parts(c, u, kind, out)).sum();
            }
            let pre;
            let pre = if self.stale_heredoc_hash {
                let ws = |s: &[u8]| s.iter().take_while(|&&b| b == b' ' || b == b'\t').count();
                pre = [&content[..ws(content)], &unescaped[ws(unescaped)..]].concat();
                Some(&pre[..]).filter(|p| *p != unescaped)
            } else {
                None
            };
            out.extend_from_slice(b" (str");
            bytes(out, unescaped);
            if let Some(p) = pre {
                bytes(out, p);
            }
            out.push(b')');
            return 1;
        }
        // Raw line ends that split the literal.
        let mut cuts = vec![];
        let mut backslashes = 0;
        for (i, &b) in content.iter().enumerate() {
            if b == b'\n' && i + 1 < content.len() && (kind == Lit::Plain || backslashes % 2 == 0) {
                cuts.push(i + 1);
            }
            // A `\` before CRLF continues the line like one before LF
            // (Parser reads the buffer with CRLF as LF).
            let crlf = b == b'\r' && content.get(i + 1) == Some(&b'\n');
            backslashes = if b == b'\\' {
                backslashes + 1
            } else if crlf {
                backslashes
            } else {
                0
            };
        }
        let piece = |out: &mut Vec<u8>, s: &[u8]| {
            out.extend_from_slice(b" (str");
            bytes(out, s);
            out.push(b')');
        };
        if cuts.is_empty() {
            piece(out, unescaped);
            return 1;
        }
        if !content.contains(&b'\\') || kind == Lit::Regexp {
            let mut start = 0;
            for &c in cuts.iter().chain([&content.len()]) {
                piece(
                    out,
                    &unescaped[start.min(unescaped.len())..c.min(unescaped.len())],
                );
                start = c;
            }
            return cuts.len() + 1;
        }
        // With escapes: each raw line yields its own line end plus the
        // `\n` escapes in it.
        let mut start = 0;
        let mut raw_start = 0;
        for &c in &cuts {
            let mut newlines = 1;
            if kind == Lit::Interp {
                let line = &content[raw_start..c];
                let mut bs = 0;
                for &b in line {
                    if b == b'n' && bs % 2 == 1 {
                        newlines += 1;
                    }
                    bs = if b == b'\\' { bs + 1 } else { 0 };
                }
            }
            let mut end = start;
            while newlines > 0 && end < unescaped.len() {
                if unescaped[end] == b'\n' {
                    newlines -= 1;
                }
                end += 1;
            }
            piece(out, &unescaped[start..end]);
            start = end;
            raw_start = c;
        }
        piece(out, &unescaped[start..]);
        cuts.len() + 1
    }

    /// The children of an interpolated literal.
    fn parts(&self, parts: &ruby_prism::NodeList<'_>, kind: Lit, out: &mut Vec<u8>) {
        for p in parts {
            if let Some(s) = p.as_string_node() {
                if s.opening_loc().is_some() {
                    // An adjacent literal (`"a" "b#{c}"`) is a child node.
                    out.push(b' ');
                    self.string(&s, out);
                } else if kind == Lit::Regexp {
                    let c = s.content_loc().as_slice();
                    self.str_parts(c, c, kind, out);
                } else {
                    self.str_parts(s.content_loc().as_slice(), s.unescaped(), kind, out);
                }
            } else if let Some(e) = p.as_embedded_statements_node() {
                out.extend_from_slice(b" (begin");
                if let Some(st) = e.statements() {
                    for c in &st.body() {
                        self.opt(out, Some(c));
                    }
                }
                out.push(b')');
            } else if let Some(v) = p.as_embedded_variable_node() {
                self.opt(out, Some(v.variable()));
            } else {
                self.opt(out, Some(p));
            }
        }
    }
}

/// A variable's operator assignment: the Parser type, the variable's
/// assignment type, its name, the operator (`op_asgn` only) and the value.
type VarOpAsgn<'pr> = (
    &'static [u8],
    &'static [u8],
    &'pr [u8],
    Option<&'pr [u8]>,
    Node<'pr>,
);

fn var_op_asgn<'pr>(node: &Node<'pr>) -> Option<VarOpAsgn<'pr>> {
    macro_rules! var {
        ($as:ident, $var:literal, op) => {
            node.$as().map(|n| {
                let op = n.binary_operator().as_slice();
                (
                    &b"op_asgn"[..],
                    &$var[..],
                    n.name().as_slice(),
                    Some(op),
                    n.value(),
                )
            })
        };
        ($as:ident, $var:literal, $tag:literal) => {
            node.$as()
                .map(|n| (&$tag[..], &$var[..], n.name().as_slice(), None, n.value()))
        };
    }
    var!(as_local_variable_operator_write_node, b"lvasgn", op)
        .or_else(|| var!(as_local_variable_or_write_node, b"lvasgn", b"or_asgn"))
        .or_else(|| var!(as_local_variable_and_write_node, b"lvasgn", b"and_asgn"))
        .or_else(|| var!(as_instance_variable_operator_write_node, b"ivasgn", op))
        .or_else(|| var!(as_instance_variable_or_write_node, b"ivasgn", b"or_asgn"))
        .or_else(|| var!(as_instance_variable_and_write_node, b"ivasgn", b"and_asgn"))
        .or_else(|| var!(as_class_variable_operator_write_node, b"cvasgn", op))
        .or_else(|| var!(as_class_variable_or_write_node, b"cvasgn", b"or_asgn"))
        .or_else(|| var!(as_class_variable_and_write_node, b"cvasgn", b"and_asgn"))
        .or_else(|| var!(as_global_variable_operator_write_node, b"gvasgn", op))
        .or_else(|| var!(as_global_variable_or_write_node, b"gvasgn", b"or_asgn"))
        .or_else(|| var!(as_global_variable_and_write_node, b"gvasgn", b"and_asgn"))
}

/// `<<~`, `<<-` or `<<` (as `~`, `-`, `<`) for a heredoc opening.
fn heredoc_kind(opening: Option<&[u8]>) -> Option<u8> {
    let o = opening?.strip_prefix(b"<<")?;
    Some(match o.first() {
        Some(&b) if b == b'~' || b == b'-' => b,
        _ => b'<',
    })
}

/// `+ 1`/`- 1.0` (a unary sign, then whitespace, before a numeric literal):
/// Parser lexes it as one numeric literal. Returns the literal.
pub fn signed_numeric<'pr>(call: &ruby_prism::CallNode<'pr>) -> Option<Node<'pr>> {
    let r = call.receiver()?;
    let numeric = r.as_integer_node().is_some()
        || r.as_float_node().is_some()
        || r.as_rational_node().is_some()
        || r.as_imaginary_node().is_some();
    let sign = matches!(call.name().as_slice(), b"-@" | b"+@");
    (numeric
        && sign
        && call.call_operator_loc().is_none()
        && call.arguments().is_none()
        && call.block().is_none()
        && call.location().start() < r.location().start()
        // Parser only folds a sign into an unsigned literal: `- -1` stays
        // `(send (int -1) :-@)`.
        && r.location().as_slice().first().is_some_and(u8::is_ascii_digit))
    .then_some(r)
}

fn int_digits(out: &mut Vec<u8>, v: &ruby_prism::Integer<'_>, negate: bool) {
    let (neg, digits) = v.to_u32_digits();
    // Drop leading zero digits so equal values serialize alike.
    let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
    out.extend_from_slice(if (neg != negate) && len > 0 {
        b" -"
    } else {
        b" +"
    });
    for d in &digits[..len] {
        bytes(out, d.to_string().as_bytes());
    }
}

fn float_bits(out: &mut Vec<u8>, f: f64) {
    // `-0.0.eql?(0.0)`, and both hash alike.
    let f = if f == 0.0 { 0.0 } else { f };
    bytes(out, f.to_bits().to_string().as_bytes());
}

/// Parser's `regopt`: the option letters, sorted and unique.
fn regopt(out: &mut Vec<u8>, closing: &[u8]) {
    let mut opts: Vec<u8> = closing.get(1..).unwrap_or(&[]).to_vec();
    opts.sort_unstable();
    opts.dedup();
    out.extend_from_slice(b" (regopt");
    bytes(out, &opts);
    out.push(b')');
}

#[cfg(test)]
mod tests {
    use super::signed_numeric;

    /// Whether the first statement of `src`, a call, folds as a signed literal.
    fn folds(src: &str) -> bool {
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let stmt = program.statements().body().iter().next().unwrap();
        signed_numeric(&stmt.as_call_node().unwrap()).is_some()
    }

    #[test]
    fn folds_a_sign_into_an_unsigned_literal() {
        assert!(folds("- 1"));
        assert!(folds("+ 1.5"));
        assert!(folds("- 2r"));
    }

    /// Whether the last two statements of `a` and `b` (one per line, in a
    /// method, where `yield` is valid) serialize alike.
    fn same(a: &str, b: &str) -> bool {
        let src = format!("def m\n{a}\n{b}\nend\n");
        let parse = ruby_prism::parse(src.as_bytes());
        assert!(parse.errors().next().is_none(), "{src}");
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let def = program.statements().body().iter().next().unwrap();
        let def = def.as_def_node().unwrap();
        let stmts = def.body().unwrap();
        let body: Vec<_> = stmts.as_statements_node().unwrap().body().iter().collect();
        let [.., x, y] = &body[..] else {
            panic!("{src}");
        };
        super::parser_sexp(src.as_bytes(), x) == super::parser_sexp(src.as_bytes(), y)
    }

    /// Expectations from upstream (`==` of the Parser nodes, alike for
    /// parser_whitequark and parser_prism).
    #[test]
    fn structural_equality_matches_parser() {
        let equal = [
            ("foo { 1 }", "foo do 1 end"),
            ("foo { 1 }", "foo {  1  }"),
            ("foo { |x| x }", "foo do |x| x end"),
            ("foo { |x| }", "foo { |x,| }"),
            ("foo { || }", "foo { }"),
            ("foo { |a; b| }", "foo { |a;b| }"),
            ("foo { |(a, *b), c| }", "foo {|(a,*b),c|}"),
            (
                "foo { |a = 1, *r, k:, o: 2, **kw, &blk| }",
                "foo {|a=1,*r,k:,o:2,**kw,&blk|}",
            ),
            ("foo { _1 + _2 }", "foo {  _1 + _2 }"),
            ("foo { it }", "foo {  it  }"),
            ("foo { it }", "foo do it end"),
            ("a.b { |x| x }.c", "a.b do |x| x end.c"),
            ("->(x) { x }", "lambda { |x| x }"),
            ("-> { 1 }", "lambda { 1 }"),
            ("-> do 1 end", "-> { 1 }"),
            ("-> { _1 }", "lambda { _1 }"),
            ("super { 1 }", "super do 1 end"),
            ("super(1) { }", "super(1) do end"),
            ("a ? b : c", "if a then b else c end"),
            ("b if a", "if a; b; end"),
            ("b unless a", "if a; else b; end"),
            ("unless a; b; else c; end", "if a; c; else b; end"),
            (
                "if a; b; elsif c; d; end",
                "if a; b; else; if c; d; end; end",
            ),
            ("x if /x/", "if /x/ then x end"),
            ("!a", "not a"),
            ("a && b", "a and b"),
            ("case x; when 1 then a; b; end", "case x; when 1; a; b; end"),
            ("case a; when 1; end", "case a; when 1; else; end"),
            ("while a; b; end", "b while a"),
            ("until a; b; end", "b until a"),
            ("begin; a; b; end", "begin a; b end"),
            ("yield(1)", "yield 1"),
            ("loop { break 1, 2 }", "loop do break 1, 2 end"),
            ("return if a", "if a then return end"),
            ("x = 1; x += 1", "x  +=  1"),
            ("@x ||= 1", "@x  ||=  1"),
        ];
        for (a, b) in equal {
            assert!(same(a, b), "{a} == {b}");
        }
        let different = [
            ("foo { |x| x }", "foo { |y| y }"),
            ("foo { |x| }", "foo { |x; y| }"),
            ("foo { |(a)| }", "foo { |a| }"),
            ("foo { |a = 1| }", "foo { |a = 2| }"),
            ("foo { |&| }", "foo { |&b| }"),
            ("foo { |**nil| }", "foo { |**| }"),
            ("foo { _1 }", "foo { _2 }"),
            ("foo { _2 }", "foo { |a, b| }"),
            ("foo { it }", "foo { |it| it }"),
            ("foo { it.a }", "foo { it.b }"),
            ("a&.b { }", "a.b { }"),
            ("foo { begin; a; end }", "foo { a }"),
            ("super { }", "super() { }"),
            ("if a; b; elsif c; d; end", "a ? b : (c ? d : nil)"),
            ("if a then end", "a ? nil : nil"),
            ("if a; nil; end", "if a; end"),
            ("if a...b then end", "if a..b then end"),
            ("begin; a; b; end", "(a; b)"),
            ("begin; a; end", "a"),
            ("begin; b; end while a", "b while a"),
            ("return 1, 2", "return [1, 2]"),
            ("return nil", "return"),
            ("loop { next }", "loop { next() }"),
            ("yield [1]", "yield 1"),
            ("super", "super()"),
            ("x = 1; x += 1", "x -= 1"),
            ("x = 1; x += 1", "x = x + 1"),
            ("@x ||= 1", "@x &&= 1"),
        ];
        for (a, b) in different {
            assert!(!same(a, b), "{a} != {b}");
        }
    }

    #[test]
    fn keeps_a_sign_before_a_signed_literal() {
        // Parser: (send (int -1) :-@), (send (float -1.0) :-@).
        assert!(!folds("- -1"));
        assert!(!folds("- -1.0"));
        assert!(!folds("+ -1"));
        assert!(!folds("-(1)"));
    }
}
