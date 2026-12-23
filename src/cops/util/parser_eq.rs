//! Parser node equality over Prism: a Parser-shaped serialization of a node
//! (`type` and `children`, not locations), so that two Prism nodes
//! serialize alike exactly when the Parser nodes upstream builds for them
//! are equal.
//!
//! Parser shapes reproduced: a call (`super`, `zsuper`) with a literal block
//! (or a `->` lambda, as `(send nil :lambda)`) is a `block` of the call, its
//! `args` (`|a,|` is `|a|`, destructuring `mlhs` with splats) and body, a
//! `numblock` with the highest numbered parameter, or an `itblock` (see
//! below); a body of several statements is a `begin`, an empty one nil;
//! `if`, `elsif`, `unless` (branches swapped), modifiers and the ternary are
//! all `if`; `a:` shorthand values are their variable or call;
//! `while`/`until` and their modifiers (`begin ... end while` is
//! `while_post` of a `kwbegin`), `case`/`when`, `case`/`in` (`case_match`,
//! `in_pattern` with `if_guard`/`unless_guard`, an empty `else` is
//! `empty_else`) and `in`/`=>` (`match_pattern_p`, `match_pattern`) with
//! their patterns (`match_var`, `pin`, `match_alt`, `match_as`,
//! `match_rest`, `match_nil_pattern`, `array_pattern` (with `_with_tail` for
//! `a,`), `find_pattern`, `hash_pattern`, `const_pattern`; values as
//! themselves), `begin`/`end` (`kwbegin`) and bodies with
//! `rescue`/`else`/`ensure` (`(ensure (rescue body (resbody exceptions
//! target body)... else) ensure_body)`, exceptions an `array`), the `rescue`
//! modifier, `yield`, `return`, `next`, `break`, multiple assignments
//! (`masgn` of an `mlhs` of `lvasgn`/`casgn`/`(send recv :b=)`/
//! `(send recv :[]= args)`/`mlhs`/`splat` targets; `a, = 1` has no rest),
//! operator assignments of variables, constants, attributes and indexes
//! (`op_asgn`, `or_asgn`, `and_asgn` of `lvasgn`/`casgn`/`(send recv :b)`/
//! `(send recv :[] args)`), flip-flops and `match_current_line` (Prism
//! already applies Parser's `check_condition` rewrites); infix `=~` on a
//! static regexp is `match_with_lvasgn`, `&blk` is a Parser argument,
//! parentheses are `begin`, a string literal spanning source lines is a
//! `dstr` of one `str` per line (a line continuation `\` inside an
//! interpolating literal does not split), `__FILE__`/`__LINE__` are
//! `str`/`int` literals, `__ENCODING__` is `Encoding::UTF_8`, `- 1` is
//! `(int -1)` under parser_whitequark (`fold_signed_numeric`; under a
//! postfix chain too, `- 1.abs` is `(send (int -1) :abs)`), `-0.0` equals
//! `0.0` (as `Float#eql?`/`#hash` treat them), simple variable and constant
//! assignments (also `A::B = 1`) are `*asgn` nodes, `def`/`defs` have
//! their `args` (`def f()` is `def f`) and body. Node kinds without a
//! dedicated case (`class`, `for`, ...), a `begin` with `else` but no
//! `rescue` (no Parser node), and a pattern, parameter or target of a shape
//! not listed compare by Prism kind, children and the layout- and
//! comment-free text between them (`generic`). A source-text fallback
//! (an opaque block, a `generic` node whose children it cannot place) also
//! holds what its text leaves out: the line of each `__LINE__` (Parser's
//! `int`) and each heredoc's body, so it never merges nodes Parser tells
//! apart that way.
//!
//! An `it` block is an `itblock` with `(lvar :it)` under Prism's
//! translation for Ruby 3.4+ (`it_blocks`), else the `block` with `(args)`
//! and `(send nil :it)` that parser_whitequark and the Parser33 translation
//! build (equal to `proc { it() }` there). Likewise `_1` makes a
//! `numblock` from Ruby 2.7 (`numblock`), and below a `block` with `(args)`
//! whose `_1` is a method call.
//!
//! `stale_heredoc_hash` reproduces a parser_whitequark quirk for `eql?`/
//! `hash` based grouping (`group_by`, `uniq`): Parser dedents a `<<~`
//! heredoc's `str` children in place after the node computed its cached
//! `hash`, so such a node only groups with one whose content was the same
//! both before and after the dedent.

use super::literal_block;
use ruby_prism::{ArgumentsNode, Node, StringNode, Visit};

/// How to serialize: the source, the file path `__FILE__` stands for
/// (`None` compares `__FILE__` by its source text) and the heredoc quirk.
pub struct ParserEq<'a> {
    pub src: &'a [u8],
    pub file_path: Option<&'a [u8]>,
    /// parser_whitequark lexes `- 1` as one literal (Prism's translation
    /// keeps the `-@` send).
    pub fold_signed_numeric: bool,
    /// The Parser gem below Ruby 3.3 folds an interpolation of plain strings
    /// (`/#{"a"}/`) into a static regexp, so infix `=~` on it is a
    /// `match_with_lvasgn` (parser_whitequark and target < 3.3).
    pub legacy_static_regexp: bool,
    /// Prism's translation for Ruby 3.4+ ([`parser_it_blocks`]): a block
    /// reading `it` is an `itblock` and `it` an `lvar`. Otherwise (the
    /// Parser gem, or the translation below 3.4) it is a `block` with
    /// `(args)` and `(send nil :it)`, like an explicit `it()`.
    pub it_blocks: bool,
    pub stale_heredoc_hash: bool,
    /// The source is neither UTF-8 nor binary, so Parser sees it transcoded
    /// to UTF-8: a literal non-ASCII character changes bytes, a byte from an
    /// escape (`"\xE9"`) does not. Prism's values hold both as source bytes,
    /// so a one-line `"..."`/`'...'` value is rebuilt from its source
    /// re-encoded to UTF-8 (`"é" == "\u00e9"`, `"é" != "\xE9"`), and other
    /// non-ASCII values whose source has an escape are compared by their
    /// source text.
    pub transcoded: bool,
    /// A block reading `_1` is a `numblock` (Ruby 2.7 on); else it is a
    /// `block` with empty `(args)` and its `_1` a method call.
    pub numblock: bool,
}

/// Parser's view of a block's parameters: its type and `arguments`.
#[derive(PartialEq)]
pub enum BlockParams {
    /// A `block`'s `args` node, serialized.
    Args(Vec<u8>),
    /// A `numblock` with its highest numbered parameter.
    Num(u8),
    /// An `itblock` (see `it_blocks`).
    It,
}

/// Whether upstream builds `itblock`s for `config`: [`Config::it_block`]
/// (a Prism engine with target Ruby 3.4 or later).
///
/// [`Config::it_block`]: crate::config::Config::it_block
pub fn parser_it_blocks(config: &crate::config::Config) -> bool {
    config.it_block()
}

/// Parser `==` for nodes of `src` (`__FILE__` by source text).
pub fn parser_sexp(src: &[u8], node: &Node<'_>) -> Vec<u8> {
    ParserEq::plain(src).sexp(node)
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

impl<'a> ParserEq<'a> {
    /// Parser node `==` in `src`, without a file's configuration (see
    /// [`parser_sexp`]).
    pub fn plain(src: &'a [u8]) -> ParserEq<'a> {
        ParserEq {
            src,
            file_path: None,
            fold_signed_numeric: false,
            legacy_static_regexp: false,
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
        }
    }

    /// Parser node `==` in `file`.
    pub fn for_file(file: &'a crate::cops::FileContext<'_>) -> ParserEq<'a> {
        let encoding = file.source.encoding();
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let target = file.config.target_ruby_version();
        ParserEq {
            src: &file.source.raw,
            file_path: Some(file.path.as_os_str().as_encoded_bytes()),
            fold_signed_numeric: whitequark,
            legacy_static_regexp: whitequark && target < 3.3,
            it_blocks: parser_it_blocks(file.config),
            stale_heredoc_hash: false,
            transcoded: !encoding.is_binary() && encoding.name != "UTF-8",
            numblock: target >= 2.7,
        }
    }

    /// Whether `node`, an `if` or `unless` of any form, has a branch equal
    /// to its condition. rubocop-ast's `in_macro_scope?` looks for a node
    /// among the branches of its parent by `==` (`(if _condition <%0 _>)`),
    /// so it takes such a condition for a branch: in `if private then
    /// private end` both are access modifiers.
    pub fn condition_is_branch(&self, node: &Node<'_>) -> bool {
        let (condition, statements, other) = if let Some(x) = node.as_if_node() {
            (x.predicate(), x.statements(), x.subsequent())
        } else if let Some(x) = node.as_unless_node() {
            let other = x.else_clause().map(|e| e.as_node());
            (x.predicate(), x.statements(), other)
        } else {
            return false;
        };
        // An `else`'s body, or an `elsif`.
        let other = other.and_then(|o| match o.as_else_node() {
            Some(e) => e.statements().map(|s| s.as_node()),
            None => Some(o),
        });
        [statements.map(|s| s.as_node()), other]
            .into_iter()
            .flatten()
            .any(|branch| self.equals_body(&condition, branch))
    }

    pub fn sexp(&self, node: &Node<'_>) -> Vec<u8> {
        let mut out = vec![];
        self.sx(node, &mut out);
        out
    }

    /// Parser node `==` (`children == other.children`) of `a` and `b`, where
    /// [`Self::sexp`] gives `eql?`/`hash` grouping. The two differ only for
    /// `complex` literals: `Complex#==` compares imaginary parts as doubles
    /// when either is a Float (`1i == 1.0i`, `0.1ri == 0.1i`), else exactly
    /// (`1ri == 1i`). That `==` is not transitive, so no serialization
    /// reproduces it: the sexps are compared pairwise instead.
    pub fn equal(&self, a: &Node<'_>, b: &Node<'_>) -> bool {
        let (a, b) = (self.sexp(a), self.sexp(b));
        a == b || complex_eq_sexps(&a, &b)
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

    fn sx(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        if let Some(n) = node.as_local_variable_read_node() {
            let name = n.name().as_slice();
            // Before numbered parameters, `_1` is a method call.
            if !self.numblock && matches!(name, [b'_', b'1'..=b'9']) {
                open(out, b"send nil");
            } else {
                open(out, b"lvar");
            }
            bytes(out, name);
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
        } else if let Some(folded) = self.folded_sign_chain(node) {
            out.extend_from_slice(&folded);
            return;
        } else if node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
        {
            self.numeric(node, false, out);
            return;
        } else if node.as_source_line_node().is_some() {
            open(out, b"int +");
            bytes(out, self.line(node).to_string().as_bytes());
        } else if node.as_it_local_variable_read_node().is_some() {
            // `it` in a parameterless block (see `it_blocks`).
            if self.it_blocks {
                open(out, b"lvar");
            } else {
                out.extend_from_slice(b"(send nil");
            }
            bytes(out, b"it");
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
            self.symbol(&n, out);
            return;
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
            if let Some(blk) = literal_block(&n) {
                let mut head = vec![];
                self.call(&n, &mut head);
                head.push(b')');
                if !self.block(head, blk.parameters(), blk.body(), out) {
                    open(out, b"block?");
                    bytes(out, node.location().as_slice());
                    self.hidden(node, out);
                }
            } else if self.match_with_lvasgn(&n) {
                // Parser's `match_op`: infix `=~` on a static regexp.
                open(out, b"match_with_lvasgn");
                self.opt(out, n.receiver());
                for a in parser_args(n.arguments(), n.block()) {
                    self.opt(out, Some(a));
                }
            } else {
                self.call(&n, out);
            }
        } else if let Some(n) = node.as_if_node() {
            // `if`/`elsif`/ternary/modifier: `(if cond then else)`.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            self.stmts(out, n.statements());
            match n.subsequent() {
                None => out.extend_from_slice(b" nil"),
                Some(e) => match e.as_else_node() {
                    Some(e) => self.stmts(out, e.statements()),
                    None => self.opt(out, Some(e)),
                },
            }
        } else if let Some(n) = node.as_unless_node() {
            // `unless c; a; else b; end` is `(if c b a)`.
            open(out, b"if");
            self.opt(out, Some(n.predicate()));
            match n.else_clause() {
                None => out.extend_from_slice(b" nil"),
                Some(e) => self.stmts(out, e.statements()),
            }
            self.stmts(out, n.statements());
        } else if let Some(n) = node.as_match_write_node() {
            // `/(?<a>x)/ =~ y`: the call (`match_with_lvasgn`).
            return self.sx(&n.call().as_node(), out);
        } else if let Some(n) = node.as_implicit_node() {
            // `{a:}` / `foo(a:)`: the value is the variable read or call.
            return self.sx(&n.value(), out);
        } else if let Some(n) = node.as_yield_node() {
            open(out, b"yield");
            self.args(out, n.arguments());
        } else if let Some(n) = node.as_return_node() {
            open(out, b"return");
            self.args(out, n.arguments());
        } else if let Some(n) = node.as_break_node() {
            open(out, b"break");
            self.args(out, n.arguments());
        } else if let Some(n) = node.as_next_node() {
            open(out, b"next");
            self.args(out, n.arguments());
        } else if let Some(n) = node.as_super_node() {
            let mut head = b"(super".to_vec();
            for a in parser_args(n.arguments(), n.block()) {
                self.opt(&mut head, Some(a));
            }
            head.push(b')');
            match n.block().and_then(|b| b.as_block_node()) {
                None => {
                    out.extend_from_slice(&head);
                    return;
                }
                Some(b) => {
                    if self.block(head, b.parameters(), b.body(), out) {
                        return;
                    }
                    open(out, b"block?");
                    bytes(out, node.location().as_slice());
                    self.hidden(node, out);
                }
            }
        } else if let Some(n) = node.as_forwarding_super_node() {
            match n.block() {
                None => {
                    out.extend_from_slice(b"(zsuper)");
                    return;
                }
                Some(b) => {
                    if self.block(b"(zsuper)".to_vec(), b.parameters(), b.body(), out) {
                        return;
                    }
                    open(out, b"block?");
                    bytes(out, node.location().as_slice());
                    self.hidden(node, out);
                }
            }
        } else if let Some(n) = node.as_begin_node() {
            if n.else_clause().is_some() && n.rescue_clause().is_none() {
                // `else` without `rescue` does not parse with Parser.
                return self.generic(node, out);
            }
            let clauses = n.rescue_clause().is_some() || n.ensure_clause().is_some();
            if n.begin_keyword_loc().is_none() {
                // A body with `rescue`/`ensure` (of a block, `def`, ...).
                if !clauses {
                    return self.generic(node, out);
                }
                return self.rescue_ensure(&n, out);
            }
            open(out, b"kwbegin");
            if clauses {
                out.push(b' ');
                self.rescue_ensure(&n, out);
            } else if let Some(s) = n.statements() {
                for c in &s.body() {
                    self.opt(out, Some(c));
                }
            }
        } else if let Some(n) = node.as_lambda_node() {
            // RuboCop's builder: `->` is `(send nil :lambda)`.
            if !self.block(
                b"(send nil 6:lambda)".to_vec(),
                n.parameters(),
                n.body(),
                out,
            ) {
                open(out, b"lambda?");
                bytes(out, node.location().as_slice());
            }
        } else if let Some(n) = node.as_block_argument_node() {
            open(out, b"block_pass");
            self.opt(out, n.expression());
        } else if let Some(n) = node.as_array_node() {
            open(out, b"array");
            // A `%w`/`%i` element has no opening of its own, so `string`
            // would read its escapes as a `"..."`'s: in a transcoded file an
            // escaped non-ASCII one keeps comparing its source text.
            let words = n.opening_loc().is_some_and(|o| {
                o.as_slice().starts_with(b"%w") || o.as_slice().starts_with(b"%i")
            });
            for e in &n.elements() {
                let raw = e.as_string_node().filter(|s| {
                    words
                        && self.transcoded
                        && !s.unescaped().is_ascii()
                        && s.content_loc().as_slice().contains(&b'\\')
                });
                // A `%I` element interpolates like a `:"..."`.
                let isym = e.as_symbol_node().filter(|y| {
                    self.transcoded
                        && !y.unescaped().is_ascii()
                        && n.opening_loc()
                            .is_some_and(|o| o.as_slice().starts_with(b"%I"))
                });
                if let Some(s) = raw {
                    out.extend_from_slice(b" (str?raw");
                    bytes(out, s.content_loc().as_slice());
                    bytes(out, s.unescaped());
                    out.push(b')');
                } else if let Some(y) = isym {
                    let content = y.content_loc().as_slice();
                    match self.transcoded_value(content, Lit::Interp) {
                        Some(v) => {
                            out.extend_from_slice(b" (sym");
                            bytes(out, &v);
                        }
                        None => {
                            out.extend_from_slice(b" (sym?raw");
                            bytes(out, content);
                            bytes(out, y.unescaped());
                        }
                    }
                    out.push(b')');
                } else {
                    self.opt(out, Some(e));
                }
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
                self.body_node(out, w.statements().map(|s| s.as_node()));
                out.push(b')');
            }
            self.body_node(
                out,
                n.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
        } else if let Some(n) = node.as_case_match_node() {
            let mut buf = vec![];
            if !self.case_match(&n, &mut buf) {
                return self.generic(node, out);
            }
            out.extend(buf);
            return;
        } else if let Some(n) = node.as_match_predicate_node() {
            let mut buf = b"(match_pattern_p".to_vec();
            self.opt(&mut buf, Some(n.value()));
            if !self.pattern(&n.pattern(), &mut buf) {
                return self.generic(node, out);
            }
            out.extend(buf);
        } else if let Some(n) = node.as_match_required_node() {
            let mut buf = b"(match_pattern".to_vec();
            self.opt(&mut buf, Some(n.value()));
            if !self.pattern(&n.pattern(), &mut buf) {
                return self.generic(node, out);
            }
            out.extend(buf);
        } else if let Some(n) = node.as_while_node() {
            // `begin ... end while c` is `(while_post c (kwbegin ...))`.
            open(
                out,
                if n.is_begin_modifier() {
                    b"while_post"
                } else {
                    b"while"
                },
            );
            self.opt(out, Some(n.predicate()));
            self.body_node(out, n.statements().map(|s| s.as_node()));
        } else if let Some(n) = node.as_until_node() {
            open(
                out,
                if n.is_begin_modifier() {
                    b"until_post"
                } else {
                    b"until"
                },
            );
            self.opt(out, Some(n.predicate()));
            self.body_node(out, n.statements().map(|s| s.as_node()));
        } else if let Some(n) = node.as_rescue_modifier_node() {
            // `(rescue expr (resbody nil nil rescue) nil)`.
            open(out, b"rescue");
            self.opt(out, Some(n.expression()));
            out.extend_from_slice(b" (resbody nil nil");
            self.opt(out, Some(n.rescue_expression()));
            out.extend_from_slice(b") nil");
        } else if let Some(n) = node.as_multi_write_node() {
            let mut buf = b"(masgn (mlhs".to_vec();
            if !self.targets(&n.lefts(), n.rest(), &n.rights(), &mut buf) {
                return self.generic(node, out);
            }
            buf.push(b')');
            self.opt(&mut buf, Some(n.value()));
            out.extend(buf);
        } else if let Some(n) = node.as_constant_path_write_node() {
            self.casgn(&n.target(), out);
            self.opt(out, Some(n.value()));
        } else if let Some((tag, target, op, value)) = self.op_asgn(node) {
            // `A += 1` is `(op_asgn (casgn nil :A) :+ (int 1))`, `a.b ||= 1`
            // `(or_asgn (send (send nil :a) :b) (int 1))`.
            open(out, tag);
            out.push(b' ');
            out.extend(target);
            if let Some(op) = op {
                bytes(out, op);
            }
            self.opt(out, Some(value));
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
        } else if let Some(n) = node.as_def_node().filter(|n| {
            // Parser's `args` for the parameters (none is `(args)`, with or
            // without `()`); others compare generically.
            n.parameters()
                .is_none_or(|ps| self.params(&ps, &mut vec![]))
        }) {
            // `(def :f (args ...) body)`, `(defs recv :f (args ...) body)`;
            // an endless body is the same body, a `rescue` one a `rescue`.
            match n.receiver() {
                Some(r) => {
                    open(out, b"defs");
                    // `def (a).b` is `(defs (send nil :a) ...)`.
                    let r = r
                        .as_parentheses_node()
                        .and_then(|p| p.body())
                        .and_then(|b| match b.as_statements_node() {
                            Some(s) if s.body().len() == 1 => s.body().iter().next(),
                            Some(_) => None,
                            None => Some(b),
                        })
                        .unwrap_or(r);
                    self.opt(out, Some(r));
                }
                None => open(out, b"def"),
            }
            bytes(out, n.name().as_slice());
            out.extend_from_slice(b" (args");
            if let Some(ps) = n.parameters() {
                self.params(&ps, out);
            }
            out.push(b')');
            self.body_node(out, n.body());
        } else if let Some(n) = node.as_defined_node() {
            open(out, b"defined?");
            self.opt(out, Some(n.value()));
        } else {
            return self.generic(node, out);
        }
        out.push(b')');
    }

    /// The 1-based source line `node` starts on.
    fn line(&self, node: &Node<'_>) -> usize {
        1 + self.src[..node.location().start() as usize]
            .iter()
            .filter(|&&b| b == b'\n')
            .count()
    }

    /// What a source-text fallback's text leaves out but its Parser node
    /// holds: the line of each `__LINE__` and each heredoc's body.
    fn hidden(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        Hidden { eq: self, out }.visit(node);
    }

    /// Any other node kind: its Prism kind, then its source with each direct
    /// child replaced by the child's serialization and the text between
    /// children kept without whitespace, `;` and line continuations (so
    /// layout-only differences compare equal; text holding a comment is kept
    /// as is). A bare regexp condition, or children that overlap or run out
    /// of order, fall back to the node's raw source text. This can miss an equality Parser sees (when
    /// Prism kinds or keywords differ) but never reports a false one.
    fn generic(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        struct Kids<'pr> {
            depth: usize,
            kids: Vec<Node<'pr>>,
        }
        impl<'pr> Visit<'pr> for Kids<'pr> {
            fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
                if self.depth == 1 {
                    self.kids.push(node);
                }
                self.depth += 1;
            }
            fn visit_branch_node_leave(&mut self) {
                self.depth -= 1;
            }
            fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
                if self.depth == 1 {
                    self.kids.push(node);
                }
            }
        }
        // `then` (and `do` after a loop condition) is optional syntax, and
        // Parser drops comments. Text between children is code outside any
        // literal (a heredoc body here is its child's too), so a `#` starts
        // a comment (or a child's `#{`, the same in both).
        fn gap(text: &[u8], drop_do: bool, body: &mut Vec<u8>) {
            let kept: Vec<u8> = text
                .split(|&b| b == b'\n')
                .flat_map(|line| line.split(|&b| b == b'#').next().unwrap_or_default())
                .copied()
                .collect::<Vec<u8>>()
                .split(|b| matches!(b, b' ' | b'\t' | b'\r' | b';' | b'\\' | 0x0b | 0x0c))
                .filter(|w| *w != b"then" && !(drop_do && *w == b"do"))
                .flatten()
                .copied()
                .collect();
            if !kept.is_empty() {
                bytes(body, &kept);
            }
        }
        let loc = node.location();
        let (start, end) = (loc.start() as usize, loc.end() as usize);
        let mut k = Kids {
            depth: 0,
            kids: vec![],
        };
        k.visit(node);
        k.kids.sort_by_key(|c| c.location().start());
        let drop_do = node.as_while_node().is_some()
            || node.as_until_node().is_some()
            || node.as_for_node().is_some();
        let mut body = vec![];
        let mut cursor = start;
        // `if /a b/` (a `MatchLastLineNode`) keeps its raw text: its
        // whitespace is regexp content.
        let mut ok = node.as_match_last_line_node().is_none();
        for c in &k.kids {
            let (cs, ce) = (c.location().start() as usize, c.location().end() as usize);
            if cs < cursor || ce > end {
                ok = false;
                break;
            }
            gap(&self.src[cursor..cs], drop_do, &mut body);
            body.push(b' ');
            self.sx(c, &mut body);
            cursor = ce;
        }
        open(
            out,
            format!("{:?}", std::mem::discriminant(node)).as_bytes(),
        );
        if ok {
            gap(&self.src[cursor..end], drop_do, &mut body);
            out.extend_from_slice(&body);
        } else {
            out.extend_from_slice(b" ?");
            bytes(out, loc.as_slice());
            self.hidden(node, out);
        }
        out.push(b')');
    }

    /// Parser's `block`/`numblock`/`itblock` for a literal block or lambda,
    /// opened by the serialized `head` (its call). False, writing nothing,
    /// for parameter kinds not reproduced.
    fn block(
        &self,
        head: Vec<u8>,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
        out: &mut Vec<u8>,
    ) -> bool {
        let Some(params) = self.try_block_params(params.as_ref()) else {
            return false;
        };
        match params {
            // `(itblock call :it body)`.
            BlockParams::It => {
                open(out, b"itblock ");
                out.extend_from_slice(&head);
                bytes(out, b"it");
            }
            BlockParams::Num(max) => {
                open(out, b"numblock ");
                out.extend_from_slice(&head);
                bytes(out, max.to_string().as_bytes());
            }
            BlockParams::Args(args) => {
                open(out, b"block ");
                out.extend_from_slice(&head);
                out.extend_from_slice(&args);
            }
        }
        self.body_node(out, body);
        out.push(b')');
        true
    }

    /// Parser's type and `arguments` of a block (or lambda) with these
    /// Prism parameters. A shape not reproduced gives `Args` of its source
    /// text.
    pub fn block_params(&self, params: Option<Node<'_>>) -> BlockParams {
        self.try_block_params(params.as_ref()).unwrap_or_else(|| {
            let mut out = b"(args?".to_vec();
            bytes(
                &mut out,
                params.map_or(&[][..], |p| p.location().as_slice()),
            );
            out.push(b')');
            BlockParams::Args(out)
        })
    }

    fn try_block_params(&self, params: Option<&Node<'_>>) -> Option<BlockParams> {
        // An `it` block below 3.4 and a `_1` block below 2.7 are `block`s
        // with empty `(args)`.
        let empty = || BlockParams::Args(b" (args)".to_vec());
        if let Some(p) = params {
            if p.as_it_parameters_node().is_some() {
                return Some(if self.it_blocks {
                    BlockParams::It
                } else {
                    empty()
                });
            }
            if let Some(num) = p.as_numbered_parameters_node() {
                return Some(if self.numblock {
                    BlockParams::Num(num.maximum())
                } else {
                    empty()
                });
            }
        }
        let mut out = vec![];
        self.block_args(params, &mut out)
            .then_some(BlockParams::Args(out))
    }

    /// A Parser body (`nil`, one statement, or a `begin` of several) of a
    /// block, branch or clause.
    pub fn body_sexp(&self, body: Option<Node<'_>>) -> Vec<u8> {
        let mut out = vec![];
        self.body_node(&mut out, body);
        out.remove(0);
        out
    }

    /// [`Self::equal`] of a node and a Parser body ([`Self::body_sexp`]).
    pub fn equals_body(&self, node: &Node<'_>, body: Node<'_>) -> bool {
        let (a, b) = (self.sexp(node), self.body_sexp(Some(body)));
        a == b || complex_eq_sexps(&a, &b)
    }

    /// A Parser assignment target (`for` variable, multiple assignment,
    /// `rescue => x`): `(lvasgn :a)`, `(mlhs ...)`, ...; Prism kind and text
    /// (`generic`) for a shape not reproduced.
    pub fn target_sexp(&self, n: &Node<'_>) -> Vec<u8> {
        let mut out = vec![];
        if !self.target(n, &mut out) {
            out.clear();
            self.generic(n, &mut out);
        }
        out
    }

    /// ` (args ...)` for a block's or lambda's parameters; false for a shape
    /// not reproduced.
    fn block_args(&self, params: Option<&Node<'_>>, out: &mut Vec<u8>) -> bool {
        out.extend_from_slice(b" (args");
        if let Some(p) = params {
            let Some(bp) = p.as_block_parameters_node() else {
                return false;
            };
            if let Some(ps) = bp.parameters()
                && !self.params(&ps, out)
            {
                return false;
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

    /// A method's or block's parameters as Parser `args` children, in source
    /// order (Ruby fixes the order of the kinds); false for a shape not
    /// reproduced.
    fn params(&self, ps: &ruby_prism::ParametersNode<'_>, out: &mut Vec<u8>) -> bool {
        ps.requireds()
            .iter()
            .chain(&ps.optionals())
            .chain(ps.rest())
            .chain(&ps.posts())
            .chain(&ps.keywords())
            .chain(ps.keyword_rest())
            .chain(ps.block())
            // `|a,|` is `|a|` to Parser.
            .all(|p| p.as_implicit_rest_node().is_some() || self.param(&p, out))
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
        } else if n.as_forwarding_parameter_node().is_some() {
            named(out, b"forward_arg", None);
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
    fn body_node(&self, out: &mut Vec<u8>, body: Option<Node<'_>>) {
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

    /// The `rescue`/`ensure` node of a `begin` (or body) that has one:
    /// `(ensure (rescue body resbody... else) ensure_body)`, without the
    /// layers it lacks.
    fn rescue_ensure(&self, n: &ruby_prism::BeginNode<'_>, out: &mut Vec<u8>) {
        let mut inner = vec![];
        self.body_node(&mut inner, n.statements().map(|s| s.as_node()));
        if let Some(r) = n.rescue_clause() {
            let mut buf = b" (rescue".to_vec();
            buf.extend(inner);
            let mut clause = Some(r);
            while let Some(r) = clause {
                buf.extend_from_slice(b" (resbody");
                if r.exceptions().is_empty() {
                    buf.extend_from_slice(b" nil");
                } else {
                    buf.extend_from_slice(b" (array");
                    for e in &r.exceptions() {
                        self.opt(&mut buf, Some(e));
                    }
                    buf.push(b')');
                }
                match r.reference() {
                    Some(t) => {
                        buf.push(b' ');
                        if !self.target(&t, &mut buf) {
                            return self.generic(&n.as_node(), out);
                        }
                    }
                    None => buf.extend_from_slice(b" nil"),
                }
                self.body_node(&mut buf, r.statements().map(|s| s.as_node()));
                buf.push(b')');
                clause = r.subsequent();
            }
            self.body_node(
                &mut buf,
                n.else_clause()
                    .and_then(|e| e.statements())
                    .map(|s| s.as_node()),
            );
            buf.push(b')');
            inner = buf;
        }
        match n.ensure_clause() {
            Some(e) => {
                open(out, b"ensure");
                out.extend(inner);
                self.body_node(out, e.statements().map(|s| s.as_node()));
                out.push(b')');
            }
            None => out.extend_from_slice(&inner[1..]),
        }
    }

    /// An assignment target (of a multiple assignment or `rescue => x`):
    /// `(lvasgn :a)`, `(casgn nil :A)`, `(send recv :b=)`, `(mlhs ...)`,
    /// `(splat ...)`. False for a shape not reproduced.
    fn target(&self, n: &Node<'_>, out: &mut Vec<u8>) -> bool {
        let named = |out: &mut Vec<u8>, tag: &[u8], name: &[u8]| {
            open(out, tag);
            bytes(out, name);
            out.push(b')');
        };
        if let Some(t) = n.as_local_variable_target_node() {
            named(out, b"lvasgn", t.name().as_slice());
        } else if let Some(t) = n.as_instance_variable_target_node() {
            named(out, b"ivasgn", t.name().as_slice());
        } else if let Some(t) = n.as_class_variable_target_node() {
            named(out, b"cvasgn", t.name().as_slice());
        } else if let Some(t) = n.as_global_variable_target_node() {
            named(out, b"gvasgn", t.name().as_slice());
        } else if let Some(t) = n.as_constant_target_node() {
            named(out, b"casgn nil", t.name().as_slice());
        } else if let Some(t) = n.as_constant_path_target_node() {
            open(out, b"casgn");
            self.scope(t.parent(), out);
            bytes(out, t.name().map_or(&[][..], |c| c.as_slice()));
            out.push(b')');
        } else if let Some(t) = n.as_call_target_node() {
            open(
                out,
                if t.is_safe_navigation() {
                    b"csend"
                } else {
                    b"send"
                },
            );
            self.opt(out, Some(t.receiver()));
            bytes(out, t.name().as_slice());
            out.push(b')');
        } else if let Some(t) = n.as_index_target_node() {
            open(out, b"send");
            self.opt(out, Some(t.receiver()));
            bytes(out, b"[]=");
            for a in parser_args(t.arguments(), t.block().map(|b| b.as_node())) {
                self.opt(out, Some(a));
            }
            out.push(b')');
        } else if let Some(m) = n.as_multi_target_node() {
            open(out, b"mlhs");
            if !self.targets(&m.lefts(), m.rest(), &m.rights(), out) {
                return false;
            }
            out.push(b')');
        } else if let Some(s) = n.as_splat_node() {
            open(out, b"splat");
            if let Some(e) = s.expression() {
                out.push(b' ');
                if !self.target(&e, out) {
                    return false;
                }
            }
            out.push(b')');
        } else {
            return false;
        }
        true
    }

    /// The children of an `mlhs` (each after a space); an implicit rest
    /// (`a, = 1`) adds none.
    fn targets(
        &self,
        lefts: &ruby_prism::NodeList<'_>,
        rest: Option<Node<'_>>,
        rights: &ruby_prism::NodeList<'_>,
        out: &mut Vec<u8>,
    ) -> bool {
        for t in lefts.iter().chain(rest).chain(rights) {
            if t.as_implicit_rest_node().is_some() {
                continue;
            }
            out.push(b' ');
            if !self.target(&t, out) {
                return false;
            }
        }
        true
    }

    /// A constant's scope: ` (cbase)` for `::A`, else the scope node or
    /// ` nil`.
    fn scope(&self, parent: Option<Node<'_>>, out: &mut Vec<u8>) {
        match parent {
            Some(p) => self.opt(out, Some(p)),
            None => out.extend_from_slice(b" (cbase)"),
        }
    }

    /// `(casgn scope :B` (left open for a value) of a `A::B` target.
    fn casgn(&self, path: &ruby_prism::ConstantPathNode<'_>, out: &mut Vec<u8>) {
        open(out, b"casgn");
        self.scope(path.parent(), out);
        bytes(out, path.name().map_or(&[][..], |c| c.as_slice()));
    }

    /// A constant, attribute or index operator assignment: the Parser
    /// type, the serialized target, the operator (`op_asgn` only) and the
    /// value.
    fn op_asgn<'pr>(&self, node: &Node<'pr>) -> Option<OpAsgn<'pr>> {
        let constant = |name: &[u8]| {
            let mut t = b"(casgn nil".to_vec();
            bytes(&mut t, name);
            t.push(b')');
            t
        };
        let path = |p: &ruby_prism::ConstantPathNode<'_>| {
            let mut t = vec![];
            self.casgn(p, &mut t);
            t.push(b')');
            t
        };
        let call = |safe: bool, recv: Option<Node<'_>>, name: &[u8]| {
            let mut t = vec![];
            open(&mut t, if safe { b"csend" } else { b"send" });
            self.opt(&mut t, recv);
            bytes(&mut t, name);
            t.push(b')');
            t
        };
        let index = |safe: bool,
                     recv: Option<Node<'_>>,
                     args: Option<ArgumentsNode<'_>>,
                     block: Option<Node<'_>>| {
            let mut t = vec![];
            open(&mut t, if safe { b"csend" } else { b"send" });
            self.opt(&mut t, recv);
            bytes(&mut t, b"[]");
            for a in parser_args(args, block) {
                self.opt(&mut t, Some(a));
            }
            t.push(b')');
            t
        };
        let (op, and): (&[u8], &[u8]) = (b"op_asgn", b"and_asgn");
        let or: &[u8] = b"or_asgn";
        Some(if let Some(n) = node.as_constant_operator_write_node() {
            let op_name = n.binary_operator().as_slice();
            (op, constant(n.name().as_slice()), Some(op_name), n.value())
        } else if let Some(n) = node.as_constant_or_write_node() {
            (or, constant(n.name().as_slice()), None, n.value())
        } else if let Some(n) = node.as_constant_and_write_node() {
            (and, constant(n.name().as_slice()), None, n.value())
        } else if let Some(n) = node.as_constant_path_operator_write_node() {
            let op_name = n.binary_operator().as_slice();
            (op, path(&n.target()), Some(op_name), n.value())
        } else if let Some(n) = node.as_constant_path_or_write_node() {
            (or, path(&n.target()), None, n.value())
        } else if let Some(n) = node.as_constant_path_and_write_node() {
            (and, path(&n.target()), None, n.value())
        } else if let Some(n) = node.as_call_operator_write_node() {
            let t = call(
                n.is_safe_navigation(),
                n.receiver(),
                n.read_name().as_slice(),
            );
            (op, t, Some(n.binary_operator().as_slice()), n.value())
        } else if let Some(n) = node.as_call_or_write_node() {
            let t = call(
                n.is_safe_navigation(),
                n.receiver(),
                n.read_name().as_slice(),
            );
            (or, t, None, n.value())
        } else if let Some(n) = node.as_call_and_write_node() {
            let t = call(
                n.is_safe_navigation(),
                n.receiver(),
                n.read_name().as_slice(),
            );
            (and, t, None, n.value())
        } else if let Some(n) = node.as_index_operator_write_node() {
            let block = n.block().map(|b| b.as_node());
            let t = index(n.is_safe_navigation(), n.receiver(), n.arguments(), block);
            (op, t, Some(n.binary_operator().as_slice()), n.value())
        } else if let Some(n) = node.as_index_or_write_node() {
            let block = n.block().map(|b| b.as_node());
            let t = index(n.is_safe_navigation(), n.receiver(), n.arguments(), block);
            (or, t, None, n.value())
        } else {
            let n = node.as_index_and_write_node()?;
            let block = n.block().map(|b| b.as_node());
            let t = index(n.is_safe_navigation(), n.receiver(), n.arguments(), block);
            (and, t, None, n.value())
        })
    }

    /// `(case_match subject (in_pattern pattern guard body)... else)`;
    /// false for a pattern not reproduced.
    fn case_match(&self, n: &ruby_prism::CaseMatchNode<'_>, out: &mut Vec<u8>) -> bool {
        open(out, b"case_match");
        self.opt(out, n.predicate());
        for c in &n.conditions() {
            let Some(i) = c.as_in_node() else {
                return false;
            };
            out.extend_from_slice(b" (in_pattern");
            // `in pat if c`: Prism's pattern is a modifier `if`/`unless`
            // around the pattern.
            let pattern = i.pattern();
            let guard = if let Some(g) = pattern.as_if_node() {
                Some((&b"if_guard"[..], g.predicate(), g.statements()))
            } else {
                pattern
                    .as_unless_node()
                    .map(|g| (&b"unless_guard"[..], g.predicate(), g.statements()))
            };
            match guard {
                Some((tag, cond, stmts)) => {
                    let Some(p) = stmts.and_then(|s| s.body().iter().next()) else {
                        return false;
                    };
                    if !self.pattern(&p, out) {
                        return false;
                    }
                    out.extend_from_slice(b" (");
                    out.extend_from_slice(tag);
                    self.opt(out, Some(cond));
                    out.push(b')');
                }
                None => {
                    if !self.pattern(&pattern, out) {
                        return false;
                    }
                    out.extend_from_slice(b" nil");
                }
            }
            self.body_node(out, i.statements().map(|s| s.as_node()));
            out.push(b')');
        }
        match n.else_clause() {
            // An empty `else` is `(empty_else)`.
            Some(e) if e.statements().is_none_or(|s| s.body().is_empty()) => {
                out.extend_from_slice(b" (empty_else)");
            }
            Some(e) => self.body_node(out, e.statements().map(|s| s.as_node())),
            None => out.extend_from_slice(b" nil"),
        }
        out.push(b')');
        true
    }

    /// ` ` and a pattern (`match_var`, `array_pattern`, a value, ...); false
    /// for a pattern not reproduced.
    fn pattern(&self, n: &Node<'_>, out: &mut Vec<u8>) -> bool {
        out.push(b' ');
        if let Some(t) = n.as_local_variable_target_node() {
            open(out, b"match_var");
            bytes(out, t.name().as_slice());
        } else if let Some(p) = n.as_pinned_variable_node() {
            open(out, b"pin");
            self.opt(out, Some(p.variable()));
        } else if let Some(p) = n.as_pinned_expression_node() {
            open(out, b"pin (begin");
            self.opt(out, Some(p.expression()));
            out.push(b')');
        } else if let Some(p) = n.as_alternation_pattern_node() {
            open(out, b"match_alt");
            if !self.pattern(&p.left(), out) || !self.pattern(&p.right(), out) {
                return false;
            }
        } else if let Some(p) = n.as_capture_pattern_node() {
            open(out, b"match_as");
            if !self.pattern(&p.value(), out) || !self.pattern(&p.target().as_node(), out) {
                return false;
            }
        } else if let Some(s) = n.as_splat_node() {
            open(out, b"match_rest");
            if let Some(e) = s.expression()
                && !self.pattern(&e, out)
            {
                return false;
            }
        } else if let Some(p) = n.as_array_pattern_node() {
            let tail = p
                .rest()
                .is_some_and(|r| r.as_implicit_rest_node().is_some());
            let pats: Vec<Node<'_>> = p
                .requireds()
                .iter()
                .chain(p.rest().filter(|r| r.as_implicit_rest_node().is_none()))
                .chain(&p.posts())
                .collect();
            let tag: &[u8] = if tail {
                b"array_pattern_with_tail"
            } else {
                b"array_pattern"
            };
            return self.const_pattern(p.constant(), tag, &pats, false, out);
        } else if let Some(p) = n.as_find_pattern_node() {
            let pats: Vec<Node<'_>> = std::iter::once(p.left().as_node())
                .chain(&p.requireds())
                .chain([p.right().as_node()])
                .collect();
            return self.const_pattern(p.constant(), b"find_pattern", &pats, false, out);
        } else if let Some(p) = n.as_hash_pattern_node() {
            let pats: Vec<Node<'_>> = p.elements().iter().chain(p.rest()).collect();
            return self.const_pattern(p.constant(), b"hash_pattern", &pats, true, out);
        } else {
            // A value pattern.
            self.sx(n, out);
            return true;
        }
        out.push(b')');
        true
    }

    /// An array, find or hash pattern (`hash` set for a hash pattern's
    /// elements), in a `const_pattern` if it has a constant.
    fn const_pattern(
        &self,
        constant: Option<Node<'_>>,
        tag: &[u8],
        pats: &[Node<'_>],
        hash: bool,
        out: &mut Vec<u8>,
    ) -> bool {
        if let Some(c) = &constant {
            open(out, b"const_pattern ");
            self.sx(c, out);
            out.push(b' ');
        }
        open(out, tag);
        for p in pats {
            let ok = if !hash {
                self.pattern(p, out)
            } else if let Some(a) = p.as_assoc_node() {
                match a.value().as_implicit_node() {
                    // `{a:}` is `(match_var :a)`.
                    Some(i) => self.pattern(&i.value(), out),
                    None => {
                        out.extend_from_slice(b" (pair");
                        self.opt(out, Some(a.key()));
                        let ok = self.pattern(&a.value(), out);
                        out.push(b')');
                        ok
                    }
                }
            } else if let Some(s) = p.as_assoc_splat_node() {
                out.extend_from_slice(b" (match_rest");
                let ok = s.value().is_none_or(|v| self.pattern(&v, out));
                out.push(b')');
                ok
            } else if p.as_no_keywords_parameter_node().is_some() {
                out.extend_from_slice(b" (match_nil_pattern)");
                true
            } else {
                false
            };
            if !ok {
                return false;
            }
        }
        out.push(b')');
        if constant.is_some() {
            out.push(b')');
        }
        true
    }

    /// Parser's `static_regexp_node` receiver of an infix `=~`, which makes
    /// it a `match_with_lvasgn`. An interpolation of plain strings counts
    /// only for the Parser gem below 3.3 (`legacy_static_regexp`).
    fn match_with_lvasgn(&self, call: &ruby_prism::CallNode<'_>) -> bool {
        if call.name().as_slice() != b"=~" || call.call_operator_loc().is_some() {
            return false;
        }
        call.receiver()
            .is_some_and(|r| super::static_regexp(&r, self.legacy_static_regexp))
    }

    /// Arguments as separate Parser children (`yield`, `return`, ...).
    fn args(&self, out: &mut Vec<u8>, args: Option<ArgumentsNode<'_>>) {
        if let Some(a) = args {
            for a in &a.arguments() {
                self.opt(out, Some(a));
            }
        }
    }

    /// `- 1.abs` under parser_whitequark: Parser folds the sign into the
    /// literal under the postfix chain (`(send (int -1) :abs)`, see
    /// [`signed_numeric_operand`]). The literal is the chain's innermost
    /// receiver, so the first child after the chain's openings.
    fn folded_sign_chain(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if !self.fold_signed_numeric {
            return None;
        }
        let call = node.as_call_node()?;
        let (operand, lit) = signed_numeric_operand(&call)?;
        let (mut chain, mut plain, mut signed) = (vec![], vec![], vec![]);
        self.sx(&operand, &mut chain);
        self.sx(&lit, &mut plain);
        self.numeric(&lit, call.name().as_slice() == b"-@", &mut signed);
        let at = chain.windows(plain.len()).position(|w| w == plain)?;
        let openings = chain[..at]
            .split(|&b| b == b' ')
            .filter(|w| !w.is_empty())
            .all(|w| w.len() > 1 && w[0] == b'(' && w[1..].iter().all(u8::is_ascii_lowercase));
        openings.then(|| {
            chain.splice(at..at + plain.len(), signed);
            chain
        })
    }

    /// A statement list as one Parser child: `nil`, the statement, or `begin`.
    fn stmts(&self, out: &mut Vec<u8>, st: Option<ruby_prism::StatementsNode<'_>>) {
        let body: Vec<_> = st.map(|s| s.body().iter().collect()).unwrap_or_default();
        if body.len() <= 1 {
            self.opt(out, body.into_iter().next());
        } else {
            out.extend_from_slice(b" (begin");
            for c in body {
                self.opt(out, Some(c));
            }
            out.push(b')');
        }
    }

    /// A call's `send`/`csend` children, without the closing parenthesis.
    fn call(&self, n: &ruby_prism::CallNode<'_>, out: &mut Vec<u8>) {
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

    /// A symbol literal: a `sym`, or the `dsym` Parser makes of a quoted
    /// symbol or label (`:"a` newline `b"`, `%s(a` newline `b)`, `"a` newline
    /// `b":`) whose content spans source lines: one `str` per line, as for
    /// strings.
    fn symbol(&self, n: &ruby_prism::SymbolNode<'_>, out: &mut Vec<u8>) {
        let open_ = n.opening_loc().map(|l| l.as_slice());
        let close = n.closing_loc().map(|l| l.as_slice());
        let quote = |q: &[u8]| q.contains(&b'"') || q.contains(&b'\'');
        let kind = match (open_, close) {
            (Some(o), _) if o.starts_with(b"%s") || o.ends_with(b"'") => Some(Lit::Plain),
            (Some(o), _) if o.ends_with(b"\"") => Some(Lit::Interp),
            (None, Some(c)) if quote(c) && c.starts_with(b"'") => Some(Lit::Plain),
            (_, Some(c)) if quote(c) && c.starts_with(b"\"") => Some(Lit::Interp),
            _ => None,
        };
        if let Some(kind) = kind {
            let value = n.content_loc();
            let mut parts = vec![];
            if self.str_parts(value.as_slice(), n.unescaped(), kind, &mut parts) > 1 {
                out.extend_from_slice(b"(dsym");
                out.extend_from_slice(&parts);
                out.push(b')');
                return;
            }
        }
        if self.transcoded && !n.unescaped().is_ascii() {
            // As for strings (see `str_parts`): Parser's value is the
            // source re-encoded to UTF-8, then unescaped.
            let content = n.content_loc().as_slice();
            let value = match kind {
                Some(kind) => self.transcoded_value(content, kind),
                None => None,
            }
            .or_else(|| {
                if content.contains(&b'\\') {
                    return None;
                }
                let enc = crate::source::encodings::recognize_encoding(self.src).ok()??;
                enc.to_utf8(n.unescaped())
            });
            match value {
                Some(v) => {
                    out.extend_from_slice(b"(sym");
                    bytes(out, &v);
                }
                None => {
                    out.extend_from_slice(b"(sym?raw");
                    bytes(out, content);
                    bytes(out, n.unescaped());
                }
            }
            out.push(b')');
            return;
        }
        out.extend_from_slice(b"(sym");
        bytes(out, n.unescaped());
        out.push(b')');
    }

    /// A string literal: a `str`, or the `dstr` Parser makes of one that
    /// spans source lines.
    fn string(&self, n: &StringNode<'_>, out: &mut Vec<u8>) {
        let opening = n.opening_loc().map(|l| l.as_slice());
        // Parser builds an empty `%q()`/`%()`/`%Q()` (also `%Q(\` newline `)`)
        // or heredoc as `(dstr)`. (A `"\` newline `"` is `(str "")` under
        // parser_whitequark but `(dstr)` under Prism's translation; this
        // keeps the former.)
        if n.unescaped().is_empty()
            && opening.is_some_and(|o| o.starts_with(b"%") || o.starts_with(b"<<"))
        {
            out.extend_from_slice(b"(dstr)");
            return;
        }
        let kind = match heredoc_kind(opening) {
            Some(b'~') => Lit::Squiggly,
            Some(_) if opening.is_some_and(|o| o.contains(&b'\'')) => Lit::Plain,
            Some(_) => Lit::Interp,
            None => match opening {
                Some(o) if o.starts_with(b"'") || o.starts_with(b"%q") => Lit::Plain,
                _ => Lit::Interp,
            },
        };
        let content = n.content_loc().as_slice();
        let mut parts = vec![];
        let count = self.str_parts(content, n.unescaped(), kind, &mut parts);
        if count == 1 {
            out.extend_from_slice(&parts[1..]);
        } else {
            out.extend_from_slice(b"(dstr");
            out.extend_from_slice(&parts);
            out.push(b')');
        }
    }

    /// Parser's value of a one-line `"..."` or `'...'` literal in a
    /// transcoded file: its source re-encoded to UTF-8, then unescaped.
    fn transcoded_value(&self, content: &[u8], kind: Lit) -> Option<Vec<u8>> {
        let quote: &[u8] = match kind {
            Lit::Interp => b"\"",
            // `%q` may escape its own delimiter, which `'` doesn't know.
            Lit::Plain if !content.contains(&b'\\') => b"'",
            _ => return None,
        };
        // `unescape_string` drops the meta/control flag of a simple escape
        // (`"\M-\n"`), so those keep the source-text comparison.
        let meta_or_control = content
            .windows(2)
            .any(|w| w[0] == b'\\' && matches!(w[1], b'M' | b'C' | b'c'));
        if content.contains(&b'\n') || meta_or_control {
            return None;
        }
        let enc = crate::source::encodings::recognize_encoding(self.src).ok()??;
        let utf8 = enc.to_utf8(content)?;
        Some(crate::tokens::unescape_string(&utf8, quote))
    }

    /// The `str` children (each preceded by a space) for a literal's
    /// `content` (raw source) and its `unescaped` value: one per source
    /// line (a `<<~` line keeps its pre-dedent value too, see the module doc).
    fn str_parts(&self, content: &[u8], unescaped: &[u8], kind: Lit, out: &mut Vec<u8>) -> usize {
        if kind == Lit::Regexp && content.is_empty() {
            return 0;
        }
        if self.transcoded && !unescaped.is_ascii() {
            // Parser lexes the source re-encoded to UTF-8, so a literal
            // character changes bytes and an escape's bytes do not
            // (`"é" == "\u00e9"`, `"é" != "\xE9"`). A one-line string
            // gets that value, as does one without escapes (whose value is
            // its source); others keep comparing their source text, under
            // a tag of their own so it can't match a re-encoded value (and
            // with their value, which tells `%q(\))` from `'\)'`).
            if let Some(v) = self.transcoded_value(content, kind) {
                out.extend_from_slice(b" (str");
                bytes(out, &v);
                out.push(b')');
                return 1;
            }
            let enc = (kind != Lit::Regexp && !content.contains(&b'\\'))
                .then(|| {
                    crate::source::encodings::recognize_encoding(self.src)
                        .ok()
                        .flatten()
                })
                .flatten();
            let utf8 = enc.and_then(|e| Some((e.to_utf8(content)?, e.to_utf8(unescaped)?)));
            let Some((c, u)) = utf8 else {
                out.extend_from_slice(b" (str?raw");
                bytes(out, content);
                bytes(out, unescaped);
                out.push(b')');
                return 1;
            };
            return self.str_parts_utf8(&c, &u, kind, out);
        }
        self.str_parts_utf8(content, unescaped, kind, out)
    }

    /// [`Self::str_parts`] for a value Parser sees as is (UTF-8, binary,
    /// or already re-encoded).
    fn str_parts_utf8(
        &self,
        content: &[u8],
        unescaped: &[u8],
        kind: Lit,
        out: &mut Vec<u8>,
    ) -> usize {
        if kind == Lit::Squiggly {
            let lines = |s: &[u8]| s.split_inclusive(|&b| b == b'\n').count();
            if lines(content) > 1 && lines(content) == lines(unescaped) {
                let pairs = content
                    .split_inclusive(|&b| b == b'\n')
                    .zip(unescaped.split_inclusive(|&b| b == b'\n'));
                return pairs
                    .map(|(c, u)| self.str_parts_utf8(c, u, kind, out))
                    .sum();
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
        // A regexp keeps its raw source. (Other literals split by counting
        // line ends below, since `unescaped` reads CRLF as LF.)
        if kind == Lit::Regexp {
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
        // With escapes: each raw line yields the unescaped lines it decodes
        // to. The Parser gem decodes the line (`\x0a`, `\012`, `\u{a}`, `\cj`
        // and `\n` all give a line end); Prism's translation instead counts
        // only `\n` escapes, and drops whatever unescaped lines that count
        // leaves after the last raw line.
        let whitequark = self.fold_signed_numeric;
        let newlines_in = |line: &[u8], last: bool| -> usize {
            if kind != Lit::Interp {
                return usize::from(!last);
            }
            if whitequark {
                // Parser reads the buffer with CRLF as LF (so `\` CRLF continues
                // the line like `\` LF).
                let mut lf = Vec::with_capacity(line.len());
                for (i, &b) in line.iter().enumerate() {
                    if !(b == b'\r' && line.get(i + 1) == Some(&b'\n')) {
                        lf.push(b);
                    }
                }
                let decoded = crate::tokens::unescape_string(&lf, b"\"");
                return decoded.iter().filter(|&&b| b == b'\n').count();
            }
            let mut n = 0;
            let mut bs = 0;
            for &b in line {
                if b == b'n' && bs % 2 == 1 {
                    n += 1;
                }
                bs = if b == b'\\' { bs + 1 } else { 0 };
            }
            // `count -= 1 if line.match?(/(?:\A|[^\\])(?:\\\\)*\\n\z/)`
            if last && n > 0 && line.ends_with(b"\\n") {
                let run = line[..line.len() - 1]
                    .iter()
                    .rev()
                    .take_while(|&&b| b == b'\\')
                    .count();
                if run % 2 == 1 {
                    n -= 1;
                }
            }
            n + usize::from(!last)
        };
        let take = |start: usize, mut lines: usize| -> usize {
            let mut end = start;
            while lines > 0 && end < unescaped.len() {
                if unescaped[end] == b'\n' {
                    lines -= 1;
                }
                end += 1;
            }
            end
        };
        let mut start = 0;
        let mut raw_start = 0;
        for &c in &cuts {
            let end = take(start, newlines_in(&content[raw_start..c], false));
            piece(out, &unescaped[start..end]);
            start = end;
            raw_start = c;
        }
        let rest = if whitequark || kind != Lit::Interp {
            unescaped.len()
        } else {
            // Prism keeps `count + 1` more unescaped lines.
            take(start, newlines_in(&content[raw_start..], true) + 1)
        };
        piece(out, &unescaped[start..rest]);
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

/// Collects [`ParserEq::hidden`].
struct Hidden<'s, 'a> {
    eq: &'s ParserEq<'a>,
    out: &'s mut Vec<u8>,
}

impl<'pr> Visit<'pr> for Hidden<'_, '_> {
    fn visit_source_line_node(&mut self, node: &ruby_prism::SourceLineNode<'pr>) {
        self.out.extend_from_slice(b" (line");
        bytes(
            self.out,
            self.eq.line(&node.as_node()).to_string().as_bytes(),
        );
        self.out.push(b')');
    }

    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        if heredoc_kind(node.opening_loc().map(|l| l.as_slice())).is_some() {
            self.eq.opt(self.out, Some(node.as_node()));
        }
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        if heredoc_kind(node.opening_loc().map(|l| l.as_slice())).is_some() {
            self.eq.opt(self.out, Some(node.as_node()));
        } else {
            ruby_prism::visit_interpolated_string_node(self, node);
        }
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        if heredoc_kind(Some(node.opening_loc().as_slice())).is_some() {
            self.eq.opt(self.out, Some(node.as_node()));
        }
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        if heredoc_kind(Some(node.opening_loc().as_slice())).is_some() {
            self.eq.opt(self.out, Some(node.as_node()));
        } else {
            ruby_prism::visit_interpolated_x_string_node(self, node);
        }
    }
}

/// A constant, attribute or index operator assignment: the Parser type, the
/// serialized target, the operator (`op_asgn` only) and the value.
type OpAsgn<'pr> = (&'static [u8], Vec<u8>, Option<&'pr [u8]>, Node<'pr>);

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

/// [`signed_numeric`] extended to postfix chains: Parser folds a spaced sign
/// into an unsigned numeric literal before any postfix call on it, so
/// `- 1.abs` is `(send (int -1) :abs)` where Prism has `-@` around
/// `1.abs`. A binary `**` right above the literal stays under the sign in
/// both (`- 2 ** 2`). Returns the operand, Parser's node for the whole sign
/// call (its range starts at the sign), and the literal the sign folds into.
/// Only meaningful under parser_whitequark.
pub fn signed_numeric_operand<'pr>(
    call: &ruby_prism::CallNode<'pr>,
) -> Option<(Node<'pr>, Node<'pr>)> {
    let operand = call.receiver()?;
    if !matches!(call.name().as_slice(), b"-@" | b"+@")
        || call.call_operator_loc().is_some()
        || call.arguments().is_some()
        || call.block().is_some()
        || call.location().start() >= operand.location().start()
    {
        return None;
    }
    let mut node = operand;
    let mut above: Option<ruby_prism::CallNode<'pr>> = None;
    loop {
        if node.as_integer_node().is_some()
            || node.as_float_node().is_some()
            || node.as_rational_node().is_some()
            || node.as_imaginary_node().is_some()
        {
            break;
        }
        let c = node.as_call_node()?;
        let r = c.receiver()?;
        if r.location().start() != c.location().start() {
            return None;
        }
        above = Some(c);
        node = r;
    }
    let pow = above
        .as_ref()
        .is_some_and(|c| c.call_operator_loc().is_none() && c.name().as_slice() == b"**");
    let unsigned = node
        .location()
        .as_slice()
        .first()
        .is_some_and(u8::is_ascii_digit);
    (!pow && unsigned).then(|| (call.receiver().expect("checked above"), node))
}

/// Whether two sexps that differ bytewise are equal under Parser node `==`:
/// alike but for `complex` literals whose imaginary parts `Complex#==` takes
/// as equal. Length-prefixed contents (` N:...`) are compared whole, so a
/// literal's text never reads as a `complex` node.
fn complex_eq_sexps(a: &[u8], b: &[u8]) -> bool {
    const COMPLEX: &[u8] = b"(complex ";
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i..].starts_with(COMPLEX) && b[j..].starts_with(COMPLEX) {
            let (Some((x, ea)), Some((y, eb))) = (
                imag_part(a, i + COMPLEX.len()),
                imag_part(b, j + COMPLEX.len()),
            ) else {
                return false;
            };
            if !x.complex_eq(&y) {
                return false;
            }
            (i, j) = (ea, eb);
        } else if let Some((_, ea)) = token(a, i) {
            let eb = j + (ea - i);
            if b.get(j..eb) != Some(&a[i..ea]) {
                return false;
            }
            (i, j) = (ea, eb);
        } else if a[i] == b[j] {
            (i, j) = (i + 1, j + 1);
        } else {
            return false;
        }
    }
    i == a.len() && j == b.len()
}

/// The length-prefixed token (` N:...`, see `bytes`) at `i` of a sexp: its
/// contents' start and end.
fn token(s: &[u8], i: usize) -> Option<(usize, usize)> {
    let digits = s
        .get(i + 1..)?
        .iter()
        .take_while(|b| b.is_ascii_digit())
        .count();
    if s[i] != b' ' || digits == 0 || s.get(i + 1 + digits) != Some(&b':') {
        return None;
    }
    let n: usize = std::str::from_utf8(&s[i + 1..i + 1 + digits])
        .ok()?
        .parse()
        .ok()?;
    let start = i + 2 + digits;
    (start + n <= s.len()).then_some((start, start + n))
}

/// The imaginary part of a `complex` literal, as `numeric` serializes it.
enum Imag {
    Float(f64),
    /// Sign and magnitude (base 2**32 digits, no leading zero digits).
    Int(bool, Vec<u32>),
    /// Sign, numerator and denominator magnitudes.
    Rational(bool, Vec<u32>, Vec<u32>),
}

impl Imag {
    /// `f_eqeq_p` in `Complex#==`: by `NUM2DBL` when either is a Float.
    fn complex_eq(&self, other: &Imag) -> bool {
        match (self, other) {
            (Imag::Float(_), _) | (_, Imag::Float(_)) => self.to_f64() == other.to_f64(),
            (Imag::Int(s, n), Imag::Rational(t, m, d))
            | (Imag::Rational(t, m, d), Imag::Int(s, n)) => s == t && n == m && d[..] == [1],
            (Imag::Int(s, n), Imag::Int(t, m)) => s == t && n == m,
            (Imag::Rational(s, n, d), Imag::Rational(t, m, e)) => s == t && n == m && d == e,
        }
    }

    fn to_f64(&self) -> f64 {
        let (neg, v) = match self {
            Imag::Float(f) => return *f,
            Imag::Int(neg, n) => (neg, digits_f64(n)),
            // `rb_int_fdiv_double` (the operands are reduced).
            Imag::Rational(neg, n, d) => (neg, digits_f64(n) / digits_f64(d)),
        };
        if *neg { -v } else { v }
    }
}

/// Parses the numeric sexp at `i` (`(int ...)`, `(float ...)` or
/// `(rational ...)`): the value and where it ends.
fn imag_part(s: &[u8], i: usize) -> Option<(Imag, usize)> {
    // A sign, then the digit tokens.
    let int = |mut i: usize| -> Option<(bool, Vec<u32>, usize)> {
        let neg = match s.get(i..i + 2)? {
            b" -" => true,
            b" +" => false,
            _ => return None,
        };
        i += 2;
        let mut digits = vec![];
        while let Some((start, end)) = token(s, i) {
            digits.push(std::str::from_utf8(&s[start..end]).ok()?.parse().ok()?);
            i = end;
        }
        Some((neg, digits, i))
    };
    let close = |i: usize| (s.get(i) == Some(&b')')).then_some(i + 1);
    let rest = &s[i..];
    if rest.starts_with(b"(int") {
        let (neg, n, end) = int(i + 4)?;
        Some((Imag::Int(neg, n), close(end)?))
    } else if rest.starts_with(b"(float") {
        let (start, end) = token(s, i + 6)?;
        let bits: u64 = std::str::from_utf8(&s[start..end]).ok()?.parse().ok()?;
        Some((Imag::Float(f64::from_bits(bits)), close(end)?))
    } else if rest.starts_with(b"(rational") {
        let (neg, n, end) = int(i + 9)?;
        let (_, d, end) = int(end)?;
        Some((Imag::Rational(neg, n, d), close(end)?))
    } else {
        None
    }
}

/// A non-negative integer (little-endian base 2**32 digits, no leading zero
/// digits) as the nearest double, as Ruby converts an Integer to a Float.
fn digits_f64(d: &[u32]) -> f64 {
    if d.len() <= 2 {
        return d.iter().rev().fold(0u64, |a, &x| (a << 32) | u64::from(x)) as f64;
    }
    // Decimal digits, then the correctly rounded parse.
    let mut rest: Vec<u32> = d.to_vec();
    let mut dec = vec![];
    while rest.iter().any(|&x| x != 0) {
        let mut r = 0u64;
        for x in rest.iter_mut().rev() {
            let cur = (r << 32) | u64::from(*x);
            *x = (cur / 10) as u32;
            r = cur % 10;
        }
        dec.push(b'0' + r as u8);
    }
    dec.reverse();
    std::str::from_utf8(&dec)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(f64::INFINITY)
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
    use super::{ParserEq, parser_sexp, signed_numeric};

    /// Whether the two statements of `a`, newline, `b` serialize alike.
    fn same_stmts(a: &str, b: &str, it_blocks: bool) -> bool {
        let src = format!("{a}\n{b}\n");
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let stmts: Vec<_> = program.statements().body().iter().collect();
        assert_eq!(stmts.len(), 2, "{src}");
        let eq = ParserEq {
            src: src.as_bytes(),
            file_path: None,
            fold_signed_numeric: false,
            legacy_static_regexp: false,
            it_blocks,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
        };
        let same = eq.sexp(&stmts[0]) == eq.sexp(&stmts[1]);
        if !it_blocks {
            assert_eq!(
                same,
                parser_sexp(src.as_bytes(), &stmts[0]) == parser_sexp(src.as_bytes(), &stmts[1])
            );
        }
        same
    }

    #[test]
    fn finds_conditions_equal_to_a_branch() {
        let is_branch = |src: &str| {
            let parse = ruby_prism::parse(src.as_bytes());
            let root = parse.node();
            let node = root
                .as_program_node()
                .unwrap()
                .statements()
                .body()
                .iter()
                .next();
            ParserEq::plain(src.as_bytes()).condition_is_branch(&node.unwrap())
        };
        for src in [
            "if private then private end",
            "if private then a else private end",
            "unless private then private() end",
            "unless private then a else private end",
            "private if private",
            "private ? a : private",
            "if (a; b) then a; b end",
        ] {
            assert!(is_branch(src), "{src}");
        }
        for src in [
            "if private then public end",
            "if private then private; a end",
            "if private then (private) end",
            "if private then a elsif private then b end",
            "if private then end",
            "while private do private end",
        ] {
            assert!(!is_branch(src), "{src}");
        }
    }

    #[test]
    fn it_blocks_follow_the_parser() {
        // `==` of the Parser nodes: parser_whitequark 2.7/3.3 and
        // parser_prism 3.3 (`block`, `send :it`), parser_prism 3.4
        // (`itblock`, `lvar :it`).
        let pairs = [
            ("proc { it }", "proc { it() }"),
            ("proc { it }", "proc { it }"),
            ("-> { it }", "lambda { it }"),
            ("-> { it }", "-> { it() }"),
            ("proc { it + 1 }", "proc {it+1}"),
            ("proc { [it, proc { it }] }", "proc { [it, proc { it }] }"),
            ("proc { it }", "proc { |it| it }"),
        ];
        for ((a, b), (before, after)) in pairs.iter().zip([
            (true, false),
            (true, true),
            (true, true),
            (true, false),
            (true, true),
            (true, true),
            (false, false),
        ]) {
            assert_eq!(same_stmts(a, b, false), before, "{a:?} vs {b:?} before 3.4");
            assert_eq!(same_stmts(a, b, true), after, "{a:?} vs {b:?} on 3.4");
        }
    }

    #[test]
    fn compares_literal_blocks_structurally() {
        // `==` of the two Parser nodes, from `RuboCop::AST::ProcessedSource`
        // (alike for parser_whitequark 3.3 and parser_prism 3.3/3.4).
        let pairs = [
            ("proc { __LINE__ }", "proc { __LINE__ }"),
            ("proc {1}", "proc { 1 }"),
            ("proc { 1 }", "proc do 1 end"),
            ("proc { |a| a }", "proc { |a,| a }"),
            ("proc { |a| a }", "proc { |b| b }"),
            ("proc { _1 + _2 }", "proc { _1+_2 }"),
            ("proc { _2 }", "proc { _1 }"),
            ("proc { it }", "proc {it}"),
            ("-> { 1 }", "lambda { 1 }"),
            ("->(x) { x }", "lambda { |x| x }"),
            ("-> x do x end", "->(x) { x }"),
            ("-> { _1 }", "lambda { _1 }"),
            ("-> { __LINE__ }", "-> { __LINE__ }"),
            ("a { b { __LINE__ } }", "a { b { __LINE__ } }"),
            ("a { b { 1 } }", "a {b {1}}"),
            ("(x ? __LINE__ : 1)", "(x ? __LINE__ : 1)"),
            (
                "proc { |a, b = 1, *c, d:, e: 2, **f, &g| }",
                "proc{|a,b=1,*c,d:,e:2,**f,&g|}",
            ),
            (
                "proc { |a, b = 1, *c, d:, e: 2, **f, &g| }",
                "proc { |a, b = 1, *c, d:, e: 3, **f, &g| }",
            ),
            ("proc { |(a, *b), c; d| }", "proc { |( a, *b ), c;d|}"),
            ("proc { |(a, *b), c; d| }", "proc { |(a, b), c; d| }"),
            ("proc { |(a, *), b| }", "proc { |(a, *c), b| }"),
            ("proc { |a, *b, c| }", "proc { |a, *b, c| nil; }"),
            ("proc { 1; 2 }", "proc do\n  1\n  2\nend"),
            ("proc { }", "proc { nil }"),
            ("proc { |a| }", "proc { || }"),
            ("proc { }", "proc { || }"),
            ("proc { |;a| }", "proc { |a| }"),
            ("a&.b { 1 }", "a.b { 1 }"),
            ("proc do 1 rescue 2 end", "proc do 1 rescue 2 end"),
            (
                "proc do __LINE__ rescue 2 end",
                "proc do __LINE__ rescue 2 end",
            ),
            ("x ? <<~A : 1\n  foo\nA", "x ? <<~A : 1\n  bar\nA"),
            ("x ? <<~A : 1\n  foo\nA", "x ? <<~A : 1\n  foo\nA"),
            ("proc { |a = __LINE__| }", "proc { |a = __LINE__| }"),
            ("foo(1) { |x| x }", "foo(1) do |x| x end"),
            ("foo(1) { |x| x }", "foo(2) { |x| x }"),
            ("proc { |**nil| }", "proc { |**k| }"),
            ("proc { |k:| }", "proc { |k: 1| }"),
            ("proc { |&b| }", "proc { |b| }"),
            ("{ a: proc { __LINE__ } }", "{ a: proc { __LINE__ } }"),
            ("{ a: proc { 1 } }", "{a: proc {1}}"),
            ("proc { proc { _1 } }", "proc { proc { _1 } }"),
            ("proc { |x| proc { x } }", "proc { |x| proc { x } }"),
        ];
        let expected = "FTTTFTFTTTTTFFTFTFTFFFTFFTFFTFFTFTFFFFFTTT";
        assert_eq!(pairs.len(), expected.len());
        for ((a, b), e) in pairs.iter().zip(expected.chars()) {
            assert_eq!(same_stmts(a, b, false), e == 'T', "{a:?} vs {b:?}");
        }
    }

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

    #[test]
    fn keeps_a_sign_before_a_signed_literal() {
        // Parser: (send (int -1) :-@), (send (float -1.0) :-@).
        assert!(!folds("- -1"));
        assert!(!folds("- -1.0"));
        assert!(!folds("+ -1"));
        assert!(!folds("-(1)"));
    }

    /// The operand and literal sources when the first statement of `src`, a
    /// call, folds as a signed literal under a postfix chain.
    fn operand(src: &str) -> Option<(String, String)> {
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let stmt = program.statements().body().iter().next().unwrap();
        let text = |n: &ruby_prism::Node<'_>| {
            String::from_utf8_lossy(n.location().as_slice()).into_owned()
        };
        super::signed_numeric_operand(&stmt.as_call_node()?).map(|(o, l)| (text(&o), text(&l)))
    }

    #[test]
    fn folds_a_sign_through_a_postfix_chain() {
        let pair = |o: &str, l: &str| Some((o.to_string(), l.to_string()));
        assert_eq!(operand("- 1"), pair("1", "1"));
        assert_eq!(operand("- 1.times { }"), pair("1.times { }", "1"));
        assert_eq!(operand("+ 1.5.abs.to_s"), pair("1.5.abs.to_s", "1.5"));
        assert_eq!(operand("- 1[0]"), pair("1[0]", "1"));
        assert_eq!(operand("- 1.**(2)"), pair("1.**(2)", "1"));
        assert_eq!(operand("- 2 ** 2"), None);
        assert_eq!(operand("- -1.abs"), None);
        assert_eq!(operand("-(1).abs"), None);
        assert_eq!(operand("-1.abs"), None);
        assert_eq!(operand("- x.abs"), None);
    }

    /// `code` as a file (in a method when it calls `yield` or `super`,
    /// which only parse there; constant assignments only parse outside).
    fn wrap(code: &str) -> String {
        if code.contains("yield") || code.contains("super") {
            format!("def m\n{code}\nend\n")
        } else {
            format!("{code}\n")
        }
    }

    /// The statements of `wrap`'s file (of the method, if any).
    fn statements(src: &str, f: impl FnOnce(&[ruby_prism::Node<'_>])) {
        let parse = ruby_prism::parse(src.as_bytes());
        assert!(parse.errors().next().is_none(), "{src}");
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let top: Vec<_> = program.statements().body().iter().collect();
        match top[0].as_def_node().filter(|_| top.len() == 1) {
            Some(def) => {
                let body = def.body().unwrap();
                let list: Vec<_> = body.as_statements_node().unwrap().body().iter().collect();
                f(&list);
            }
            None => f(&top),
        }
    }

    /// Whether the last two statements of `a` and `b` (one per line)
    /// serialize alike.
    fn same(a: &str, b: &str) -> bool {
        let src = wrap(&format!("{a}\n{b}"));
        let mut result = false;
        statements(&src, |body| {
            let [.., x, y] = body else {
                panic!("{src}");
            };
            result = super::parser_sexp(src.as_bytes(), x) == super::parser_sexp(src.as_bytes(), y);
        });
        result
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
            ("foo { _1 }", "foo { _1; }"),
            ("foo { |a| }", "foo { |a,| }"),
            ("foo do |x|\n  x.bar(1)\nend", "foo { |x| x.bar 1 }"),
            ("foo { |x| [x, 1] }", "foo {|x|[x,1]}"),
            // A heredoc body follows the block; `<<~` compares dedented.
            ("foo { <<~T }\n  a\nT", "foo { <<~T }\n    a\nT"),
            ("foo { <<~T }\n  a\nT", "foo do <<~T end\n  a\nT"),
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
            ("a rescue b", "a  rescue  b"),
            ("begin; a; rescue; b; end", "begin\n a\nrescue\n b\nend"),
            (
                "begin; a; rescue A, B => e; b; end",
                "begin a; rescue A,B=>e then b end",
            ),
            ("begin; a; rescue; else; end", "begin; a; rescue; end"),
            ("begin; a; ensure; end", "begin a ensure end"),
            ("foo do; a; rescue; b; end", "foo { a rescue b }"),
            ("foo do; ensure; end", "foo do ensure end"),
            ("begin a end while b", "begin; a; end while b"),
            ("a, b = 1, 2", "a,b=1,2"),
            ("a, b = 1, 2", "(a, b) = [1, 2]"),
            ("a.b, c[1] = d", "a.b,c[1]=d"),
            ("A += 1", "A  +=  1"),
            ("A::B ||= 1", "A::B||=1"),
            ("a.b += 1", "a.b+=1"),
            ("a[1] ||= 2", "a[1]||=2"),
            ("a::b += 1", "a.b += 1"),
            ("A::B = 1", "A::B=1"),
            ("super(1, 2)", "super 1, 2"),
            ("case x; in 1 then a; end", "case x\nin 1\n  a\nend"),
            ("case x; in [a, *b]; end", "case x; in a, *b; end"),
            ("case x; in {a: 1}; end", "case x; in a: 1; end"),
            ("case x; in Foo(a); end", "case x; in Foo[a]; end"),
            (
                "case x; in Integer => n if n > 0; end",
                "case x; in Integer=>n if n>0 then end",
            ),
            ("case x; in 1; else; end", "case x; in 1; else\nend"),
            ("x => {a:}", "x => {a: }"),
            ("case x; in [a,]; end", "case x; in a,; end"),
            (
                "a = 1\ncase x; in ^a | ^(a); end",
                "case x; in ^a|^(a) then end",
            ),
            ("case x; in [*, 1, *r]; end", "case x; in [*,1,*r]; end"),
            (
                "case x; in {a: 1, **nil}; end",
                "case x; in {a: 1,**nil}; end",
            ),
            ("foo { it }", "foo {it}"),
            ("foo do 1; rescue; 2 end", "foo do\n 1\nrescue\n 2\nend"),
            ("begin; 1; rescue; 2; end", "begin 1 rescue 2 end"),
            ("b while a", "while a do b end"),
            ("a, b = 1, 2", "(a, b) = 1, 2"),
            ("(a rescue # c\n b)", "(a rescue b)"),
            ("case a\nwhen 1 # c\n 2\nend", "case a\nwhen 1\n 2\nend"),
            ("class A # c\nend", "class A\nend"),
            ("def f() end", "def f; end"),
            ("def f(a) = a", "def f(a); a; end"),
            ("def f; 1; rescue; 2; end", "def f\n1\nrescue\n2\nend"),
            ("def (a).b; end", "def a.b; end"),
            ("def f(...) = g(...)", "def f(...); g(...); end"),
            (
                "def self.f(a, b = 1, *c, d, e:, f: 2, **g, &h) = 1",
                "def self.f a, b=1, *c, d, e:, f:2, **g, &h; 1 end",
            ),
        ];
        let mut bad = vec![];
        for (a, b) in equal {
            if !same(a, b) {
                bad.push(format!("{a:?} == {b:?}"));
            }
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
            ("foo { |a| }", "foo { |(a)| }"),
            ("foo { |a,| }", "foo { |(a)| }"),
            ("foo { |a| }", "foo { |a, b| }"),
            ("foo { |a,| }", "foo { |a, b| }"),
            ("foo { _1 }", "foo { |a| a }"),
            ("foo { it }", "foo { |a| a }"),
            ("foo { _1 }", "foo { it }"),
            ("foo { <<~T }\n  a\nT", "foo { <<~T }\n  b\nT"),
            (
                "foo { bar(<<~T) }\n  a\n  #{x}\nT",
                "foo { bar(<<~T) }\n  a\n  #{y}\nT",
            ),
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
            ("a rescue b", "a rescue c"),
            ("x = a rescue b", "x = (a rescue b)"),
            ("begin; a; rescue; b; end", "begin; a; rescue A; b; end"),
            (
                "begin; a; rescue A => e; end",
                "begin; a; rescue A => f; end",
            ),
            ("begin; a; rescue; else; b; end", "begin; a; rescue; b; end"),
            ("begin; a; ensure; b; end", "begin; a; rescue; b; end"),
            ("begin; a; ensure; end", "begin; a; end"),
            ("begin a end while b", "begin a end until b"),
            ("a, = 1", "a, * = 1"),
            ("a, b = c", "b, a = c"),
            ("(a, b), c = d", "a, b, c = d"),
            ("A += 1", "A -= 1"),
            ("A ||= 1", "::A ||= 1"),
            ("a.b += 1", "a&.b += 1"),
            ("a[1] += 2", "a[2] += 2"),
            ("a.b ||= 1", "a.b &&= 1"),
            ("case x; in 1; else; end", "case x; in 1; end"),
            ("case x; in [a]; end", "case x; in [a,]; end"),
            ("case x; in a if b; end", "case x; in a unless b; end"),
            (
                "case x; in Integer => n; end",
                "case x; in Integer => m; end",
            ),
            ("x in a", "x => a"),
            ("case x; in {a:}; end", "case x; in {a: a}; end"),
            ("case x; in [*, a, *]; end", "case x; in [*, a]; end"),
            ("case x; in {a: 1}; end", "case x; in {a: 1, **nil}; end"),
            ("begin; a; rescue => e; end", "begin; a; rescue => @e; end"),
            ("A::B = 1", "A::C = 1"),
            (
                "begin; a; rescue A; rescue B; end",
                "begin; a; rescue A, B; end",
            ),
            ("def f(a); end", "def f(b); end"),
            ("def f; 1; end", "def f; 2; end"),
            ("def self.f; end", "def f; end"),
            ("def f(a = 1); end", "def f(a = 2); end"),
            ("def f(*a); end", "def f(a); end"),
            ("def f(&a); end", "def f(&); end"),
            ("class A; 1 end", "class A; 2 end"),
        ];
        for (a, b) in different {
            if same(a, b) {
                bad.push(format!("{a:?} != {b:?}"));
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    }

    /// parser_whitequark folds a spaced sign into the literal under a postfix
    /// chain; Prism's translation keeps the `-@` send (upstream under 3.2
    /// and 3.4).
    #[test]
    fn signed_literal_under_a_chain_folds_under_whitequark() {
        let pairs = [
            // (a, b, parser_whitequark, parser_prism)
            ("- 1.abs", "-1.abs", true, false),
            ("- 1.abs.to_s", "-1.abs.to_s", true, false),
            ("- 1.times {}", "-1.times {}", true, false),
            ("- 2 ** 2", "-2 ** 2", true, true),
            ("- 1.abs", "- 2.abs", false, false),
        ];
        for (a, b, wq, prism) in pairs {
            let src = format!("{a}\n{b}\n");
            statements(&src, |body| {
                for (fold, want) in [(true, wq), (false, prism)] {
                    let eq = super::ParserEq {
                        src: src.as_bytes(),
                        file_path: None,
                        fold_signed_numeric: fold,
                        legacy_static_regexp: false,
                        it_blocks: false,
                        stale_heredoc_hash: false,
                        transcoded: false,
                        numblock: true,
                    };
                    assert_eq!(
                        eq.sexp(&body[0]) == eq.sexp(&body[1]),
                        want,
                        "{a} == {b} ({fold})"
                    );
                }
            });
        }
    }

    /// Parser makes a `dsym` (one `str` per source line) of a quoted symbol
    /// or label spanning lines; checked against upstream under both engines.
    #[test]
    fn multi_line_symbols_are_dsym() {
        let sexp = |src: &str| {
            let parse = ruby_prism::parse(src.as_bytes());
            let root = parse.node();
            let program = root.as_program_node().unwrap();
            let stmt = program.statements().body().iter().next().unwrap();
            let node = match stmt.as_hash_node() {
                Some(h) => h
                    .elements()
                    .iter()
                    .next()
                    .unwrap()
                    .as_assoc_node()
                    .unwrap()
                    .key(),
                None => stmt,
            };
            String::from_utf8(super::parser_sexp(src.as_bytes(), &node)).unwrap()
        };
        for src in [
            ":\"a\nb\"",
            ":'a\nb'",
            "%s(a\nb)",
            ":\"\na\"",
            "{\"a\nb\": 1}",
            "{'a\nb': 1}",
        ] {
            assert!(
                sexp(src).starts_with("(dsym (str"),
                "{src:?}: {}",
                sexp(src)
            );
        }
        for src in [
            "%s(a\n)",
            ":\"a\\nb\"",
            ":\"a\\\nb\"",
            ":a",
            "{a: 1}",
            "{\"a\": 1}",
        ] {
            assert!(sexp(src).starts_with("(sym "), "{src:?}: {}", sexp(src));
        }
        assert_eq!(sexp(":\"a\nb\""), sexp("%s(a\nb)"));
        assert_eq!(sexp(":\"a\nb\""), sexp("{\"a\nb\": 1}"));
        assert_ne!(sexp(":\"a\nb\""), sexp(":\"a\\nb\""));
    }

    /// A raw line's line-end escapes: the Parser gem decodes every escape,
    /// Prism's translation counts only `\n` (and drops the unescaped lines
    /// its count leaves over). Upstream under each engine:
    /// `"\x0a⏎b"` is `(dstr (str "\n\n") (str "b"))` / `(dstr (str "\n") (str "\n"))`.
    #[test]
    fn transcoded_strings_compare_as_parser_reencodes_them() {
        // `a` and `b` are the two statements of an ISO-8859-1 source.
        let equal = |a: &[u8], b: &[u8]| {
            let src = [b"# encoding: iso-8859-1\n" as &[u8], a, b"\n", b, b"\n"].concat();
            let parse = ruby_prism::parse(&src);
            let root = parse.node();
            let program = root.as_program_node().unwrap();
            let nodes: Vec<_> = program.statements().body().iter().collect();
            super::ParserEq {
                src: &src,
                file_path: None,
                fold_signed_numeric: true,
                legacy_static_regexp: false,
                it_blocks: false,
                stale_heredoc_hash: false,
                transcoded: true,
                numblock: true,
            }
            .equal(&nodes[0], &nodes[1])
        };
        assert!(equal(b"\"\xe9\"", b"\"\\u00e9\""));
        assert!(equal(b"'\xe9'", b"\"\\u{e9}\""));
        assert!(equal(b"\"\xe9\"", b"\"\\xC3\\xA9\""));
        assert!(!equal(b"\"\xe9\"", b"\"\\xE9\""));
        assert!(!equal(b"\"\xe9\"", b"\"\\351\""));
        assert!(equal(b"\"\\xE9\"", b"\"\\351\""));
        assert!(!equal(b"\"\xe9\\M-\\n\"", b"\"\xe9\\n\""));
        // Source bytes that happen to spell the re-encoded value.
        assert!(!equal(b"\"\xe9\\n\"", b"\"\xc3\xa9\n\""));
        assert!(equal(b"\"\xe9\n\"", b"\"\xe9\n\""));
        assert!(!equal(b"%w(\xe9\\n)", b"[\"\xe9\\n\"]"));
        assert!(equal(b"%w(\xe9\\n)", b"%w(\xe9\\n)"));
        assert!(equal(b"%W(\xe9\\n)", b"[\"\xe9\\n\"]"));
        assert!(equal(b":\xe9", b":\"\\u00e9\""));
        assert!(equal(b"%i(\xe9)", b"[:\"\\u00e9\"]"));
        assert!(!equal(b":\xe9", b":\"\\xE9\""));
        assert!(equal(b"%I(\xe9\\n)", b"[:\"\xe9\\n\"]"));
        assert!(!equal(b"%i(\xe9\\n)", b"[:\"\xe9\\n\"]"));
        assert!(!equal(b"%s(\xe9\\))", b":'\xe9\\)'"));
        assert!(!equal(b"%q(\xe9\\)\n)", b"'\xe9\\)\n'"));
    }

    #[test]
    fn line_end_escapes_split_by_engine() {
        let sexp = |src: &str, whitequark: bool| {
            let parse = ruby_prism::parse(src.as_bytes());
            let root = parse.node();
            let program = root.as_program_node().unwrap();
            let node = program.statements().body().iter().next().unwrap();
            let eq = super::ParserEq {
                src: src.as_bytes(),
                file_path: None,
                fold_signed_numeric: whitequark,
                legacy_static_regexp: false,
                it_blocks: false,
                stale_heredoc_hash: false,
                transcoded: false,
                numblock: true,
            };
            String::from_utf8(eq.sexp(&node)).unwrap()
        };
        let cases = [
            (
                "\"\\x0a\nb\"",
                "(dstr (str 2:\n\n) (str 1:b))",
                "(dstr (str 1:\n) (str 1:\n))",
            ),
            (
                "\"\\u{a}\\012\nb\"",
                "(dstr (str 3:\n\n\n) (str 1:b))",
                "(dstr (str 1:\n) (str 1:\n))",
            ),
            (
                "\"\\cj\nb\"",
                "(dstr (str 2:\n\n) (str 1:b))",
                "(dstr (str 1:\n) (str 1:\n))",
            ),
            (
                "\"\\n\nb\"",
                "(dstr (str 2:\n\n) (str 1:b))",
                "(dstr (str 2:\n\n) (str 1:b))",
            ),
            (
                ":\"\\x0a\nb\"",
                "(dsym (str 2:\n\n) (str 1:b))",
                "(dsym (str 1:\n) (str 1:\n))",
            ),
            (
                "\"a\\\nb\nc\"",
                "(dstr (str 3:ab\n) (str 1:c))",
                "(dstr (str 3:ab\n) (str 1:c))",
            ),
            (
                ":\"a\r\nb\"",
                "(dsym (str 2:a\n) (str 1:b))",
                "(dsym (str 2:a\n) (str 1:b))",
            ),
            (
                "'a\r\nb\r\nc'",
                "(dstr (str 2:a\n) (str 2:b\n) (str 1:c))",
                "(dstr (str 2:a\n) (str 2:b\n) (str 1:c))",
            ),
            (
                "\"a\\\r\nb\nc\"",
                "(dstr (str 3:ab\n) (str 1:c))",
                "(dstr (str 3:ab\n) (str 1:c))",
            ),
        ];
        for (src, wq, prism) in cases {
            assert_eq!(sexp(src, true), wq, "{src:?} parser_whitequark");
            assert_eq!(sexp(src, false), prism, "{src:?} parser_prism");
        }
    }

    /// The node kinds serialized structurally, not by Prism kind and text.
    #[test]
    fn serializes_clauses_assignments_and_patterns_structurally() {
        let kinds = [
            "a rescue b",
            "begin; a; rescue A, *B => e.f; b; rescue => c[1]; else; d; ensure; e; end",
            "begin; a; rescue => B::C; end",
            "foo do; a; rescue; b; end",
            "begin; a; end until b",
            "a, (b, *c), *, D::E, @f = g",
            "A::B ||= 1",
            "a&.b += 1",
            "a[1, 2] &&= 3",
            "super(1, &b)",
            "case x; in [1, *] | {b: [*, 1, *]} => c if d; in Foo(e:, **nil); else f; end",
            "x in ^(1)",
        ];
        for k in kinds {
            let src = wrap(k);
            statements(&src, |body| {
                let sexp = super::parser_sexp(src.as_bytes(), &body[0]);
                let text = String::from_utf8_lossy(&sexp);
                // `generic` writes a Prism kind (`Discriminant(..)`).
                assert!(!text.contains("Discriminant"), "{k}: {text}");
            });
        }
    }

    /// `same` with the given `numblock`/`it_blocks`.
    fn same_at(a: &str, b: &str, numblock: bool, it_blocks: bool) -> bool {
        let src = format!("{a}\n{b}\n");
        let mut result = false;
        statements(&src, |body| {
            let eq = super::ParserEq {
                src: src.as_bytes(),
                file_path: None,
                fold_signed_numeric: false,
                legacy_static_regexp: false,
                it_blocks,
                stale_heredoc_hash: false,
                transcoded: false,
                numblock,
            };
            result = eq.sexp(&body[0]) == eq.sexp(&body[1]);
        });
        result
    }

    /// Upstream under Ruby 2.6 (both off), 3.3 (`it_blocks` off) and 3.4.
    #[test]
    fn numbered_and_it_blocks_follow_the_target() {
        let pairs = [
            // (a, b, 2.6, 3.3, 3.4)
            ("foo { _1 }", "foo { _1() }", true, false, false),
            ("-> { _1 }", "lambda { _1() }", true, false, false),
            ("foo { it }", "foo { it() }", true, true, false),
            ("foo { _2 }", "foo { _1 }", false, false, false),
        ];
        for (a, b, v26, v33, v34) in pairs {
            assert_eq!(same_at(a, b, false, false), v26, "2.6: {a} == {b}");
            assert_eq!(same_at(a, b, true, false), v33, "3.3: {a} == {b}");
            assert_eq!(same_at(a, b, true, true), v34, "3.4: {a} == {b}");
        }
    }
}
