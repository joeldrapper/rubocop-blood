//! Parser node equality over Prism: a Parser-shaped serialization of a node
//! (`type` and `children`, not locations), so that two Prism nodes
//! serialize alike exactly when the Parser nodes upstream builds for them
//! are equal.
//!
//! Parser shapes reproduced: a call with a literal block is a `block` of
//! the call, its `args` and its body (`numblock` for `_1`), `-> {}` is a
//! `lambda` block (no `emit_lambda`; `|a|` is `(arg :a)`, no
//! `emit_procarg0`), `&blk` is a Parser argument, parentheses are `begin`, a
//! string literal spanning source lines is a `dstr` of one `str` per line
//! (a line continuation `\` inside an interpolating literal does not split),
//! `__FILE__`/`__LINE__` are `str`/`int` literals, `__ENCODING__` is
//! `Encoding::UTF_8`, `- 1` is `(int -1)` under parser_whitequark
//! (`fold_signed_numeric`), `-0.0` equals `0.0` (as `Float#eql?`/`#hash` treat
//! them), simple variable and constant assignments are `*asgn` nodes. Node
//! kinds without a dedicated case (`if`, `def`, `super`, a `rescue` block
//! body, ...) fall back to their source text plus what the text leaves out:
//! the line of each `__LINE__` (Parser's `int`) and each heredoc's body.
//!
//! Known gaps: a fallback compares by source text, so formatting
//! differences inside it (`if a then b end` vs `b if a`) make nodes unequal
//! that Parser finds equal, and a name read as a local in one place and as a
//! method call in another (`a`) compares equal. An `it` block is the `block`
//! with `(send nil :it)` that parser_whitequark (and Parser33 translation)
//! builds; Prism's translation for Ruby 3.4+ builds an `itblock`, so there
//! `proc { it }` also equals `proc { || it }`, which Parser does not. `_1`
//! is a `numblock` whatever the target version.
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
            open(out, b"int +");
            bytes(out, self.line(node).to_string().as_bytes());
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
            match literal_block(&n) {
                Some(b) => self.block(b.parameters(), b.body(), out, |out| self.send(&n, out)),
                None => self.send(&n, out),
            }
            return;
        } else if let Some(n) = node.as_lambda_node() {
            // `-> {}` is `lambda {}` (no `emit_lambda`).
            self.block(n.parameters(), n.body(), out, |out| {
                out.extend_from_slice(b"(send nil");
                bytes(out, b"lambda");
                out.push(b')');
            });
            return;
        } else if node.as_it_local_variable_read_node().is_some() {
            // `it` in a parameterless block: a `send` (see the module doc).
            out.extend_from_slice(b"(send nil");
            bytes(out, b"it");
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
        } else if let Some(n) = node.as_defined_node() {
            open(out, b"defined?");
            self.opt(out, Some(n.value()));
        } else {
            open(out, b"?");
            bytes(out, node.location().as_slice());
            self.hidden(node, out);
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

    /// A call without its literal block: `send`/`csend`.
    fn send(&self, n: &ruby_prism::CallNode<'_>, out: &mut Vec<u8>) {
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
    }

    /// A literal block on the call that `call` writes: `(block <call>
    /// <args> <body>)`, or `(numblock <call> <max> <body>)` for `_1`.
    fn block(
        &self,
        params: Option<Node<'_>>,
        body: Option<Node<'_>>,
        out: &mut Vec<u8>,
        call: impl FnOnce(&mut Vec<u8>),
    ) {
        let numbered = params
            .as_ref()
            .and_then(|p| p.as_numbered_parameters_node())
            .map(|p| p.maximum());
        open(
            out,
            if numbered.is_some() {
                b"numblock"
            } else {
                b"block"
            },
        );
        out.push(b' ');
        call(out);
        match numbered {
            Some(max) => bytes(out, max.to_string().as_bytes()),
            None => self.block_args(params, out),
        }
        match body.as_ref().map(|b| b.as_statements_node()) {
            Some(Some(s)) => {
                let stmts: Vec<Node<'_>> = s.body().iter().collect();
                match stmts.len() {
                    0 => out.extend_from_slice(b" nil"),
                    1 => self.opt(out, stmts.into_iter().next()),
                    _ => {
                        out.extend_from_slice(b" (begin");
                        for c in stmts {
                            self.opt(out, Some(c));
                        }
                        out.push(b')');
                    }
                }
            }
            // `do ... rescue ... end`: a source-text fallback.
            Some(None) => self.opt(out, body),
            None => out.extend_from_slice(b" nil"),
        }
        out.push(b')');
    }

    /// A block's ` (args ...)` for `|a, b = 1, *c, d, e:, f: 2, **g, &h; i|`.
    /// An `it` block has none (see the module doc).
    fn block_args(&self, params: Option<Node<'_>>, out: &mut Vec<u8>) {
        out.extend_from_slice(b" (args");
        if let Some(bp) = params.as_ref().and_then(|p| p.as_block_parameters_node()) {
            if let Some(p) = bp.parameters() {
                let params = p
                    .requireds()
                    .iter()
                    .chain(p.optionals().iter())
                    .chain(p.rest())
                    .chain(p.posts().iter())
                    .chain(p.keywords().iter())
                    .chain(p.keyword_rest())
                    .chain(p.block());
                for r in params {
                    self.param(&r, out);
                }
            }
            for l in &bp.locals() {
                self.param(&l, out);
            }
        }
        out.push(b')');
    }

    /// The Parser argument node of a block parameter, preceded by a space
    /// (nothing for the implicit rest of `|a,|`).
    fn param(&self, node: &Node<'_>, out: &mut Vec<u8>) {
        let named = |out: &mut Vec<u8>, tag: &[u8], name: Option<&[u8]>| {
            out.extend_from_slice(b" (");
            out.extend_from_slice(tag);
            if let Some(n) = name {
                bytes(out, n);
            }
            out.push(b')');
        };
        let valued = |out: &mut Vec<u8>, tag: &[u8], name: &[u8], value: Node<'_>| {
            out.extend_from_slice(b" (");
            out.extend_from_slice(tag);
            bytes(out, name);
            self.opt(out, Some(value));
            out.push(b')');
        };
        if let Some(n) = node.as_required_parameter_node() {
            named(out, b"arg", Some(n.name().as_slice()));
        } else if let Some(n) = node.as_optional_parameter_node() {
            valued(out, b"optarg", n.name().as_slice(), n.value());
        } else if let Some(n) = node.as_rest_parameter_node() {
            named(out, b"restarg", n.name().map(|c| c.as_slice()));
        } else if node.as_implicit_rest_node().is_some() {
            // `|a,|` is `|a|`.
        } else if let Some(n) = node.as_required_keyword_parameter_node() {
            named(out, b"kwarg", Some(n.name().as_slice()));
        } else if let Some(n) = node.as_optional_keyword_parameter_node() {
            valued(out, b"kwoptarg", n.name().as_slice(), n.value());
        } else if let Some(n) = node.as_keyword_rest_parameter_node() {
            named(out, b"kwrestarg", n.name().map(|c| c.as_slice()));
        } else if node.as_no_keywords_parameter_node().is_some() {
            named(out, b"kwnilarg", None);
        } else if let Some(n) = node.as_block_parameter_node() {
            named(out, b"blockarg", n.name().map(|c| c.as_slice()));
        } else if let Some(n) = node.as_block_local_variable_node() {
            named(out, b"shadowarg", Some(n.name().as_slice()));
        } else if let Some(n) = node.as_splat_node() {
            // The rest of a destructuring `(a, *b)`.
            let name = n.expression().and_then(|e| e.as_required_parameter_node());
            named(out, b"restarg", name.as_ref().map(|e| e.name().as_slice()));
        } else if let Some(n) = node.as_multi_target_node() {
            out.extend_from_slice(b" (mlhs");
            for p in n.lefts().iter().chain(n.rest()).chain(n.rights().iter()) {
                self.param(&p, out);
            }
            out.push(b')');
        } else {
            out.push(b' ');
            self.sx(node, out);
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
            backslashes = if b == b'\\' { backslashes + 1 } else { 0 };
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
    use super::{parser_sexp, signed_numeric};

    /// Whether the two statements of `a`, newline, `b` serialize alike.
    fn same(a: &str, b: &str) -> bool {
        let src = format!("{a}\n{b}\n");
        let parse = ruby_prism::parse(src.as_bytes());
        let root = parse.node();
        let program = root.as_program_node().unwrap();
        let stmts: Vec<_> = program.statements().body().iter().collect();
        assert_eq!(stmts.len(), 2, "{src}");
        parser_sexp(src.as_bytes(), &stmts[0]) == parser_sexp(src.as_bytes(), &stmts[1])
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
            assert_eq!(same(a, b), e == 'T', "{a:?} vs {b:?}");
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
}
