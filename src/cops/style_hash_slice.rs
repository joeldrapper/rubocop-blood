//! `Style/HashSlice`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) is the `HashSubset` mixin (shared with
//! `Style/HashExcept`) with `semantically_slice_method?` and `slice`. Its
//! `on_send`/`on_csend` (`reject`/`select`/`filter`) looks at the node's
//! parent `block`. Parser-vs-Prism mapping:
//!
//! * `(block (call _ _) (args $(arg _key) $(arg _)) body)`: a `CallNode`
//!   (`.` or `&.`) without arguments whose `block` is a `BlockNode` whose
//!   parameters are exactly two `RequiredParameterNode`s (an
//!   `ImplicitRestNode` from `|k, v,|` is allowed: Parser gives the same
//!   `args`), no block-locals. `_key` unifies: `(lvar _key)` is a
//!   `LocalVariableReadNode` named like the first parameter. A body is a
//!   `StatementsNode` with one statement (anything else is a Parser
//!   `begin`/`rescue`/...).
//! * `(send ...)` in the body: a `CallNode` without `&.` or literal block,
//!   with exactly one Parser argument (a `&blk` counts). `!x`, `x.!` and
//!   `not x` are `(send x :!)`; `!(...)` has a `begin` receiver.
//! * `range_include?`: a `RangeNode` first argument, or a receiver that is
//!   one under `ParenthesesNode`s (Parser `begin`, first child). A missing
//!   receiver (`include?(k)`) or empty parentheses raise `NoMethodError`
//!   (`nil.begin_type?`), reproduced as a cop error at the `select` node.
//! * `except_key.type?(:sym, :str)` (only when the unnegated body is
//!   `==`/`!=`): a one-line `SymbolNode`/`StringNode`, a `?a`, a heredoc with
//!   one body line, `__FILE__`. Multi-line literals are `dstr`/`dsym`.
//! * `literal?`: Parser's `LITERALS` (str/dstr/xstr/int/float/rational/
//!   complex/sym/dsym/array/hash/regexp/true/false/nil/ranges, plus
//!   `__FILE__`/`__LINE__`); anything else is splatted (`*key`).
//! * Quirk kept: `not k == x` is a negated `==`, which upstream treats as
//!   a slice and does not restrict to sym/str keys.
//! * Correction: `replace` of `selector..block end` (edits).

use super::util::{literal_block, offense, parser_args};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/HashSlice";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashSlice),
    notes: "zero diffs: spec corpus, 5 repos src/default, rubocop spec suite, -a/-A on the repos and the spec mini corpus, adversarial inputs with ActiveSupportExtensionsEnabled true/false and TargetRubyVersion 2.4/3.4 (csend, `not`, parens, %w/%i/%W/%I keys with escapes, heredocs, multi-line strings, block params/numblock/itblock, CRLF, Latin-1, Shift_JIS); upstream's `nil.begin_type?` NoMethodError reproduced",
};

pub struct HashSlice;

struct Cfg {
    active_support: bool,
}

impl super::NativeCop for HashSlice {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            active_support: config
                .all_cops("ActiveSupportExtensionsEnabled")
                .is_some_and(Value::truthy),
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
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    cfg: &'a Cfg,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

/// The block body's subset `send`, its method name, and whether it was
/// wrapped in `!` (`block_with_first_arg_check?` with its captures).
struct Matched<'pr> {
    key_name: Vec<u8>,
    value_name: Vec<u8>,
    send: CallNode<'pr>,
    /// The block body (the `!` send when negated).
    body: CallNode<'pr>,
}

/// A Parser `send` (no `&.`, no literal block) with exactly one argument.
fn one_arg_send<'pr>(n: &Node<'pr>) -> Option<(CallNode<'pr>, Node<'pr>)> {
    let c = n.as_call_node()?;
    if c.is_safe_navigation() || literal_block(&c).is_some() {
        return None;
    }
    let args = parser_args(c.arguments(), c.block());
    if args.len() != 1 {
        return None;
    }
    let arg = args.into_iter().next()?;
    Some((c, arg))
}

fn is_lvar(n: &Node<'_>, name: &[u8]) -> bool {
    n.as_local_variable_read_node()
        .is_some_and(|l| l.name().as_slice() == name)
}

/// `{(lvar _key) $_ _ | _ $_ (lvar _key)}` on a one-argument send.
fn key_send<'pr>(n: &Node<'pr>, key: &[u8]) -> Option<CallNode<'pr>> {
    let (c, arg) = one_arg_send(n)?;
    if c.receiver().is_some_and(|r| is_lvar(&r, key)) || is_lvar(&arg, key) {
        Some(c)
    } else {
        None
    }
}

fn block_with_first_arg_check<'pr>(block: &BlockNode<'pr>) -> Option<Matched<'pr>> {
    let bp = block.parameters()?.as_block_parameters_node()?;
    if bp.locals().iter().next().is_some() {
        return None;
    }
    let ps = bp.parameters()?;
    if ps.optionals().iter().next().is_some()
        || ps.posts().iter().next().is_some()
        || ps.keywords().iter().next().is_some()
        || ps.keyword_rest().is_some()
        || ps.block().is_some()
        || ps
            .rest()
            .is_some_and(|r| r.as_implicit_rest_node().is_none())
    {
        return None;
    }
    let reqs: Vec<_> = ps.requireds().iter().collect();
    if reqs.len() != 2 {
        return None;
    }
    let key_name = reqs[0]
        .as_required_parameter_node()?
        .name()
        .as_slice()
        .to_vec();
    let value_name = reqs[1]
        .as_required_parameter_node()?
        .name()
        .as_slice()
        .to_vec();
    let stmts = block.body()?.as_statements_node()?.body();
    if stmts.len() != 1 {
        return None;
    }
    let stmt = stmts.iter().next()?;
    if let Some(send) = key_send(&stmt, &key_name) {
        let body = stmt.as_call_node()?;
        return Some(Matched {
            key_name,
            value_name,
            send,
            body,
        });
    }
    // (send $(send ...) :!)
    let bang = stmt.as_call_node()?;
    if bang.name().as_slice() != b"!"
        || bang.is_safe_navigation()
        || literal_block(&bang).is_some()
        || !parser_args(bang.arguments(), bang.block()).is_empty()
    {
        return None;
    }
    let send = key_send(&bang.receiver()?, &key_name)?;
    Some(Matched {
        key_name,
        value_name,
        send,
        body: bang,
    })
}

const SUBSET_METHODS: &[&[u8]] = &[b"==", b"!=", b"eql?", b"include?"];
const AS_SUBSET_METHODS: &[&[u8]] = &[b"==", b"!=", b"eql?", b"include?", b"in?", b"exclude?"];

fn first_arg<'pr>(c: &CallNode<'pr>) -> Node<'pr> {
    parser_args(c.arguments(), c.block())
        .into_iter()
        .next()
        .expect("one argument")
}

/// Parser `begin` (`(...)`): its first child node, `None` for `()`.
fn begin_first_child<'pr>(n: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    let p = n.as_parentheses_node()?;
    Some(p.body().and_then(|b| match b.as_statements_node() {
        Some(s) => s.body().iter().next(),
        None => Some(b),
    }))
}

impl Walker<'_, '_> {
    fn on_send<'pr>(&mut self, node: &CallNode<'pr>) {
        if !matches!(node.name().as_slice(), b"reject" | b"select" | b"filter") {
            return;
        }
        let Some(block) = literal_block(node) else {
            return;
        };
        // `(call _ _)`: no arguments (a literal block excludes a `&blk`).
        if node.arguments().is_some() {
            return;
        }
        let Some(m) = block_with_first_arg_check(&block) else {
            return;
        };
        let Some(ok) = self.extracts_hash_subset(node, &m) else {
            return; // cop error recorded
        };
        if !ok {
            return;
        }
        let key = self.except_key(&m);
        if !safe_to_register_offense(&m, &key, self.file.source.raw.as_slice()) {
            return;
        }
        if !semantically_slice_method(node, &m) {
            return;
        }
        let key_source = self.except_key_source(&key);
        let preferred = format!("slice({key_source})");
        let begin = node.message_loc().expect("selector").start() as usize;
        let end = block.closing_loc().end() as usize;
        let message = format!("Use `{preferred}` instead.");
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: preferred.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// `extracts_hash_subset?`; `None` when upstream raises.
    fn extracts_hash_subset(&self, node: &CallNode<'_>, m: &Matched<'_>) -> Option<bool> {
        let method = m.send.name();
        let method = method.as_slice();
        let supported = if self.cfg.active_support {
            AS_SUBSET_METHODS
        } else {
            SUBSET_METHODS
        };
        if !supported.contains(&method) {
            return Some(false);
        }
        match self.range_include(&m.send) {
            None => {
                self.no_method_error(node);
                return None;
            }
            Some(true) => return Some(false),
            Some(false) => {}
        }
        Some(match method {
            b"include?" | b"exclude?" => self.slices_key(m, false),
            b"in?" => self.slices_key(m, true),
            _ => true,
        })
    }

    /// `range_include?`; `None` for `nil.begin_type?`.
    fn range_include(&self, send: &CallNode<'_>) -> Option<bool> {
        if first_arg(send).as_range_node().is_some() {
            return Some(true);
        }
        let mut receiver = send.receiver();
        loop {
            let r = receiver?;
            match begin_first_child(&r) {
                Some(child) => receiver = child,
                None => return Some(r.as_range_node().is_some()),
            }
        }
    }

    fn no_method_error(&self, node: &CallNode<'_>) {
        let src = self.file.source;
        let begin = node.location().start() as usize;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(super::util::line0(src, begin) as u64 + 1),
            column: Some(super::util::column(src, begin) as u64),
            class: "NoMethodError".into(),
            message: "undefined method `begin_type?' for nil".into(),
        });
    }

    fn source(&self, n: &Node<'_>) -> String {
        let (b, e) = range(n);
        self.file.source.text(b, e).into_owned()
    }

    fn slices_key(&self, m: &Matched<'_>, receiver: bool) -> bool {
        let recv = m.send.receiver().expect("receiver checked");
        let arg = first_arg(&m.send);
        if is_lvar(&recv, &m.value_name) || is_lvar(&arg, &m.value_name) {
            return false;
        }
        let n = if receiver { recv } else { arg };
        self.source(&n).as_bytes() == m.key_name.as_slice()
    }

    fn except_key<'pr>(&self, m: &Matched<'pr>) -> Node<'pr> {
        let lhs = m.send.receiver().expect("receiver checked");
        if self.source(&lhs).as_bytes() == m.key_name.as_slice() {
            first_arg(&m.send)
        } else {
            lhs
        }
    }

    fn except_key_source(&self, key: &Node<'_>) -> String {
        if let Some(a) = key.as_array_node() {
            let percent = a
                .opening_loc()
                .is_some_and(|o| o.as_slice().starts_with(b"%"));
            let parts: Vec<String> = a
                .elements()
                .iter()
                .map(|e| {
                    if percent {
                        self.decorate_source(&e)
                    } else {
                        self.source(&e)
                    }
                })
                .collect();
            return parts.join(", ");
        }
        if is_literal(key) {
            self.source(key)
        } else {
            format!("*{}", self.source(key))
        }
    }

    fn decorate_source(&self, v: &Node<'_>) -> String {
        let src = self.file.source.raw.as_slice();
        let s = self.source(v);
        if let Some(sym) = v.as_symbol_node() {
            if symbol_is_sym(src, &sym) {
                return format!(":{s}");
            }
            return format!(":\"{s}\"");
        }
        if v.as_interpolated_symbol_node().is_some() {
            return format!(":\"{s}\"");
        }
        if let Some(st) = v.as_string_node() {
            if string_is_str(src, &st) {
                let value = self.file.source.decode_bytes(st.unescaped());
                let mut out = String::from("'");
                for ch in value.chars() {
                    if ch == '\'' || ch == '\\' {
                        out.push('\\');
                    }
                    out.push(ch);
                }
                out.push('\'');
                return out;
            }
            return format!("\"{s}\"");
        }
        if v.as_interpolated_string_node().is_some() {
            return format!("\"{s}\"");
        }
        format!("'{s}'")
    }
}

/// Parser's `literal?` (`LITERALS`).
fn is_literal(n: &Node<'_>) -> bool {
    n.as_string_node().is_some()
        || n.as_interpolated_string_node().is_some()
        || n.as_x_string_node().is_some()
        || n.as_interpolated_x_string_node().is_some()
        || n.as_integer_node().is_some()
        || n.as_float_node().is_some()
        || n.as_rational_node().is_some()
        || n.as_imaginary_node().is_some()
        || n.as_symbol_node().is_some()
        || n.as_interpolated_symbol_node().is_some()
        || n.as_array_node().is_some()
        || n.as_hash_node().is_some()
        || n.as_keyword_hash_node().is_some()
        || n.as_regular_expression_node().is_some()
        || n.as_interpolated_regular_expression_node().is_some()
        || n.as_true_node().is_some()
        || n.as_false_node().is_some()
        || n.as_nil_node().is_some()
        || n.as_range_node().is_some()
        || n.as_source_file_node().is_some()
        || n.as_source_line_node().is_some()
}

fn safe_to_register_offense(m: &Matched<'_>, key: &Node<'_>, src: &[u8]) -> bool {
    if matches!(m.body.name().as_slice(), b"==" | b"!=") {
        is_sym_or_str(src, key)
    } else {
        true
    }
}

/// Parser `str` or `sym` (not `dstr`/`dsym`).
fn is_sym_or_str(src: &[u8], n: &Node<'_>) -> bool {
    if n.as_source_file_node().is_some() {
        return true;
    }
    if let Some(s) = n.as_string_node() {
        return string_is_str(src, &s);
    }
    if let Some(s) = n.as_symbol_node() {
        return symbol_is_sym(src, &s);
    }
    false
}

/// Whether a `StringNode` is a Parser `str` (not a `dstr`).
fn string_is_str(src: &[u8], s: &ruby_prism::StringNode<'_>) -> bool {
    let Some(open) = s.opening_loc() else {
        return true;
    };
    let open = open.as_slice();
    let cl = s.content_loc();
    let (cb, ce) = (cl.start() as usize, cl.end() as usize);
    if open.starts_with(b"<<") {
        return src[cb..ce].iter().filter(|&&b| b == b'\n').count() == 1;
    }
    if open == b"?" {
        return true;
    }
    let interpolating = !(open == b"'" || open.starts_with(b"%q"));
    if super::style_string_literals::line_chunks(src, cb, ce, interpolating).len() > 1 {
        return false;
    }
    !(open.starts_with(b"%") && s.unescaped().is_empty())
}

/// Whether a `SymbolNode` is a Parser `sym` (not a `dsym`).
fn symbol_is_sym(src: &[u8], s: &ruby_prism::SymbolNode<'_>) -> bool {
    if s.unescaped().is_empty() {
        return false;
    }
    let interpolating = s
        .opening_loc()
        .is_some_and(|o| o.as_slice().ends_with(b"\""));
    let vl = s.content_loc();
    let (vb, ve) = (vl.start() as usize, vl.end() as usize);
    super::style_string_literals::line_chunks(src, vb, ve, interpolating).len() == 1
}

/// `semantically_slice_method?` = `!semantically_except_method?`.
fn semantically_slice_method(node: &CallNode<'_>, m: &Matched<'_>) -> bool {
    let negated = m.body.name().as_slice() == b"!";
    let body = m.send.name();
    let body = body.as_slice();
    let included = |negated: bool| {
        if negated {
            body == b"exclude?"
        } else {
            body == b"include?" || body == b"in?"
        }
    };
    let except = if node.name().as_slice() == b"reject" {
        body == b"==" || body == b"eql?" || included(negated)
    } else {
        body == b"!=" || included(!negated)
    };
    !except
}
