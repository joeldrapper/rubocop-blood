//! `Style/HashExcept`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) is the `HashSubset` mixin (shared with
//! `Style/HashSlice`), ported here as [`hash_subset`] with
//! [`hash_subset::Subset::Except`]. The minimum target Ruby (3.0) is applied
//! by the runner.

use crate::config::{Config, CopConfig};

pub const COP_NAME: &str = "Style/HashExcept";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashExcept),
    notes: "0 diffs (offenses, -a, -A); `hash_subset` (the `HashSubset` mixin) is reusable by Style/HashSlice; reproduces upstream's NoMethodError on a receiverless or `()` receiver",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashExcept;

impl super::NativeCop for HashExcept {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(hash_subset::Configured::new(
            COP_NAME,
            hash_subset::Subset::Except,
            config,
        )))
    }
}

/// Upstream's `HashSubset` mixin (`Style/HashExcept`, `Style/HashSlice`).
///
/// `on_send` (and `on_csend`) for `reject`/`select`/`filter` whose parent is
/// the Parser `block`
///
/// ```text
/// (block (call _ _) (args $(arg _key) $(arg _))
///   {$(send {(lvar _key) $_ _ | _ $_ (lvar _key)})
///    (send $(send {(lvar _key) $_ _ | _ $_ (lvar _key)}) :!)})
/// ```
///
/// In Prism: a CallNode without arguments (any receiver, `.`, `&.` or `::`)
/// whose literal block is a plain block (numbered-parameter and `it` blocks
/// are `numblock`/`itblock`) with exactly two required parameters (an
/// implicit rest, `|k, v,|`, is still `(args (arg) (arg))`; block locals are
/// `shadowarg`s) and a body of one statement: a `send` (a CallNode without
/// `&.` or a literal block) with exactly one Parser argument (a `&blk`
/// counts), its receiver the key variable or its argument the key variable,
/// or `!`/`not` on such a send. Parentheses are a Parser `begin`, so they
/// never match.
///
/// Then, as upstream: the method must be `==`, `!=`, `eql?`, `include?` (and
/// `in?`, `exclude?` with `ActiveSupportExtensionsEnabled`); `range_include?`
/// rejects a range argument or a range receiver inside any number of
/// parentheses (taking a `begin`'s first child: a receiverless call or `()`
/// makes it call `begin_type?` on `nil`, a NoMethodError reproduced with
/// [`crate::cops::FileContext::cop_error`]); `include?`/`exclude?`/`in?` need
/// the key's source on the right side and no read of the value variable;
/// `==`/`!=` (not negated) need a Parser `sym`/`str` key (a multi-line or
/// concatenated string is a `dstr`, `__FILE__` is a `str`). The key's
/// source becomes the argument (`*` before a non-literal; an array's
/// elements spread, `%w`/`%i` elements requoted).
pub mod hash_subset {
    use crate::config::{Config, Value};
    use crate::cops::util::{BlockKind, block_kind, literal_block, offense, parser_sexp};
    use crate::cops::util::{column, line0, signed_numeric};
    use crate::cops::{ConfiguredCop, CopError, FileContext};
    use crate::offense::{Edit, Offense, Severity};
    use ruby_prism::{BlockNode, CallNode, Node, Visit};

    /// Which cop: `semantically_except_method?` or its negation.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Subset {
        Except,
        /// For `Style/HashSlice`, which shares this mixin.
        #[allow(dead_code)]
        Slice,
    }

    impl Subset {
        fn preferred_method_name(self) -> &'static str {
            match self {
                Subset::Except => "except",
                Subset::Slice => "slice",
            }
        }
    }

    /// The cop for one configuration.
    #[derive(Debug, Clone)]
    pub struct Configured {
        pub cop_name: &'static str,
        pub subset: Subset,
        /// `AllCops: ActiveSupportExtensionsEnabled`.
        pub active_support: bool,
        /// `parser_whitequark` folds `- 1` into one (literal) numeric.
        pub whitequark: bool,
    }

    impl Configured {
        pub fn new(cop_name: &'static str, subset: Subset, config: &Config) -> Configured {
            Configured {
                cop_name,
                subset,
                active_support: config
                    .all_cops("ActiveSupportExtensionsEnabled")
                    .is_some_and(Value::truthy),
                whitequark: config.parser_engine() == "parser_whitequark",
            }
        }
    }

    impl ConfiguredCop for Configured {
        fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
            let mut v = Checker {
                cfg: self,
                file,
                offenses: Vec::new(),
            };
            v.visit(&file.parse.node());
            v.offenses
        }
    }

    struct Checker<'a, 'f> {
        cfg: &'a Configured,
        file: &'a FileContext<'f>,
        offenses: Vec<Offense>,
    }

    /// The matched block body: the comparison `send` and whether a `!`
    /// wraps it.
    struct Matched<'pr> {
        key_name: Vec<u8>,
        value_name: Vec<u8>,
        send: CallNode<'pr>,
        negated: bool,
    }

    /// Upstream raised NoMethodError (`nil.begin_type?`).
    struct Raised;

    /// A Parser `send` (not `csend`, not wrapped in a `block`).
    fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
        let c = node.as_call_node()?;
        (!c.is_safe_navigation() && literal_block(&c).is_none()).then_some(c)
    }

    /// The call's Parser arguments (a `&blk` last).
    fn args<'pr>(c: &CallNode<'pr>) -> Vec<Node<'pr>> {
        crate::cops::util::parser_args(c.arguments(), c.block())
    }

    fn is_lvar(node: &Node<'_>, name: &[u8]) -> bool {
        node.as_local_variable_read_node()
            .is_some_and(|l| l.name().as_slice() == name)
    }

    /// `{(lvar _key) $_ _ | _ $_ (lvar _key)}` on a send's children.
    fn key_comparison(c: &CallNode<'_>, key: &[u8]) -> bool {
        let a = args(c);
        if a.len() != 1 {
            return false;
        }
        c.receiver().is_some_and(|r| is_lvar(&r, key)) || is_lvar(&a[0], key)
    }

    fn src<'s>(raw: &'s [u8], node: &Node<'_>) -> &'s [u8] {
        let l = node.location();
        &raw[l.start() as usize..l.end() as usize]
    }

    impl<'pr> Checker<'_, '_> {
        fn on_call(&mut self, call: &CallNode<'pr>) {
            if !matches!(call.name().as_slice(), b"reject" | b"select" | b"filter") {
                return;
            }
            let Some(block) = literal_block(call) else {
                return;
            };
            if call.arguments().is_some() {
                return;
            }
            let Some(m) = block_with_first_arg_check(&block) else {
                return;
            };
            let key = match self.extract_offense(&m) {
                Ok(Some(key)) => key,
                Ok(None) => return,
                Err(Raised) => {
                    let start = call.location().start() as usize;
                    let source = self.file.source;
                    self.file.cop_error(CopError {
                        cop: self.cfg.cop_name,
                        line: Some(line0(source, start) as u64 + 1),
                        column: Some(column(source, start) as u64),
                        class: "NoMethodError".into(),
                        message: "undefined method `begin_type?' for nil".into(),
                    });
                    return;
                }
            };
            let except = self.semantically_except_method(call, &m);
            let wanted = match self.cfg.subset {
                Subset::Except => except,
                Subset::Slice => !except,
            };
            if !wanted {
                return;
            }
            let Some(selector) = call.message_loc() else {
                return;
            };
            let begin = selector.start() as usize;
            let end = block.closing_loc().end() as usize;
            let preferred = format!("{}({key})", self.cfg.subset.preferred_method_name());
            self.offenses.push(offense(
                self.cfg.cop_name,
                Severity::Convention,
                format!("Use `{preferred}` instead."),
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

        /// `extract_offense`: the key's source, once `extracts_hash_subset?`
        /// and `safe_to_register_offense?` hold.
        fn extract_offense(&self, m: &Matched<'pr>) -> Result<Option<String>, Raised> {
            if !self.extracts_hash_subset(m)? {
                return Ok(None);
            }
            let key = except_key(&self.file.source.raw, m);
            if !self.safe_to_register_offense(m, &key) {
                return Ok(None);
            }
            Ok(Some(self.except_key_source(&key)))
        }

        fn extracts_hash_subset(&self, m: &Matched<'pr>) -> Result<bool, Raised> {
            let method = m.send.name();
            let method = method.as_slice();
            if !self.supported_subset_method(method) {
                return Ok(false);
            }
            if range_include(&m.send)? {
                return Ok(false);
            }
            let raw = &self.file.source.raw;
            Ok(match method {
                b"include?" | b"exclude?" => slices_key(raw, &m.send, false, m),
                b"in?" => slices_key(raw, &m.send, true, m),
                _ => true,
            })
        }

        fn supported_subset_method(&self, method: &[u8]) -> bool {
            matches!(method, b"==" | b"!=" | b"eql?" | b"include?")
                || (self.cfg.active_support && matches!(method, b"in?" | b"exclude?"))
        }

        fn semantically_except_method(&self, call: &CallNode<'_>, m: &Matched<'_>) -> bool {
            let name = m.send.name();
            let name = name.as_slice();
            let included = |negated: bool| {
                if negated {
                    name == b"exclude?"
                } else {
                    name == b"include?" || name == b"in?"
                }
            };
            if call.name().as_slice() == b"reject" {
                name == b"==" || name == b"eql?" || included(m.negated)
            } else {
                name == b"!=" || included(!m.negated)
            }
        }

        /// `==`/`!=` (the block's body itself, not under `!`) need a `sym`
        /// or `str` key.
        fn safe_to_register_offense(&self, m: &Matched<'_>, key: &Node<'_>) -> bool {
            let name = m.send.name();
            if !m.negated && matches!(name.as_slice(), b"==" | b"!=") {
                self.is_sym(key) || self.is_str(key)
            } else {
                true
            }
        }

        fn is_sym(&self, n: &Node<'_>) -> bool {
            n.as_symbol_node().is_some()
                && parser_sexp(&self.file.source.raw, n).starts_with(b"(sym")
        }

        fn is_str(&self, n: &Node<'_>) -> bool {
            n.as_source_file_node().is_some()
                || (n.as_string_node().is_some()
                    && parser_sexp(&self.file.source.raw, n).starts_with(b"(str"))
        }

        fn is_dstr(&self, n: &Node<'_>) -> bool {
            n.as_interpolated_string_node().is_some()
                || (n.as_string_node().is_some()
                    && parser_sexp(&self.file.source.raw, n).starts_with(b"(dstr"))
        }

        fn is_dsym(&self, n: &Node<'_>) -> bool {
            n.as_interpolated_symbol_node().is_some()
                || (n.as_symbol_node().is_some()
                    && parser_sexp(&self.file.source.raw, n).starts_with(b"(dsym"))
        }

        /// `Node#literal?`.
        fn is_literal(&self, n: &Node<'_>) -> bool {
            matches!(
                n,
                Node::StringNode { .. }
                    | Node::InterpolatedStringNode { .. }
                    | Node::XStringNode { .. }
                    | Node::InterpolatedXStringNode { .. }
                    | Node::IntegerNode { .. }
                    | Node::FloatNode { .. }
                    | Node::RationalNode { .. }
                    | Node::ImaginaryNode { .. }
                    | Node::SymbolNode { .. }
                    | Node::InterpolatedSymbolNode { .. }
                    | Node::ArrayNode { .. }
                    | Node::HashNode { .. }
                    | Node::KeywordHashNode { .. }
                    | Node::RegularExpressionNode { .. }
                    | Node::InterpolatedRegularExpressionNode { .. }
                    | Node::TrueNode { .. }
                    | Node::FalseNode { .. }
                    | Node::NilNode { .. }
                    | Node::RangeNode { .. }
                    | Node::SourceFileNode { .. }
                    | Node::SourceLineNode { .. }
            ) || (self.cfg.whitequark
                && n.as_call_node()
                    .is_some_and(|c| signed_numeric(&c).is_some()))
        }

        fn text(&self, n: &Node<'_>) -> String {
            let l = n.location();
            self.file
                .source
                .text(l.start() as usize, l.end() as usize)
                .into_owned()
        }

        fn except_key_source(&self, key: &Node<'_>) -> String {
            if let Some(array) = key.as_array_node() {
                let percent = array
                    .opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"%"));
                let parts: Vec<String> = array
                    .elements()
                    .iter()
                    .map(|v| {
                        if percent {
                            self.decorate_source(&v)
                        } else {
                            self.text(&v)
                        }
                    })
                    .collect();
                return parts.join(", ");
            }
            if self.is_literal(key) {
                self.text(key)
            } else {
                format!("*{}", self.text(key))
            }
        }

        fn decorate_source(&self, v: &Node<'_>) -> String {
            if self.is_dsym(v) {
                return format!(":\"{}\"", self.text(v));
            }
            if self.is_dstr(v) {
                return format!("\"{}\"", self.text(v));
            }
            if v.as_symbol_node().is_some() {
                return format!(":{}", self.text(v));
            }
            if let Some(s) = v.as_string_node() {
                let value = self.file.source.decode_bytes(s.unescaped());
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
            format!("'{}'", self.text(v))
        }
    }

    /// The block's Parser shape (`block_with_first_arg_check?`).
    fn block_with_first_arg_check<'pr>(block: &BlockNode<'pr>) -> Option<Matched<'pr>> {
        if block_kind(block) != BlockKind::Block {
            return None;
        }
        let params = block.parameters()?.as_block_parameters_node()?;
        if params.locals().iter().next().is_some() {
            return None;
        }
        let p = params.parameters()?;
        let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
        if !(rest_ok
            && p.optionals().iter().next().is_none()
            && p.posts().iter().next().is_none()
            && p.keywords().iter().next().is_none()
            && p.keyword_rest().is_none()
            && p.block().is_none())
        {
            return None;
        }
        let req: Vec<Node<'pr>> = p.requireds().iter().collect();
        if req.len() != 2 {
            return None;
        }
        let key = req[0].as_required_parameter_node()?;
        let value = req[1].as_required_parameter_node()?;
        let key_name = key.name().as_slice().to_vec();
        let stmts = block.body()?.as_statements_node()?;
        let mut it = stmts.body().iter();
        let body = it.next()?;
        if it.next().is_some() {
            return None;
        }
        let body = as_send(&body)?;
        let (send, negated) = if key_comparison(&body, &key_name) {
            (body, false)
        } else if body.name().as_slice() == b"!" && args(&body).is_empty() {
            let inner = as_send(&body.receiver()?)?;
            if !key_comparison(&inner, &key_name) {
                return None;
            }
            (inner, true)
        } else {
            return None;
        };
        Some(Matched {
            key_name,
            value_name: value.name().as_slice().to_vec(),
            send,
            negated,
        })
    }

    /// `range_include?`: a range argument, or a range receiver inside any
    /// number of `begin`s (each replaced by its first child).
    fn range_include(send: &CallNode<'_>) -> Result<bool, Raised> {
        if args(send)[0].as_range_node().is_some() {
            return Ok(true);
        }
        let mut receiver = send.receiver().ok_or(Raised)?;
        while let Some(paren) = receiver.as_parentheses_node() {
            let body = paren.body().ok_or(Raised)?;
            receiver = match body.as_statements_node() {
                Some(s) => s.body().iter().next().ok_or(Raised)?,
                None => body,
            };
        }
        Ok(receiver.as_range_node().is_some())
    }

    /// `slices_key?`: no read of the value variable on either side, and the
    /// receiver (`in?`) or first argument has the key's source.
    fn slices_key(raw: &[u8], send: &CallNode<'_>, receiver: bool, m: &Matched<'_>) -> bool {
        let recv = send.receiver().expect("checked by range_include");
        let first = args(send).remove(0);
        if is_lvar(&recv, &m.value_name) || is_lvar(&first, &m.value_name) {
            return false;
        }
        let node = if receiver { recv } else { first };
        src(raw, &node) == m.key_name.as_slice()
    }

    /// `except_key`: the side of the comparison whose source is not the
    /// key argument's (the argument when both are).
    fn except_key<'pr>(raw: &[u8], m: &Matched<'pr>) -> Node<'pr> {
        let lhs = m.send.receiver().expect("checked by range_include");
        if src(raw, &lhs) == m.key_name.as_slice() {
            args(&m.send).remove(0)
        } else {
            lhs
        }
    }

    impl<'pr> Visit<'pr> for Checker<'_, '_> {
        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            self.on_call(node);
            ruby_prism::visit_call_node(self, node);
        }
    }
}
