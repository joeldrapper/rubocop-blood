//! `Style/HashTransformKeys`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) is the `HashTransformMethod` mixin (shared with
//! `Style/HashTransformValues`, ported here as [`hash_transform_method`],
//! generic over which side is transformed) plus four node patterns. See the
//! mixin's docs for the Parser-vs-Prism mapping.

use crate::config::{Config, CopConfig};
use hash_transform_method::Side;

pub const COP_NAME: &str = "Style/HashTransformKeys";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&HashTransformKeys),
    notes: "verified 2026-12-05: 0 diffs (offenses, -a, -A) on spec corpus, 10 repo runs, rubocop spec suite (17), mini corpus, and scratch configs (Ruby 2.4-3.4, both parser engines, Safe/SafeAutoCorrect, AutoCorrect: false, ActiveSupportExtensionsEnabled; `&.`, numbered/it blocks, CRLF, Shift_JIS/binary, heredocs, comments); `.to_h` in a block body kept by Parser `==` (`parser_eq`)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct HashTransformKeys;

impl super::NativeCop for HashTransformKeys {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(hash_transform_method::Configured::new(
            COP_NAME,
            Side::Keys,
            cop_config,
            config,
        )))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// Upstream's `HashTransformMethod` mixin (and its `Autocorrection`), for
/// `Style/HashTransformKeys` ([`Side::Keys`]) and `Style/HashTransformValues`
/// ([`Side::Values`]).
///
/// The four patterns, in Parser terms and how they map onto Prism:
///
/// * `on_bad_each_with_object` (`on_block`): `(block (call #hash_receiver?
///   :each_with_object (hash)) (args (mlhs (arg k) (arg v)) (arg memo))
///   (call (lvar memo) :[]= K V))`. A Parser `block` is a `CallNode` (send
///   or `&.`) whose `block` is a `BlockNode` without numbered/`it`
///   parameters; its `args` is a `BlockParametersNode` with no block locals
///   and only `requireds` (a trailing comma's `ImplicitRestNode` adds no
///   Parser argument); `mlhs` is a `MultiTargetNode` of two required
///   parameters; the body is a `StatementsNode` of one `[]=` `CallNode` with
///   exactly two arguments (no `&blk`).
/// * `on_bad_to_h` (`on_block`, Ruby >= 2.6): `(block (call #hash_receiver?
///   :to_h) (args (arg k) (arg v)) (array K V))`.
/// * `on_bad_hash_brackets_map` (`on_send`, not `on_csend`): `(send (const _
///   :Hash) :[] <map block>)`, the map block being `(block (call
///   #hash_receiver? {:map :collect}) (args (arg k) (arg v)) (array K V))`.
///   A literal block on the `Hash[...]` call itself wraps the `send` in
///   Parser and does not stop the match.
/// * `on_bad_map_to_h` (`on_send` and `on_csend`): `(call <map block>
///   :to_h)`, again regardless of a literal block on the `to_h` call.
/// * Parser also builds a `[]`/`to_h` send for `Hash[...] op= v` and
///   `recv.to_h op= v` (`Index*WriteNode`, `Call*WriteNode`); `on_send`
///   sees those too, so they are offenses (the send's range ends at `]` or
///   the selector, and its parent is the assignment).
/// * Parser has `numblock`/`itblock` only from Ruby 2.7/3.4 on: below, a
///   Prism `_1`/`it` block is a plain `block` (with empty `args`), which
///   matters for `hash_receiver?` (`foo.group_by { it }`) and for the
///   `to_h` parent check.
///
/// The untransformed side must be `(lvar <its argument>)`; for
/// `each_with_object` the transformed side must not hold the memo's name
/// anywhere (`` !`_memo ``: `NodePattern.descend` also yields the symbols
/// among a node's children, so a method call, symbol, label, parameter,
/// assignment or `def` with that name counts; a named regexp capture is no
/// child of Parser's `match_with_lvasgn` and does not).
///
/// `hash_receiver?`: a `HashNode`; a non-`&.` `CallNode` without a literal
/// block named `to_h`, `to_hash`, `merge`, `merge!`, `update`, `invert`,
/// `except` or `tally`; or a non-`&.` `CallNode` without arguments and with
/// a literal (non-numbered, non-`it`) block named `group_by`, `to_h`,
/// `tally`, `transform_keys(!)` or `transform_values(!)`, or
/// `each_with_object({})` with one.
///
/// `Captures` checks: `lvar` is a `LocalVariableReadNode` (its name stands
/// for its source, as Parser's `lvar` of `foo(k:)` has the source `k`
/// while Prism's location includes the colon); `descendants.include?` is
/// structural, i.e. any read of that variable below the expression.
///
/// The correction removes `'Hash['.length` characters (whatever they are:
/// `::Hash[...]` loses `::Has`) and one trailing character for
/// `Hash[...]`, and `.to_h` (from the map block's end) for `map {...}.to_h`
/// unless the `to_h` call's Parser parent is a `block` whose `send_node`
/// equals it: its own literal block, or a `block` whose body is that one
/// call and whose call is `==` to it (Parser's structural equality,
/// [`parser_eq`](crate::cops::style_redundant_self_assignment::parser_eq)).
/// Zero-length removals produce no edit.
pub mod hash_transform_method {
    use crate::config::{Config, CopConfig};
    use crate::cops::style_redundant_self_assignment::parser_eq;
    use crate::cops::util::{BlockKind, block_kind, byte_at_char, offense, send_range};
    use crate::offense::{Edit, Offense, Severity};
    use crate::source::SourceFile;
    use ruby_prism::{
        ArgumentsNode, BlockNode, CallAndWriteNode, CallNode, CallOperatorWriteNode,
        CallOrWriteNode, DefNode, IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode,
        LocalVariableReadNode, Location, MatchWriteNode, Node, ParametersNode, Visit,
    };
    use std::collections::{HashMap, HashSet};

    /// Which half of each pair the cop transforms.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Side {
        /// `Style/HashTransformKeys`.
        Keys,
        /// `Style/HashTransformValues`.
        Values,
    }

    impl Side {
        /// Index of the transformed half in `|k, v|` and `[k, v]`.
        fn transformed(self) -> usize {
            match self {
                Side::Keys => 0,
                Side::Values => 1,
            }
        }

        fn new_method_name(self) -> &'static str {
            match self {
                Side::Keys => "transform_keys",
                Side::Values => "transform_values",
            }
        }
    }

    /// The cop for one configuration.
    pub struct Configured {
        cop_name: &'static str,
        side: Side,
        /// `target_ruby_version >= 2.6` (`on_bad_to_h` runs only then).
        ruby26: bool,
        flavor: Flavor,
        /// `safe_autocorrect?` (JSON `correction.safe`).
        safe: bool,
        /// How upstream builds the AST (for [`parser_eq`]).
        engine: parser_eq::Engine,
    }

    impl Configured {
        pub fn new(
            cop_name: &'static str,
            side: Side,
            cop_config: &CopConfig,
            config: &Config,
        ) -> Configured {
            // `Severity` and `AutoCorrect` are applied by the runner;
            // `safe_autocorrect?` is `cop_config.fetch('Safe') &&
            // cop_config.fetch('SafeAutoCorrect')`.
            let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
            let ruby = config.target_ruby_version();
            Configured {
                engine: parser_eq::Engine::from_config(config),
                flavor: Flavor {
                    numblock: ruby >= 2.7,
                    itblock: config.it_block(),
                },
                ..Configured::with(
                    cop_name,
                    side,
                    ruby,
                    fetch("Safe") && fetch("SafeAutoCorrect"),
                )
            }
        }

        /// The cop for a target Ruby version and `safe_autocorrect?`, with
        /// that version's default `ParserEngine`.
        pub fn with(cop_name: &'static str, side: Side, ruby: f64, safe: bool) -> Configured {
            Configured {
                cop_name,
                side,
                ruby26: ruby >= 2.6,
                flavor: Flavor {
                    numblock: ruby >= 2.7,
                    itblock: ruby >= 3.4,
                },
                safe,
                engine: if ruby >= 3.3 {
                    parser_eq::Engine::Translation {
                        it_blocks: ruby >= 3.4,
                    }
                } else {
                    parser_eq::Engine::Whitequark(ruby)
                },
            }
        }

        /// The offenses in one parsed source; `path` is the buffer name
        /// (`__FILE__`).
        pub fn check(&self, src: &SourceFile, root: &Node<'_>, path: &[u8]) -> Vec<Offense> {
            let mut w = Walker {
                cfg: self,
                src,
                eq: parser_eq::Options {
                    source: &src.raw,
                    path,
                    engine: self.engine,
                    forwarding: 0,
                },
                block_parents: HashMap::new(),
                seen: HashSet::new(),
                offenses: vec![],
            };
            w.visit(root);
            for o in &mut w.offenses {
                o.correction_safe = self.safe;
            }
            w.offenses
        }
    }

    impl crate::cops::ConfiguredCop for Configured {
        fn investigate(&self, file: &crate::cops::FileContext<'_>) -> Vec<Offense> {
            use std::os::unix::ffi::OsStrExt;
            let path = file.path.as_os_str().as_bytes();
            self.check(file.source, &file.parse.node(), path)
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Kind {
        EachWithObject,
        HashBracketsMap,
        MapToH,
        ToH,
    }

    impl Kind {
        fn desc(self) -> &'static str {
            match self {
                Kind::EachWithObject => "each_with_object",
                Kind::HashBracketsMap => "Hash[_.map {...}]",
                Kind::MapToH => "map {...}.to_h",
                Kind::ToH => "to_h {...}",
            }
        }
    }

    /// A pattern match: the Parser `block` whose call is replaced
    /// (`block_node`), its parameter names and its two body expressions.
    struct Match<'pr> {
        /// `block_node.send_node`, with the block.
        call: CallNode<'pr>,
        block: BlockNode<'pr>,
        /// The block's body (its only statement).
        body: Node<'pr>,
        /// `k`, `v`.
        names: [&'pr [u8]; 2],
        /// Their `RequiredParameterNode`s.
        params: [Node<'pr>; 2],
        /// The key and value expressions.
        exprs: [Node<'pr>; 2],
    }

    struct Walker<'a> {
        cfg: &'a Configured,
        src: &'a SourceFile,
        /// How nodes are compared; `forwarding` follows the enclosing
        /// method.
        eq: parser_eq::Options<'a>,
        /// The only statement of a Parser `block`'s body (by range), when it
        /// is an argument-less `to_h` call, to the Parser AST of that block's
        /// call (`send_node`).
        block_parents: HashMap<(usize, usize), parser_eq::Val>,
        seen: HashSet<(usize, usize)>,
        offenses: Vec<Offense>,
    }

    fn range(node: &Node<'_>) -> (usize, usize) {
        let l = node.location();
        (l.start() as usize, l.end() as usize)
    }

    /// Which Prism blocks Parser makes a `numblock`/`itblock`: those exist
    /// from Ruby 2.7/3.4 on; below, `_1`/`it` are plain names and the block
    /// a `block` without arguments.
    #[derive(Clone, Copy)]
    struct Flavor {
        numblock: bool,
        itblock: bool,
    }

    /// The call's literal block when Parser makes it a `block` (not a
    /// `numblock`/`itblock`).
    fn parser_block<'pr>(call: &CallNode<'pr>, fl: Flavor) -> Option<BlockNode<'pr>> {
        let b = call.block()?.as_block_node()?;
        let plain = match block_kind(&b) {
            BlockKind::Block => true,
            BlockKind::Numblock => !fl.numblock,
            BlockKind::Itblock => !fl.itblock,
        };
        plain.then_some(b)
    }

    /// The block's only body statement.
    fn single_body<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
        let stmts = block.body()?.as_statements_node()?;
        let body = stmts.body();
        if body.len() != 1 {
            return None;
        }
        body.iter().next()
    }

    /// The block's parameters when Parser's `args` holds only `requireds`.
    fn plain_params<'pr>(block: &BlockNode<'pr>) -> Option<ParametersNode<'pr>> {
        let bp = block.parameters()?.as_block_parameters_node()?;
        if !bp.locals().is_empty() {
            return None;
        }
        let p = bp.parameters()?;
        let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
        (rest_ok
            && p.optionals().is_empty()
            && p.posts().is_empty()
            && p.keywords().is_empty()
            && p.keyword_rest().is_none()
            && p.block().is_none())
        .then_some(p)
    }

    fn required_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
        node.as_required_parameter_node()
            .map(|r| r.name().as_slice())
    }

    /// `(args (arg k) (arg v))`.
    fn two_args<'pr>(block: &BlockNode<'pr>) -> Option<([&'pr [u8]; 2], [Node<'pr>; 2])> {
        let p = plain_params(block)?;
        let req: Vec<Node<'pr>> = p.requireds().iter().collect();
        let names = match req.as_slice() {
            [a, b] => [required_name(a)?, required_name(b)?],
            _ => return None,
        };
        let params = <[Node<'pr>; 2]>::try_from(req).ok()?;
        Some((names, params))
    }

    fn is_lvar_named(node: &Node<'_>, name: &[u8]) -> bool {
        node.as_local_variable_read_node()
            .is_some_and(|l| l.name().as_slice() == name)
    }

    /// A call with no Parser arguments (no `ArgumentsNode`, no `&blk`).
    fn no_args(call: &CallNode<'_>) -> bool {
        call.arguments().is_none()
            && call
                .block()
                .is_none_or(|b| b.as_block_argument_node().is_none())
    }

    /// `hash_receiver?`.
    fn hash_receiver(node: &Node<'_>, fl: Flavor) -> bool {
        if node.as_hash_node().is_some() {
            return true;
        }
        let Some(call) = node.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() {
            return false;
        }
        let name = call.name().as_slice();
        if call.block().is_some_and(|b| b.as_block_node().is_some())
            && parser_block(&call, fl).is_none()
        {
            // A `numblock`/`itblock`.
            return false;
        }
        match call.block().and_then(|b| b.as_block_node()) {
            None => matches!(
                name,
                b"to_h"
                    | b"to_hash"
                    | b"merge"
                    | b"merge!"
                    | b"update"
                    | b"invert"
                    | b"except"
                    | b"tally"
            ),
            Some(_) => match name {
                b"group_by" | b"to_h" | b"tally" | b"transform_keys" | b"transform_keys!"
                | b"transform_values" | b"transform_values!" => call.arguments().is_none(),
                b"each_with_object" => empty_hash_arg(&call),
                _ => false,
            },
        }
    }

    /// The call's only argument is `{}` (`(hash)`).
    fn empty_hash_arg(call: &CallNode<'_>) -> bool {
        let Some(args) = call.arguments() else {
            return false;
        };
        let args = args.arguments();
        args.len() == 1
            && args
                .iter()
                .next()
                .and_then(|a| a.as_hash_node())
                .is_some_and(|h| h.elements().is_empty())
    }

    fn receiver_is_hash(call: &CallNode<'_>, fl: Flavor) -> bool {
        call.receiver().is_some_and(|r| hash_receiver(&r, fl))
    }

    impl<'pr> Walker<'_> {
        /// `(args ...) (array K V)` with the untransformed side the `lvar`
        /// of its argument.
        fn array_match(&self, call: &CallNode<'pr>, block: BlockNode<'pr>) -> Option<Match<'pr>> {
            let (names, params) = two_args(&block)?;
            let body = single_body(&block)?;
            let array = body.as_array_node()?;
            let elems: Vec<Node<'pr>> = array.elements().iter().collect();
            let [k, v] = <[Node<'pr>; 2]>::try_from(elems).ok()?;
            let exprs = [k, v];
            let u = 1 - self.cfg.side.transformed();
            if !is_lvar_named(&exprs[u], names[u]) {
                return None;
            }
            Some(Match {
                call: call.as_node().as_call_node().expect("a call"),
                block,
                body,
                names,
                params,
                exprs,
            })
        }

        /// The map block: `(block (call #hash_receiver? {:map :collect})
        /// ...)`.
        fn map_block(&self, node: &Node<'pr>) -> Option<Match<'pr>> {
            let call = node.as_call_node()?;
            if !matches!(call.name().as_slice(), b"map" | b"collect")
                || call.arguments().is_some()
                || !receiver_is_hash(&call, self.cfg.flavor)
            {
                return None;
            }
            let block = parser_block(&call, self.cfg.flavor)?;
            self.array_match(&call, block)
        }

        fn on_bad_each_with_object(&self, call: &CallNode<'pr>) -> Option<Match<'pr>> {
            let block = parser_block(call, self.cfg.flavor)?;
            if call.name().as_slice() != b"each_with_object"
                || !empty_hash_arg(call)
                || !receiver_is_hash(call, self.cfg.flavor)
            {
                return None;
            }
            let p = plain_params(&block)?;
            let req: Vec<Node<'pr>> = p.requireds().iter().collect();
            let [mlhs, memo] = req.as_slice() else {
                return None;
            };
            let memo = required_name(memo)?;
            let mlhs = mlhs.as_multi_target_node()?;
            if mlhs.rest().is_some() || !mlhs.rights().is_empty() {
                return None;
            }
            let lefts: Vec<Node<'pr>> = mlhs.lefts().iter().collect();
            let [k, v] = lefts.as_slice() else {
                return None;
            };
            let names = [required_name(k)?, required_name(v)?];
            let lefts = <[Node<'pr>; 2]>::try_from(lefts).ok()?;
            let params = lefts;
            let body = single_body(&block)?;
            let set = body.as_call_node()?;
            if set.name().as_slice() != b"[]="
                || set.block().is_some()
                || !set.receiver().is_some_and(|r| is_lvar_named(&r, memo))
            {
                return None;
            }
            let args: Vec<Node<'pr>> = set.arguments()?.arguments().iter().collect();
            let [a, b] = <[Node<'pr>; 2]>::try_from(args).ok()?;
            let exprs = [a, b];
            let t = self.cfg.side.transformed();
            if mentions_name(&exprs[t], memo) || !is_lvar_named(&exprs[1 - t], names[1 - t]) {
                return None;
            }
            Some(Match {
                call: call.as_node().as_call_node().expect("a call"),
                block,
                body,
                names,
                params,
                exprs,
            })
        }

        fn on_bad_to_h(&self, call: &CallNode<'pr>) -> Option<Match<'pr>> {
            let block = parser_block(call, self.cfg.flavor)?;
            if call.name().as_slice() != b"to_h"
                || call.arguments().is_some()
                || !receiver_is_hash(call, self.cfg.flavor)
            {
                return None;
            }
            self.array_match(call, block)
        }

        /// `on_bad_hash_brackets_map` on a `[]` send: not `&.`, its
        /// receiver, arguments and whether it has a `&blk` argument.
        fn on_bad_hash_brackets_map(
            &self,
            safe_nav: bool,
            receiver: Option<Node<'pr>>,
            arguments: Option<ArgumentsNode<'pr>>,
            block_arg: bool,
        ) -> Option<Match<'pr>> {
            if safe_nav || block_arg || !receiver.is_some_and(|r| is_hash_const(&r)) {
                return None;
            }
            let args: Vec<Node<'pr>> = arguments?.arguments().iter().collect();
            let [arg] = args.as_slice() else {
                return None;
            };
            self.map_block(arg)
        }

        /// `on_bad_map_to_h` on a `to_h` send without arguments.
        fn on_bad_map_to_h(&self, receiver: Option<Node<'pr>>) -> Option<Match<'pr>> {
            self.map_block(&receiver?)
        }

        /// `on_send` for the `send` Parser builds from `recv[args] op= v`
        /// (`range` is the `send`'s).
        fn index_write(
            &mut self,
            safe_nav: bool,
            receiver: Option<Node<'pr>>,
            arguments: Option<ArgumentsNode<'pr>>,
            block_arg: bool,
            range: (usize, usize),
        ) {
            if let Some(m) = self.on_bad_hash_brackets_map(safe_nav, receiver, arguments, block_arg)
            {
                self.brackets_offense(m, range);
            }
        }

        fn brackets_offense(&mut self, m: Match<'pr>, (b, e): (usize, usize)) {
            let lead = (b, self.chars_from(b, 5));
            let trail = (self.chars_from(e, -1), e);
            self.handle(m, Kind::HashBracketsMap, (b, e), [Some(lead), Some(trail)]);
        }

        /// `on_send`/`on_csend` for the `send` Parser builds from
        /// `recv.to_h op= v` (its Parser parent is the assignment).
        fn call_write(&mut self, name: &[u8], receiver: Option<Node<'pr>>, range: (usize, usize)) {
            if name != b"to_h" {
                return;
            }
            if let Some(m) = self.on_bad_map_to_h(receiver) {
                let map_end = m.call.location().end() as usize;
                self.handle(m, Kind::MapToH, range, [None, Some((map_end, range.1))]);
            }
        }

        /// `handle_possible_offense`: `node_range` is the Parser `node`'s
        /// range; `leading`/`trailing` are the byte ranges
        /// `strip_prefix_and_suffix` removes.
        fn handle(
            &mut self,
            m: Match<'pr>,
            kind: Kind,
            node_range: (usize, usize),
            strip: [Option<(usize, usize)>; 2],
        ) {
            let t = self.cfg.side.transformed();
            let argname = m.names[t];
            let expr = &m.exprs[t];
            // noop_transformation?
            if is_lvar_named(expr, argname) {
                return;
            }
            // transformation_uses_both_args? / use_transformed_argname?
            // (descendants only: the expression itself is no `lvar` here,
            // or it has no descendants).
            let mut reads = LvarReads {
                names: [m.names[1 - t], argname],
                found: [false, false],
            };
            reads.visit(expr);
            if reads.found[0] || !reads.found[1] {
                return;
            }
            if expr.as_splat_node().is_some() {
                return;
            }
            if !self.seen.insert(node_range) {
                return;
            }
            let mut edits: Vec<Edit> = vec![];
            let mut push = |b: usize, e: usize, r: Vec<u8>| {
                edits.push(Edit {
                    begin: b,
                    end: e,
                    replacement: r,
                    replacement_json: None,
                });
            };
            for (b, e) in strip.into_iter().flatten() {
                if e > b {
                    push(b, e, vec![]);
                }
            }
            // set_new_method_name: the selector, through `)` if any.
            let sel = m
                .call
                .message_loc()
                .expect("map/to_h/each_with_object have a selector");
            let sel_end = m
                .call
                .closing_loc()
                .map_or(sel.end() as usize, |c| c.end() as usize);
            let name = self.cfg.side.new_method_name();
            push(sel.start() as usize, sel_end, name.as_bytes().to_vec());
            // set_new_arg_name
            let args = m
                .block
                .parameters()
                .expect("matched blocks have parameters")
                .location();
            let mut arg = b"|".to_vec();
            let (nb, ne) = range(&m.params[t]);
            arg.extend_from_slice(&self.text(nb, ne));
            arg.push(b'|');
            push(args.start() as usize, args.end() as usize, arg);
            // set_new_body_expression
            let (eb, ee) = range(expr);
            let mut body = self.text(eb, ee);
            if expr.as_keyword_hash_node().is_some() {
                let mut wrapped = b"{ ".to_vec();
                wrapped.extend_from_slice(&body);
                wrapped.extend_from_slice(b" }");
                body = wrapped;
            }
            let (bb, be) = range(&m.body);
            push(bb, be, body);
            edits.sort_by_key(|e| (e.begin, e.end));
            let message = format!(
                "Prefer `{}` over `{}`.",
                self.cfg.side.new_method_name(),
                kind.desc()
            );
            self.offenses.push(offense(
                self.cfg.cop_name,
                Severity::Convention,
                message,
                node_range.0,
                node_range.1,
                Some(edits),
            ));
        }

        /// A range's source as upstream's corrector holds it: UTF-8 (raw
        /// bytes in a binary source), CRLF as LF.
        fn text(&self, b: usize, e: usize) -> Vec<u8> {
            if self.src.encoding().is_binary() {
                buffer_source(&self.src.raw[b..e])
            } else {
                self.src.text(b, e).into_owned().into_bytes()
            }
        }

        /// The byte offset `chars` characters after (or, negative, before)
        /// `byte`.
        fn chars_from(&self, byte: usize, chars: isize) -> usize {
            let idx = self.src.line_index();
            let c = idx.char_offset(byte) as isize + chars;
            byte_at_char(self.src, c.max(0) as usize)
        }
    }

    /// `(const _ :Hash)`.
    fn is_hash_const(node: &Node<'_>) -> bool {
        if let Some(c) = node.as_constant_read_node() {
            return c.name().as_slice() == b"Hash";
        }
        node.as_constant_path_node()
            .and_then(|p| p.name())
            .is_some_and(|n| n.as_slice() == b"Hash")
    }

    /// A range's source as Parser's buffer has it, in the file's encoding:
    /// CRLF as LF.
    fn buffer_source(bytes: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(bytes.len());
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                i += 1;
                continue;
            }
            out.push(bytes[i]);
            i += 1;
        }
        out
    }

    impl<'pr> Visit<'pr> for Walker<'_> {
        fn visit_call_node(&mut self, call: &CallNode<'pr>) {
            if let Some(block) = parser_block(call, self.cfg.flavor) {
                if let Some(stmt) = single_body(&block)
                    && stmt
                        .as_call_node()
                        .is_some_and(|c| c.name().as_slice() == b"to_h" && no_args(&c))
                    && let parser_eq::Val::Node(mut b) = parser_eq::lower(&self.eq, &call.as_node())
                    && !b.children.is_empty()
                {
                    // `(block send args body)`: keep the `send`.
                    self.block_parents
                        .insert(range(&stmt), b.children.swap_remove(0));
                }
                // on_block
                let node_range = range(&call.as_node());
                if let Some(m) = self.on_bad_each_with_object(call) {
                    self.handle(m, Kind::EachWithObject, node_range, [None, None]);
                }
                if self.cfg.ruby26
                    && let Some(m) = self.on_bad_to_h(call)
                {
                    self.handle(m, Kind::ToH, node_range, [None, None]);
                }
            }
            // on_send / on_csend (`RESTRICT_ON_SEND = %i[[] to_h]`)
            match call.name().as_slice() {
                b"[]" => {
                    let block_arg = call
                        .block()
                        .is_some_and(|b| b.as_block_argument_node().is_some());
                    if let Some(m) = self.on_bad_hash_brackets_map(
                        call.is_safe_navigation(),
                        call.receiver(),
                        call.arguments(),
                        block_arg,
                    ) {
                        self.brackets_offense(m, send_range(call));
                    }
                }
                b"to_h" if no_args(call) => {
                    if let Some(m) = self.on_bad_map_to_h(call.receiver()) {
                        let (b, e) = send_range(call);
                        let map_end = m.call.location().end() as usize;
                        let trail = if self.parent_block_sends(call) {
                            None
                        } else {
                            Some((map_end, e))
                        };
                        self.handle(m, Kind::MapToH, (b, e), [None, trail]);
                    }
                }
                _ => {}
            }
            ruby_prism::visit_call_node(self, call);
        }

        fn visit_def_node(&mut self, node: &DefNode<'pr>) {
            let outer = self.eq.forwarding;
            self.eq.forwarding = parser_eq::def_forwarding(node.parameters());
            ruby_prism::visit_def_node(self, node);
            self.eq.forwarding = outer;
        }

        fn visit_index_operator_write_node(&mut self, n: &IndexOperatorWriteNode<'pr>) {
            let range = index_range(n.location(), n.closing_loc());
            let (s, r, a, b) = (
                n.is_safe_navigation(),
                n.receiver(),
                n.arguments(),
                n.block(),
            );
            self.index_write(s, r, a, b.is_some(), range);
            ruby_prism::visit_index_operator_write_node(self, n);
        }

        fn visit_index_or_write_node(&mut self, n: &IndexOrWriteNode<'pr>) {
            let range = index_range(n.location(), n.closing_loc());
            let (s, r, a, b) = (
                n.is_safe_navigation(),
                n.receiver(),
                n.arguments(),
                n.block(),
            );
            self.index_write(s, r, a, b.is_some(), range);
            ruby_prism::visit_index_or_write_node(self, n);
        }

        fn visit_index_and_write_node(&mut self, n: &IndexAndWriteNode<'pr>) {
            let range = index_range(n.location(), n.closing_loc());
            let (s, r, a, b) = (
                n.is_safe_navigation(),
                n.receiver(),
                n.arguments(),
                n.block(),
            );
            self.index_write(s, r, a, b.is_some(), range);
            ruby_prism::visit_index_and_write_node(self, n);
        }

        fn visit_call_operator_write_node(&mut self, n: &CallOperatorWriteNode<'pr>) {
            if let Some(range) = call_write_range(n.location(), n.message_loc()) {
                self.call_write(n.read_name().as_slice(), n.receiver(), range);
            }
            ruby_prism::visit_call_operator_write_node(self, n);
        }

        fn visit_call_or_write_node(&mut self, n: &CallOrWriteNode<'pr>) {
            if let Some(range) = call_write_range(n.location(), n.message_loc()) {
                self.call_write(n.read_name().as_slice(), n.receiver(), range);
            }
            ruby_prism::visit_call_or_write_node(self, n);
        }

        fn visit_call_and_write_node(&mut self, n: &CallAndWriteNode<'pr>) {
            if let Some(range) = call_write_range(n.location(), n.message_loc()) {
                self.call_write(n.read_name().as_slice(), n.receiver(), range);
            }
            ruby_prism::visit_call_and_write_node(self, n);
        }
    }

    /// The range of the `send` in `recv[args] op= v`: through `]`.
    fn index_range(node: Location<'_>, closing: Location<'_>) -> (usize, usize) {
        (node.start() as usize, closing.end() as usize)
    }

    /// The range of the `send` in `recv.name op= v`: through the selector.
    fn call_write_range(
        node: Location<'_>,
        message: Option<Location<'_>>,
    ) -> Option<(usize, usize)> {
        Some((node.start() as usize, message?.end() as usize))
    }

    impl Walker<'_> {
        /// `node.parent&.block_type? && node.parent.send_node == node` for
        /// an argument-less `to_h` call.
        fn parent_block_sends(&self, call: &CallNode<'_>) -> bool {
            if parser_block(call, self.cfg.flavor).is_some() {
                return true;
            }
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                // A `numblock`/`itblock` parent.
                return false;
            }
            let own = range(&call.as_node());
            self.block_parents
                .get(&own)
                .is_some_and(|send| *send == parser_eq::lower(&self.eq, &call.as_node()))
        }
    }

    /// Finds reads (`lvar`) of two names below a node.
    struct LvarReads<'n> {
        names: [&'n [u8]; 2],
        found: [bool; 2],
    }

    impl<'pr> Visit<'pr> for LvarReads<'_> {
        fn visit_local_variable_read_node(&mut self, node: &LocalVariableReadNode<'pr>) {
            let n = node.name().as_slice();
            for i in 0..2 {
                if self.names[i] == n {
                    self.found[i] = true;
                }
            }
        }
    }

    /// `` `name `` (`NodePattern.descend`): whether the node or any node
    /// below it has the symbol `name` among its Parser children.
    fn mentions_name(node: &Node<'_>, name: &[u8]) -> bool {
        let mut n = Names { name, found: false };
        n.visit(node);
        n.found
    }

    struct Names<'n> {
        name: &'n [u8],
        found: bool,
    }

    impl Names<'_> {
        fn check(&mut self, n: &[u8]) {
            if n == self.name {
                self.found = true;
            }
        }
    }

    impl<'pr> Visit<'pr> for Names<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }

        fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
            // Parser's `match_with_lvasgn` holds the regexp and the value,
            // not the captured names.
            self.visit_call_node(&node.call());
        }
    }

    impl Names<'_> {
        fn enter(&mut self, node: &Node<'_>) {
            let name = if let Some(x) = node.as_local_variable_read_node() {
                Some(x.name())
            } else if let Some(x) = node.as_local_variable_write_node() {
                Some(x.name())
            } else if let Some(x) = node.as_local_variable_target_node() {
                Some(x.name())
            } else if let Some(x) = node.as_local_variable_operator_write_node() {
                Some(x.name())
            } else if let Some(x) = node.as_local_variable_and_write_node() {
                Some(x.name())
            } else if let Some(x) = node.as_local_variable_or_write_node() {
                Some(x.name())
            } else if let Some(x) = node.as_call_node() {
                Some(x.name())
            } else if let Some(x) = node.as_call_operator_write_node() {
                Some(x.read_name())
            } else if let Some(x) = node.as_call_and_write_node() {
                Some(x.read_name())
            } else if let Some(x) = node.as_call_or_write_node() {
                Some(x.read_name())
            } else if let Some(x) = node.as_call_target_node() {
                Some(x.name())
            } else if let Some(x) = node.as_required_parameter_node() {
                Some(x.name())
            } else if let Some(x) = node.as_optional_parameter_node() {
                Some(x.name())
            } else if let Some(x) = node.as_rest_parameter_node() {
                x.name()
            } else if let Some(x) = node.as_required_keyword_parameter_node() {
                Some(x.name())
            } else if let Some(x) = node.as_optional_keyword_parameter_node() {
                Some(x.name())
            } else if let Some(x) = node.as_keyword_rest_parameter_node() {
                x.name()
            } else if let Some(x) = node.as_block_parameter_node() {
                x.name()
            } else if let Some(x) = node.as_block_local_variable_node() {
                Some(x.name())
            } else if let Some(x) = node.as_def_node() {
                Some(x.name())
            } else {
                if let Some(s) = node.as_symbol_node() {
                    self.check(s.unescaped());
                }
                None
            };
            if let Some(n) = name {
                self.check(n.as_slice());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::hash_transform_method::{Configured, Side};
    use crate::source::SourceFile;
    use std::path::PathBuf;

    fn run_at(src: &str, ruby: f64) -> Vec<(String, String)> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&file.raw);
        assert!(parse.errors().next().is_none(), "syntax error in {src:?}");
        let cop = Configured::with(super::COP_NAME, Side::Keys, ruby, false);
        let mut offs = cop.check(&file, &parse.node(), b"/x/t.rb");
        assert!(offs.iter().all(|o| !o.correction_safe));
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (o.message.clone(), String::from_utf8(out).unwrap())
            })
            .collect()
    }

    fn run(src: &str) -> Vec<(String, String)> {
        run_at(src, 3.4)
    }

    #[test]
    fn each_with_object() {
        let r = run("{a: 1}.each_with_object({}) {|(k, v), h| h[foo(k)] = v}\n");
        assert_eq!(
            r,
            vec![(
                "Prefer `transform_keys` over `each_with_object`.".to_string(),
                "{a: 1}.transform_keys {|k| foo(k)}\n".to_string()
            )]
        );
        assert!(run("{a: 1}.each_with_object({}) {|(k, v), h| h[k] = v}\n").is_empty());
        assert!(run("{a: 1}.each_with_object({}) {|(k, v), h| h[h(k)] = v}\n").is_empty());
        assert!(run("{a: 1}.each_with_object({}) {|(k, v), h| h[k.to_s(:h)] = v}\n").is_empty());
        assert!(run("x.each_with_object({}) {|(k, v), h| h[foo(k)] = v}\n").is_empty());
    }

    #[test]
    fn map_to_h_and_brackets() {
        let r = run("x.to_h.map { |k, v| [k.to_s, v] }.to_h\n");
        assert_eq!(r[0].1, "x.to_h.transform_keys { |k| k.to_s }\n");
        let r = run("Hash[x.to_h.map { |k, v| [k.to_s, v] }]\n");
        assert_eq!(r[0].1, "x.to_h.transform_keys { |k| k.to_s }\n");
        let r = run("::Hash[x.to_h.map { |k, v| [k.to_s, v] }]\n");
        assert_eq!(r[0].1, "h[x.to_h.transform_keys { |k| k.to_s }\n");
        assert!(run("x.to_h.map { |k, v| [*k, v] }.to_h\n").is_empty());
        assert!(run("x.to_h.map { |k, v| [k.to_s(v), v] }.to_h\n").is_empty());
    }

    #[test]
    fn to_h_block_and_versions() {
        let src = "x.to_h.to_h { |k, v| [k.to_s, v] }\n";
        assert_eq!(
            run_at(src, 2.6)[0].1,
            "x.to_h.transform_keys { |k| k.to_s }\n"
        );
        assert!(run_at(src, 2.5).is_empty());
        // `it` is a plain block below Ruby 3.4.
        let src = "Hash[x.group_by { it }.map { |k, v| [k.to_s, v] }]\n";
        assert_eq!(run_at(src, 3.3).len(), 1);
        assert!(run_at(src, 3.4).is_empty());
        // A literal block on `to_h` keeps `.to_h`.
        let src = "x.to_h.map { |k, v| [k.to_s, v] }.to_h { |a| a }\n";
        assert_eq!(
            run(src)[0].1,
            "x.to_h.transform_keys { |k| k.to_s }.to_h { |a| a }\n"
        );
    }

    /// `.to_h` stays when the `to_h` call is the body of a block whose call
    /// is `==` to it in Parser's AST, however either is spelled.
    #[test]
    fn to_h_parent_block_equality() {
        let inner = |src: &str| run(src).pop().unwrap().1;
        let outer = "x.to_h.map { |k, v| [k.to_s, v] }.to_h";
        let kept = |body: &str| format!("{outer} {{ {body} }}\n");
        for (body, keep) in [
            ("x.to_h.map { |k, v| [k.to_s, v] }.to_h", true),
            ("x.to_h.map { |k,v| [k.to_s,v] }.to_h", true),
            ("x.to_h.map do |k, v| [k.to_s, v] end.to_h", true),
            ("x.to_h.map { |a, b| [a.to_s, b] }.to_h", false),
            ("(x).to_h.map { |k, v| [k.to_s, v] }.to_h", false),
            ("x.to_h.map { |k, v| [k.to_s, v] }&.to_h", false),
        ] {
            let src = kept(body);
            let fixed = inner(&src);
            assert_eq!(fixed.ends_with(".to_h }\n"), keep, "{src} -> {fixed}");
        }
        // Literals compare by value.
        let src = "x.to_h.map { |k, v| [k.to_s(0x10), v] }.to_h { \
                   x.to_h.map { |k, v| [k.to_s(16), v] }.to_h }\n";
        assert!(inner(src).ends_with(".to_h }\n"));
        let src = "x.to_h.map { |k, v| [k.to_s(\"ab\"), v] }.to_h { \
                   x.to_h.map { |k, v| [k.to_s(\"a\" \"b\"), v] }.to_h }\n";
        assert!(!inner(src).ends_with(".to_h }\n"));
    }
}
