//! `Style/RedundantSelfAssignment`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks on the Parser gem's AST:
//!
//! * `on_lvasgn` (and `ivasgn`/`cvasgn`/`gvasgn`): a plain variable write
//!   whose value is a `send`/`csend` or a block on one, calling a method of
//!   `METHODS_RETURNING_SELF` on the variable itself. In Prism: a
//!   `{Local,Instance,Class,Global}VariableWriteNode` whose value is a
//!   `CallNode` (with or without a block) whose receiver is the matching
//!   read node with the same name. Op-assignments, multiple assignments and
//!   `rescue => e` have no `rhs` in Parser and are different Prism nodes.
//!   The offense is the `=`; the correction replaces the write with the
//!   value's source.
//! * `on_send`: an assignment method (`bar=`, `[]=`; not `==`/`!=`/`<=`/...)
//!   with exactly one argument (a `&blk` counts: Parser's `block_pass` is an
//!   argument), which is a call (not a block: a `CallNode` whose block, if
//!   any, is a `BlockArgumentNode`) of a returning-self method whose receiver
//!   is an argument-less, block-less call of the setter's name without `=`
//!   on a receiver equal to the setter's receiver. Parser's index nodes are
//!   off, so `foo[] = foo[].concat(x)` matches as `[]=`/`[]` sends. Equality
//!   is Parser's structural `==`, reproduced by [`parser_eq`].
//!   The offense is `loc.operator`, Prism's `equal_loc`. A setter written as
//!   a method call (`foo.[]=(foo.[].concat(x))`) has none: upstream's
//!   `add_offense(nil)` raises (`RuntimeError`, directives or not) and the
//!   commissioner reports the error at the setter: we add no offense there
//!   and report the same error. The correction removes everything from the
//!   setter's start to its argument.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node};

pub const COP_NAME: &str = "Style/RedundantSelfAssignment";
pub const COP: super::Cop = super::Cop {
    native: Some(&RedundantSelfAssignment),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 9 src+default repos, scratch dirs (Safe/SafeAutoCorrect/AutoCorrect, Ruby 2.7/3.3/3.4, parser_whitequark, CRLF, Latin-1, &., numbered/it blocks, heredocs, anonymous forwarding) and native autocorrect -a/-A on specs and scratch dirs, -a and -A on the full corpus; setters called as methods (`a.[]=(a.[].concat(x))`) crash upstream: same cop error",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct RedundantSelfAssignment;

impl super::NativeCop for RedundantSelfAssignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner. `Offense#correction_safe` is
        // `safe_autocorrect?`: `cop_config.fetch('Safe', true) &&
        // cop_config.fetch('SafeAutoCorrect', true)` (`Safe: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    engine: parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let mut errors = vec![];
        let mut offenses = check(file.source, file.nodes(), self.engine, path, &mut errors);
        let idx = file.source.line_index();
        for at in errors {
            let (line, column) = idx.line_col(at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "RuntimeError".into(),
                message: "Expected a Source::Range, got nil (call `add_global_offense`)".into(),
            });
        }
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// `METHODS_RETURNING_SELF`.
const METHODS_RETURNING_SELF: &[&[u8]] = &[
    b"append",
    b"clear",
    b"collect!",
    b"compare_by_identity",
    b"concat",
    b"delete_if",
    b"fill",
    b"initialize_copy",
    b"insert",
    b"keep_if",
    b"map!",
    b"merge!",
    b"prepend",
    b"push",
    b"rehash",
    b"replace",
    b"reverse!",
    b"rotate!",
    b"shuffle!",
    b"sort!",
    b"sort_by!",
    b"transform_keys!",
    b"transform_values!",
    b"unshift",
    b"update",
];

/// `Node::COMPARISON_OPERATORS` that end with `=`.
const COMPARISONS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">="];

fn method_returning_self(name: &[u8]) -> bool {
    METHODS_RETURNING_SELF.contains(&name)
}

/// Runs the cop over one parsed file. `engine` and `path` are how upstream
/// builds the file's AST ([`parser_eq::Options`]). Pushes onto `errors` the
/// start of each setter whose callback raises upstream (`add_offense(nil)`).
pub fn check(
    source: &crate::source::SourceFile,
    nodes: &super::nodes::NodeIndex<'_>,
    engine: parser_eq::Engine,
    path: &[u8],
    errors: &mut Vec<usize>,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        src: &source.raw,
        buffer: std::cell::OnceCell::new(),
        offenses: vec![],
        errors,
        eq: parser_eq::Options {
            source: &source.raw,
            path,
            engine,
            forwarding: 0,
        },
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::LocalVariableWriteNode,
        super::nodes::Kind::InstanceVariableWriteNode,
        super::nodes::Kind::ClassVariableWriteNode,
        super::nodes::Kind::GlobalVariableWriteNode,
        super::nodes::Kind::CallNode,
    ]) {
        let n = nodes.node(id);
        // Only setters (`on_send`) compare receivers.
        if n.as_call_node()
            .is_some_and(|c| c.name().as_slice().ends_with(b"="))
        {
            v.eq.forwarding = forwarding_at(nodes, id);
        }
        if let Some(n) = n.as_local_variable_write_node() {
            v.visit_local_variable_write_node(&n);
        } else if let Some(n) = n.as_instance_variable_write_node() {
            v.visit_instance_variable_write_node(&n);
        } else if let Some(n) = n.as_class_variable_write_node() {
            v.visit_class_variable_write_node(&n);
        } else if let Some(n) = n.as_global_variable_write_node() {
            v.visit_global_variable_write_node(&n);
        } else if let Some(n) = n.as_call_node() {
            v.visit_call_node(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
    /// Byte starts of the setters upstream's `on_send` raises at.
    errors: &'a mut Vec<usize>,
    /// How receivers are compared; `forwarding` follows the enclosing
    /// method.
    eq: parser_eq::Options<'a>,
}

fn message(method: &[u8]) -> String {
    format!(
        "Redundant self assignment detected. Method `{}` modifies its receiver in place.",
        String::from_utf8_lossy(method)
    )
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    fn add(&mut self, op: &Location<'_>, method: &[u8], edit: Edit) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message(method),
            begin: op.start() as usize,
            end: op.end() as usize,
            correctable: true,
            edits: vec![edit],
            ..Default::default()
        });
    }

    /// `on_lvasgn` and its aliases. `receiver_name` is the name of the read
    /// node of the assignment's kind, if `value`'s receiver is one.
    fn on_asgn(
        &mut self,
        name: &[u8],
        node: &Location<'_>,
        op: &Location<'_>,
        value: &Node<'_>,
        read_name: fn(&Node<'_>) -> Option<Vec<u8>>,
    ) {
        // `rhs.type?(:any_block, :call)`: every Prism `CallNode` is a Parser
        // `send`/`csend`, or a block on one.
        let Some(rhs) = value.as_call_node() else {
            return;
        };
        let method = rhs.name().as_slice();
        if !method_returning_self(method) {
            return;
        }
        let Some(receiver) = rhs.receiver() else {
            return;
        };
        if read_name(&receiver).as_deref() != Some(name) {
            return;
        }
        let rl = rhs.location();
        let edit = Edit {
            begin: node.start() as usize,
            end: node.end() as usize,
            replacement: self.buffer_slice(rl.start() as usize, rl.end() as usize),
            replacement_json: None,
        };
        self.add(op, method, edit);
    }

    /// `on_send`/`on_csend`.
    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name().as_slice();
        // `assignment_method?`
        if !name.ends_with(b"=") || COMPARISONS.contains(&name) {
            return;
        }
        // `(call %1 _ (call (call %1 %2) #method_returning_self? ...))`:
        // exactly one Parser argument, a call (not a block).
        if node
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 {
            return;
        }
        let Some(arg) = args.iter().next().and_then(|a| a.as_call_node()) else {
            return;
        };
        if arg.block().is_some_and(|b| b.as_block_node().is_some()) {
            return;
        }
        if !method_returning_self(arg.name().as_slice()) {
            return;
        }
        let Some(inner) = arg.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if inner.arguments().is_some() || inner.block().is_some() {
            return;
        }
        let receiver_name = &name[..name.len() - 1];
        if inner.name().as_slice() != receiver_name {
            return;
        }
        if !parser_eq::equal(
            &self.eq,
            node.receiver().as_ref(),
            inner.receiver().as_ref(),
        ) {
            return;
        }
        // `node.loc.operator`: nil for a setter called as a method, where
        // upstream's `add_offense` raises (the error is at the setter,
        // `node.loc.line`/`column`).
        let Some(op) = node.equal_loc() else {
            self.errors.push(node.location().start() as usize);
            return;
        };
        let edit = Edit {
            begin: node.location().start() as usize,
            end: arg.location().start() as usize,
            replacement: vec![],
            replacement_json: None,
        };
        self.add(&op, arg.name().as_slice(), edit);
    }
}

fn lvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_local_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn ivar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_instance_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn cvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_class_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

fn gvar_name(n: &Node<'_>) -> Option<Vec<u8>> {
    n.as_global_variable_read_node()
        .map(|r| r.name().as_slice().to_vec())
}

impl Checker<'_> {
    fn visit_local_variable_write_node(&mut self, node: &ruby_prism::LocalVariableWriteNode<'_>) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            lvar_name,
        );
    }

    fn visit_instance_variable_write_node(
        &mut self,
        node: &ruby_prism::InstanceVariableWriteNode<'_>,
    ) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            ivar_name,
        );
    }

    fn visit_class_variable_write_node(&mut self, node: &ruby_prism::ClassVariableWriteNode<'_>) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            cvar_name,
        );
    }

    fn visit_global_variable_write_node(&mut self, node: &ruby_prism::GlobalVariableWriteNode<'_>) {
        self.on_asgn(
            node.name().as_slice(),
            &node.location(),
            &node.operator_loc(),
            &node.value(),
            gvar_name,
        );
    }

    fn visit_call_node(&mut self, node: &CallNode<'_>) {
        self.on_send(node);
    }
}

/// `forwarding` at node `id`: the anonymous parameters of the innermost
/// method whose body holds it, none in class, module and singleton class
/// bodies (and anywhere in a module, constant path included). A method's
/// receiver and parameters, a class's constant path and superclass and a
/// singleton class's expression take the enclosing scope's.
fn forwarding_at(nodes: &super::nodes::NodeIndex<'_>, id: super::nodes::Id) -> u8 {
    let mut child = id;
    for a in nodes.ancestors(id) {
        let c = nodes.node(child).location();
        let is_body = |body: Option<Node<'_>>| {
            body.is_some_and(|b| {
                let l = b.location();
                (l.start(), l.end()) == (c.start(), c.end())
            })
        };
        let n = nodes.node(a);
        if let Some(d) = n.as_def_node() {
            if is_body(d.body()) {
                return parser_eq::def_forwarding(d.parameters());
            }
        } else if let Some(k) = n.as_class_node() {
            if is_body(k.body()) {
                return 0;
            }
        } else if n.as_module_node().is_some() {
            return 0;
        } else if let Some(k) = n.as_singleton_class_node()
            && is_body(k.body())
        {
            return 0;
        }
        child = a;
    }
    0
}

/// Parser's structural node equality (`AST::Node#==`: same type, `==`
/// children) for Prism nodes, answered by lowering each Prism node to the
/// Parser AST upstream builds for it and comparing those.
///
/// The lowering follows `Prism::Translation::Parser::Compiler` (prism 2.1.0,
/// what upstream parses with under `ParserEngine: parser_prism`, the default
/// from Ruby 3.3) through RuboCop's builders (`emit_lambda`, `emit_index`,
/// `emit_procarg0`, `emit_kwargs` and `emit_encoding` off; `emit_forward_arg`
/// and `emit_match_pattern` on), quirks included: per-line `str` parts of
/// multi-line literals (and the translation's dropped lines when an escape
/// other than `\n` makes a newline), `begin` flattening, `check_condition`'s
/// `match_current_line`/flip-flops, `__FILE__`/`__LINE__`/`__ENCODING__` as
/// literals, `(splat)` vs `(forwarded_restarg)` by the enclosing method's
/// parameters. For the Parser gem (`parser_whitequark`, below 3.3) multi-line
/// literals split at the source's newlines only, `it` is a method call and a
/// static interpolated regexp below 3.3 is a `match_with_lvasgn` receiver,
/// `- 1.abs` is `(-1).abs`, `x in pat` below 3.0 is a `match_pattern`, a
/// bare `*` in a multiple assignment or pattern is never forwarded, and a
/// single-quoted heredoc unescapes `\\`. Not reproduced for the Parser gem:
/// a heredoc opened inside another heredoc's interpolation (the gem repeats
/// the inner body's lines in the outer one) and `"#$-1"` (an interpolated
/// `$-1` to the gem, text to Prism).
///
/// Verified by diffing the lowering of whole files (36k corpus files, under
/// 2.7, 3.3 and 3.4) and hand-written snippets against upstream's ASTs, via
/// the ignored `dump_parser_eq_snippets` test.
///
/// Nodes the translation cannot compile on their own (`BlockNode`,
/// `ArgumentsNode`, `ParametersNode`, `RescueNode`, ... ) only occur inside
/// their parents, which lower them; given directly they lower to a node
/// equal only to the same location.
pub mod parser_eq {
    use ruby_prism::{CallNode, Node, NodeList, ParametersNode, StatementsNode};
    use std::fmt;

    /// The parser upstream builds the AST with.
    #[derive(Clone, Copy, Debug, PartialEq)]
    pub enum Engine {
        /// The Parser gem, `Parser::RubyNN` for this target version.
        Whitequark(f64),
        /// `Prism::Translation::Parser`; `it_blocks` from target 3.4 (a
        /// parameterless block reading `it` is an `itblock`).
        Translation { it_blocks: bool },
    }

    impl Engine {
        /// `ProcessedSource#parser_engine` for this configuration.
        pub fn from_config(config: &crate::config::Config) -> Engine {
            let version = config.target_ruby_version();
            if config.parser_engine() == "parser_whitequark" {
                Engine::Whitequark(version)
            } else {
                Engine::Translation {
                    it_blocks: config.it_block(),
                }
            }
        }
    }

    /// Anonymous parameters a method forwards (`forwarding` in the
    /// translation): `*`, `**`, `&`, `...`.
    pub const FWD_REST: u8 = 1;
    pub const FWD_KWREST: u8 = 2;
    pub const FWD_BLOCK: u8 = 4;
    pub const FWD_ALL: u8 = 8;

    /// What a lowering needs besides the node.
    #[derive(Clone, Copy, Debug)]
    pub struct Options<'a> {
        /// The bytes Prism parsed.
        pub source: &'a [u8],
        /// The buffer name, `__FILE__`'s value.
        pub path: &'a [u8],
        pub engine: Engine,
        /// [`def_forwarding`] of the innermost method around the nodes (0
        /// at the top level and in class bodies).
        pub forwarding: u8,
    }

    /// `find_forwarding`: what a method with these parameters forwards.
    pub fn def_forwarding(params: Option<ParametersNode<'_>>) -> u8 {
        let Some(p) = params else {
            return 0;
        };
        let mut f = 0;
        if p.rest()
            .and_then(|r| r.as_rest_parameter_node())
            .is_some_and(|r| r.name().is_none())
        {
            f |= FWD_REST;
        }
        let kwrest = p.keyword_rest();
        if kwrest
            .as_ref()
            .and_then(|r| r.as_keyword_rest_parameter_node())
            .is_some_and(|r| r.name().is_none())
        {
            f |= FWD_KWREST;
        }
        if p.block()
            .and_then(|b| b.as_block_parameter_node())
            .is_some_and(|b| b.name().is_none())
        {
            f |= FWD_BLOCK;
        }
        if kwrest.is_some_and(|r| r.as_forwarding_parameter_node().is_some()) {
            f |= FWD_BLOCK | FWD_ALL;
        }
        f
    }

    /// Whether the Parser ASTs of `a` and `b` (`nil` for `None`) are `==`.
    pub fn equal(o: &Options<'_>, a: Option<&Node<'_>>, b: Option<&Node<'_>>) -> bool {
        let lower = |n: Option<&Node<'_>>| n.map_or(Val::Nil, |n| self::lower(o, n));
        lower(a) == lower(b)
    }

    /// The Parser AST of `node`.
    pub fn lower(o: &Options<'_>, node: &Node<'_>) -> Val {
        Lower {
            o: *o,
            fwd: o.forwarding,
            pattern: false,
            destructure: false,
            utf8_tags: false,
        }
        .node(node)
    }

    /// [`lower`], with each non-ASCII `str`/`sym` value of a literal that
    /// Prism forces to UTF-8 (it has a `\u` escape) tagged by an extra
    /// [`UTF8_TAG`] child. The Parser gem gives such a value the UTF-8
    /// encoding in a binary source, where the same bytes made otherwise are
    /// ASCII-8BIT, so the two are not `eql?`. A literal's parts all take the
    /// literal's flag; an interpolated heredoc is tagged as a whole when one
    /// of its string parts is forced.
    pub fn lower_utf8_tagged(o: &Options<'_>, node: &Node<'_>) -> Val {
        Lower {
            o: *o,
            fwd: o.forwarding,
            pattern: false,
            destructure: false,
            utf8_tags: true,
        }
        .node(node)
    }

    /// The child [`lower_utf8_tagged`] adds to a UTF-8 `str`/`sym`.
    pub const UTF8_TAG: &[u8] = b"<utf-8>";

    /// Whether `node` is a non-ASCII string, xstring or symbol literal that
    /// Prism forces to UTF-8.
    fn forced_utf8(node: &Node<'_>) -> bool {
        if let Some(s) = node.as_string_node() {
            s.is_forced_utf8_encoding() && !s.unescaped().is_ascii()
        } else if let Some(s) = node.as_x_string_node() {
            s.is_forced_utf8_encoding() && !s.unescaped().is_ascii()
        } else if let Some(s) = node.as_symbol_node() {
            s.is_forced_utf8_encoding() && !s.unescaped().is_ascii()
        } else {
            false
        }
    }

    /// Tags `v` (a `str`/`sym`) or its direct `str` children with
    /// [`UTF8_TAG`] where their value is non-ASCII.
    fn tag_utf8(v: Val) -> Val {
        fn leaf(p: &mut PNode) {
            let non_ascii = match p.children.first() {
                Some(Val::Str(b) | Val::Sym(b)) => !b.is_ascii(),
                _ => false,
            };
            if matches!(p.ty, "str" | "sym") && non_ascii {
                p.children.push(Val::Sym(UTF8_TAG.to_vec()));
            }
        }
        let Val::Node(mut p) = v else {
            return v;
        };
        if matches!(p.ty, "str" | "sym") {
            leaf(&mut p);
        } else {
            for c in &mut p.children {
                if let Val::Node(cp) = c {
                    leaf(cp);
                }
            }
        }
        Val::Node(p)
    }

    /// A Ruby integer.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Int {
        neg: bool,
        /// Base 2^32, least significant first, no trailing zeros.
        mag: Vec<u32>,
    }

    impl Int {
        fn new(neg: bool, digits: &[u32]) -> Int {
            let mut mag = digits.to_vec();
            while mag.last() == Some(&0) {
                mag.pop();
            }
            Int {
                neg: neg && !mag.is_empty(),
                mag,
            }
        }

        fn from_u128(neg: bool, v: u128) -> Int {
            Int::new(
                neg,
                &[
                    v as u32,
                    (v >> 32) as u32,
                    (v >> 64) as u32,
                    (v >> 96) as u32,
                ],
            )
        }

        fn prism(i: &ruby_prism::Integer<'_>) -> Int {
            let (neg, digits) = i.to_u32_digits();
            Int::new(neg, digits)
        }

        fn to_u128(&self) -> Option<u128> {
            (self.mag.len() <= 4).then(|| {
                self.mag
                    .iter()
                    .rev()
                    .fold(0u128, |acc, &d| (acc << 32) | d as u128)
            })
        }

        fn to_f64(&self) -> f64 {
            let m = self
                .mag
                .iter()
                .rev()
                .fold(0.0, |acc, &d| acc * 4_294_967_296.0 + d as f64);
            if self.neg { -m } else { m }
        }

        fn is_one(&self) -> bool {
            !self.neg && self.mag == [1]
        }
    }

    impl fmt::Display for Int {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let mut mag = self.mag.clone();
            let mut chunks = vec![];
            while !mag.is_empty() {
                let mut rem = 0u64;
                for d in mag.iter_mut().rev() {
                    let cur = (rem << 32) | *d as u64;
                    *d = (cur / 1_000_000_000) as u32;
                    rem = cur % 1_000_000_000;
                }
                while mag.last() == Some(&0) {
                    mag.pop();
                }
                chunks.push(rem);
            }
            if self.neg {
                write!(f, "-")?;
            }
            match chunks.split_last() {
                None => write!(f, "0"),
                Some((top, rest)) => {
                    write!(f, "{top}")?;
                    for c in rest.iter().rev() {
                        write!(f, "{c:09}")?;
                    }
                    Ok(())
                }
            }
        }
    }

    /// The imaginary part of a `complex` literal.
    #[derive(Clone, Debug)]
    pub enum Num {
        Int(Int),
        Float(f64),
        Rational(Int, Int),
    }

    impl Num {
        fn to_f64(&self) -> f64 {
            match self {
                Num::Int(i) => i.to_f64(),
                Num::Float(f) => *f,
                Num::Rational(n, d) => n.to_f64() / d.to_f64(),
            }
        }
    }

    /// Ruby's numeric `==` (`1 == 1.0`, `1 == 1r`).
    impl PartialEq for Num {
        fn eq(&self, other: &Num) -> bool {
            match (self, other) {
                (Num::Int(a), Num::Int(b)) => a == b,
                (Num::Rational(a, b), Num::Rational(c, d)) => a == c && b == d,
                (Num::Int(a), Num::Rational(n, d)) | (Num::Rational(n, d), Num::Int(a)) => {
                    d.is_one() && a == n
                }
                _ => self.to_f64() == other.to_f64(),
            }
        }
    }

    /// A Parser node child.
    #[derive(Clone, Debug, PartialEq)]
    pub enum Val {
        Nil,
        Node(PNode),
        Sym(Vec<u8>),
        Str(Vec<u8>),
        Int(Int),
        Float(f64),
        Rational(Int, Int),
        /// `Complex(0, imaginary)`.
        Complex(Num),
    }

    /// A Parser node.
    #[derive(Clone, Debug)]
    pub struct PNode {
        pub ty: &'static str,
        pub children: Vec<Val>,
        /// A `begin` without delimiters (`compstmt`'s), which `begin` and
        /// `begin_keyword` flatten. Not part of equality.
        bare: bool,
    }

    impl PartialEq for PNode {
        fn eq(&self, other: &PNode) -> bool {
            self.ty == other.ty && self.children == other.children
        }
    }

    impl Val {
        pub fn ty(&self) -> Option<&'static str> {
            match self {
                Val::Node(p) => Some(p.ty),
                _ => None,
            }
        }

        /// The value of a `str` node.
        fn str_value(&self) -> Option<&[u8]> {
            match self {
                Val::Node(p) if p.ty == "str" => match p.children.first() {
                    Some(Val::Str(s)) => Some(s),
                    _ => None,
                },
                _ => None,
            }
        }
    }

    fn esc(f: &mut fmt::Formatter<'_>, s: &[u8]) -> fmt::Result {
        for &b in s {
            if b.is_ascii_graphic() && b != b'\\' && b != b'"' {
                write!(f, "{}", b as char)?;
            } else {
                write!(f, "\\x{b:02X}")?;
            }
        }
        Ok(())
    }

    /// A canonical form: `(type child ...)`, `:sym`, `"str"`, floats by bits.
    impl fmt::Display for Val {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Val::Nil => write!(f, "nil"),
                Val::Node(p) => {
                    write!(f, "({}", p.ty)?;
                    for c in &p.children {
                        write!(f, " {c}")?;
                    }
                    write!(f, ")")
                }
                Val::Sym(s) => {
                    write!(f, ":")?;
                    esc(f, s)
                }
                Val::Str(s) => {
                    write!(f, "\"")?;
                    esc(f, s)?;
                    write!(f, "\"")
                }
                Val::Int(i) => write!(f, "{i}"),
                Val::Float(x) => write!(f, "f:{:016x}", x.to_bits()),
                Val::Rational(n, d) => write!(f, "r({n}/{d})"),
                Val::Complex(Num::Int(i)) => write!(f, "c({i})"),
                Val::Complex(Num::Float(x)) => write!(f, "c(f:{:016x})", x.to_bits()),
                Val::Complex(Num::Rational(n, d)) => write!(f, "c(r({n}/{d}))"),
            }
        }
    }

    fn n(ty: &'static str, children: Vec<Val>) -> Val {
        Val::Node(PNode {
            ty,
            children,
            bare: false,
        })
    }

    fn n0(ty: &'static str) -> Val {
        n(ty, vec![])
    }

    fn sym(s: &[u8]) -> Val {
        Val::Sym(s.to_vec())
    }

    fn sym_node(s: &[u8]) -> Val {
        n("sym", vec![sym(s)])
    }

    fn mk_str(s: &[u8]) -> Val {
        n("str", vec![Val::Str(s.to_vec())])
    }

    fn rational(num: Int, den: Int) -> Val {
        fn gcd(mut a: u128, mut b: u128) -> u128 {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        }
        if let (Some(a), Some(b)) = (num.to_u128(), den.to_u128()) {
            let g = gcd(a, b);
            if g > 1 {
                return Val::Rational(
                    Int::from_u128(num.neg, a / g),
                    Int::from_u128(den.neg, b / g),
                );
            }
        }
        Val::Rational(num, den)
    }

    /// `compstmt`.
    fn compstmt(mut v: Vec<Val>) -> Val {
        match v.len() {
            0 => Val::Nil,
            1 => v.pop().unwrap_or(Val::Nil),
            _ => Val::Node(PNode {
                ty: "begin",
                children: v,
                bare: true,
            }),
        }
    }

    /// `begin` (parentheses).
    fn paren(body: Val) -> Val {
        match body {
            Val::Nil => n0("begin"),
            Val::Node(p) if p.ty == "mlhs" || (p.ty == "begin" && p.bare) => n(p.ty, p.children),
            other => n("begin", vec![other]),
        }
    }

    /// `begin_keyword`.
    fn kwbegin(body: Val) -> Val {
        match body {
            Val::Nil => n0("kwbegin"),
            Val::Node(p) if p.ty == "begin" && p.bare => n("kwbegin", p.children),
            other => n("kwbegin", vec![other]),
        }
    }

    /// `begin_body`. `else_` and `ensure` are `Some` when the keyword is
    /// there.
    fn begin_body(
        compound: Val,
        rescues: Vec<Val>,
        else_: Option<Val>,
        ensure: Option<Val>,
    ) -> Val {
        let mut c = compound;
        if !rescues.is_empty() {
            let mut ch = vec![c];
            ch.extend(rescues);
            ch.push(else_.unwrap_or(Val::Nil));
            c = n("rescue", ch);
        } else if let Some(e) = else_ {
            let mut stmts = vec![];
            match c {
                Val::Nil => {}
                Val::Node(p) if p.ty == "begin" => stmts.extend(p.children),
                other => stmts.push(other),
            }
            stmts.push(n("begin", vec![e]));
            c = Val::Node(PNode {
                ty: "begin",
                children: stmts,
                bare: true,
            });
        }
        if let Some(e) = ensure {
            c = n("ensure", vec![c, e]);
        }
        c
    }

    /// Negates the numeric literal a call chain starts at.
    fn negate_leftmost(v: &mut Val) {
        let Val::Node(p) = v else {
            return;
        };
        match p.ty {
            "send" | "csend" | "block" | "numblock" | "itblock" => {
                if let Some(first) = p.children.first_mut() {
                    negate_leftmost(first);
                }
            }
            "int" | "float" | "rational" | "complex" => {
                if let Some(c) = p.children.first_mut() {
                    match c {
                        Val::Int(i) => i.neg = !i.neg && !i.mag.is_empty(),
                        Val::Float(f) => *f = -*f,
                        Val::Rational(num, _) => num.neg = !num.neg && !num.mag.is_empty(),
                        Val::Complex(Num::Int(i)) => i.neg = !i.neg && !i.mag.is_empty(),
                        Val::Complex(Num::Float(f)) => *f = -*f,
                        Val::Complex(Num::Rational(num, _)) => {
                            num.neg = !num.neg && !num.mag.is_empty()
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// `check_condition`.
    fn check_condition(v: Val) -> Val {
        let Val::Node(mut p) = v else {
            return v;
        };
        match p.ty {
            "begin" if p.children.len() == 1 => {
                let c = p.children.pop().unwrap_or(Val::Nil);
                p.children.push(check_condition(c));
                Val::Node(p)
            }
            "and" | "or" => {
                p.children = p.children.into_iter().map(check_condition).collect();
                Val::Node(p)
            }
            "irange" | "erange" => {
                p.ty = if p.ty == "irange" {
                    "iflipflop"
                } else {
                    "eflipflop"
                };
                p.children = p.children.into_iter().map(check_condition).collect();
                Val::Node(p)
            }
            "regexp" => n("match_current_line", vec![Val::Node(p)]),
            _ => Val::Node(p),
        }
    }

    /// `string_compose`: one `str`/`dstr` part collapses.
    fn string_compose(delimited: bool, mut parts: Vec<Val>) -> Val {
        if parts.len() == 1 && matches!(parts[0].ty(), Some("str" | "dstr")) {
            let part = parts.pop().unwrap_or(Val::Nil);
            if !delimited {
                return part;
            }
            if let Val::Node(p) = part {
                return n("str", p.children);
            }
        }
        n("dstr", parts)
    }

    /// `symbol_compose`.
    fn symbol_compose(mut parts: Vec<Val>) -> Val {
        if parts.len() == 1
            && matches!(parts[0].ty(), Some("str" | "dstr"))
            && let Some(Val::Node(p)) = parts.pop()
        {
            return match p.children.first() {
                Some(Val::Str(s)) => sym_node(s),
                _ => n("sym", p.children),
            };
        }
        n("dsym", parts)
    }

    /// `static_string`.
    fn static_string(parts: &[Val]) -> bool {
        parts.iter().all(|p| match p {
            Val::Node(p) if p.ty == "str" => true,
            Val::Node(p) if p.ty == "begin" => static_string(&p.children),
            _ => false,
        })
    }

    /// `\\` as `\`.
    fn unescape_backslashes(s: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(s.len());
        let mut i = 0;
        while i < s.len() {
            out.push(s[i]);
            i += if s[i] == b'\\' && s.get(i + 1) == Some(&b'\\') {
                2
            } else {
                1
            };
        }
        out
    }

    /// `String#lines`.
    fn ruby_lines(s: &[u8]) -> Vec<&[u8]> {
        let mut v = vec![];
        let mut start = 0;
        for (i, &b) in s.iter().enumerate() {
            if b == b'\n' {
                v.push(&s[start..=i]);
                start = i + 1;
            }
        }
        if start < s.len() {
            v.push(&s[start..]);
        }
        v
    }

    /// The `\n` escapes the translation counts in a line:
    /// `line.scan(/(\\*)n/)` with an odd run of backslashes, less one when
    /// the line ends with one (`/(?:\A|[^\\])(?:\\\\)*\\n\z/`).
    fn translation_newline_escapes(line: &[u8]) -> usize {
        let run_before = |i: usize| line[..i].iter().rev().take_while(|&&b| b == b'\\').count();
        let mut count = line
            .iter()
            .enumerate()
            .filter(|&(i, &b)| b == b'n' && run_before(i) % 2 == 1)
            .count();
        if count > 0 && line.last() == Some(&b'n') && run_before(line.len() - 1) % 2 == 1 {
            count -= 1;
        }
        count
    }

    /// The newlines the escapes of a double-quoted line make (`\n`, `\x0a`,
    /// `\012`, `\u000a`, `\u{a}`, `\cj`, `\C-j`).
    fn escaped_newlines(line: &[u8]) -> usize {
        let hex = |b: u8| (b as char).to_digit(16);
        let (mut i, mut count) = (0, 0);
        while i < line.len() {
            if line[i] != b'\\' || i + 1 >= line.len() {
                i += 1;
                continue;
            }
            let start = i;
            i += 2;
            let newline = match line[start + 1] {
                b'n' => true,
                b'x' => {
                    let mut v = 0;
                    let mut k = 0;
                    while k < 2 && i < line.len() && hex(line[i]).is_some() {
                        v = v * 16 + hex(line[i]).unwrap_or(0);
                        i += 1;
                        k += 1;
                    }
                    k > 0 && v == 10
                }
                b'0'..=b'7' => {
                    let mut v = (line[start + 1] - b'0') as u32;
                    let mut k = 1;
                    while k < 3 && i < line.len() && (b'0'..=b'7').contains(&line[i]) {
                        v = v * 8 + (line[i] - b'0') as u32;
                        i += 1;
                        k += 1;
                    }
                    v & 0xff == 10
                }
                b'u' if i < line.len() && line[i] == b'{' => {
                    i += 1;
                    let mut nl = 0;
                    while i < line.len() && line[i] != b'}' {
                        while i < line.len() && line[i] == b' ' {
                            i += 1;
                        }
                        let mut v = 0u32;
                        let mut k = 0;
                        while i < line.len() && hex(line[i]).is_some() {
                            v = v
                                .saturating_mul(16)
                                .saturating_add(hex(line[i]).unwrap_or(0));
                            i += 1;
                            k += 1;
                        }
                        if k > 0 && v == 10 {
                            nl += 1;
                        }
                        if k == 0 && i < line.len() && line[i] != b'}' {
                            i += 1;
                        }
                    }
                    i += 1;
                    count += nl;
                    false
                }
                b'u' => {
                    let mut v = 0;
                    let mut k = 0;
                    while k < 4 && i < line.len() && hex(line[i]).is_some() {
                        v = v * 16 + hex(line[i]).unwrap_or(0);
                        i += 1;
                        k += 1;
                    }
                    k == 4 && v == 10
                }
                b'c' if i < line.len() => {
                    i += 1;
                    line[i - 1] & 0x9f == 10
                }
                b'C' if i + 1 < line.len() && line[i] == b'-' => {
                    i += 2;
                    line[i - 1] & 0x9f == 10
                }
                _ => false,
            };
            if newline {
                count += 1;
            }
        }
        count
    }

    #[derive(Clone, Copy)]
    struct Lower<'a> {
        o: Options<'a>,
        fwd: u8,
        pattern: bool,
        destructure: bool,
        /// See [`lower_utf8_tagged`].
        utf8_tags: bool,
    }

    /// A part of a heredoc: a string (unescaped, content) or another node.
    enum HPart<'pr> {
        Str(Vec<u8>, &'pr [u8]),
        Node(Node<'pr>),
    }

    impl<'a> Lower<'a> {
        fn with_fwd(self, fwd: u8) -> Self {
            Lower { fwd, ..self }
        }

        fn in_pattern(self, pattern: bool) -> Self {
            Lower { pattern, ..self }
        }

        fn in_destructure(self) -> Self {
            Lower {
                destructure: true,
                ..self
            }
        }

        fn opt(&self, n: Option<Node<'_>>) -> Val {
            n.map_or(Val::Nil, |n| self.node(&n))
        }

        fn all(&self, list: NodeList<'_>) -> Vec<Val> {
            list.iter().map(|n| self.node(&n)).collect()
        }

        fn stmts(&self, s: Option<StatementsNode<'_>>) -> Val {
            s.map_or(Val::Nil, |s| compstmt(self.all(s.body())))
        }

        fn arguments(&self, a: Option<ruby_prism::ArgumentsNode<'_>>) -> Vec<Val> {
            a.map(|a| self.all(a.arguments())).unwrap_or_default()
        }

        /// `string_nodes_from_line_continuations`, values only.
        fn line_continuations(
            &self,
            unescaped: &[u8],
            escaped: &[u8],
            opening: Option<&[u8]>,
        ) -> Vec<Val> {
            let un = ruby_lines(unescaped);
            let es = ruby_lines(escaped);
            let op = opening.unwrap_or(b"");
            let starts = |ps: &[&[u8]]| opening.is_some() && ps.iter().any(|p| op.starts_with(p));
            let percent_array = starts(&[b"%w", b"%W", b"%i", b"%I"]);
            let regex = opening == Some(b"/") || starts(&[b"%r"]);
            let mut out = vec![];
            let mut cur = vec![];
            if (opening.is_some() && op.ends_with(b"'")) || starts(&[b"%q", b"%s", b"%w", b"%i"]) {
                for (i, e) in es.iter().enumerate() {
                    cur.extend_from_slice(un.get(i).copied().unwrap_or(b""));
                    if percent_array && e.ends_with(b"\\\n") && i != es.len() - 1 {
                        continue;
                    }
                    out.push(mk_str(&cur));
                    cur.clear();
                }
                return out;
            }
            let continued = |l: &[u8]| {
                let Some(l) = l.strip_suffix(b"\n") else {
                    return false;
                };
                let l = l.strip_suffix(b"\r").unwrap_or(l);
                l.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
            };
            let mut chunks = vec![];
            let mut i = 0;
            while i < es.len() {
                let mut j = i + 1;
                while j < es.len() && continued(es[j - 1]) {
                    j += 1;
                }
                chunks.push(&es[i..j]);
                i = j;
            }
            if !regex && matches!(self.o.engine, Engine::Whitequark(_)) {
                // The Parser gem: a part per source line (continuations
                // join), cut from the value after as many newlines as the
                // line makes.
                let mut rest = unescaped;
                for (k, chunk) in chunks.iter().enumerate() {
                    if rest.is_empty() {
                        break;
                    }
                    let mut newlines: usize = chunk.iter().map(|l| escaped_newlines(l)).sum();
                    if percent_array {
                        newlines += chunk.len() - 1;
                    }
                    if chunk.last().is_some_and(|l| l.ends_with(b"\n")) {
                        newlines += 1;
                    }
                    let take = if k == chunks.len() - 1 || newlines == 0 {
                        rest.len()
                    } else {
                        rest.iter()
                            .enumerate()
                            .filter(|&(_, &b)| b == b'\n')
                            .nth(newlines - 1)
                            .map_or(rest.len(), |(p, _)| p + 1)
                    };
                    out.push(mk_str(&rest[..take]));
                    rest = &rest[take..];
                }
                return out;
            }
            let mut do_next: Vec<bool> = vec![];
            for chunk in chunks {
                let count: usize = if regex {
                    0
                } else {
                    chunk.iter().map(|l| translation_newline_escapes(l)).sum()
                };
                let extra = if percent_array { chunk.len() } else { 1 };
                do_next.extend(std::iter::repeat_n(false, count + extra - 1));
                do_next.push(true);
            }
            for (i, u) in un.iter().enumerate() {
                cur.extend_from_slice(u);
                if do_next.get(i) == Some(&true) {
                    out.push(mk_str(&cur));
                    cur.clear();
                }
            }
            out
        }

        /// `string_nodes_from_interpolation`.
        fn interpolation(&self, parts: NodeList<'_>, opening: Option<&[u8]>) -> Vec<Val> {
            let mut out = vec![];
            for part in parts.iter() {
                if let Some(s) = part.as_string_node() {
                    let content = s.content_loc().as_slice();
                    if s.opening_loc().is_none() && content.contains(&b'\n') {
                        let parts = self.line_continuations(s.unescaped(), content, opening);
                        if self.utf8_tags && forced_utf8(&part) {
                            out.extend(parts.into_iter().map(tag_utf8));
                        } else {
                            out.extend(parts);
                        }
                        continue;
                    }
                }
                out.push(self.node(&part));
            }
            out
        }

        /// The parts of a one-part literal (`content == ""` gives none).
        fn literal_parts(
            &self,
            unescaped: &[u8],
            content: &[u8],
            opening: Option<&[u8]>,
            empty_none: bool,
        ) -> Vec<Val> {
            if empty_none && content.is_empty() {
                vec![]
            } else if content.contains(&b'\n') {
                self.line_continuations(unescaped, content, opening)
            } else {
                vec![mk_str(unescaped)]
            }
        }

        /// `visit_heredoc`.
        fn heredoc(
            &self,
            opening: &[u8],
            first_line_prefix: Option<&[u8]>,
            parts: Vec<HPart<'_>>,
            xstr: bool,
        ) -> Val {
            let mut children: Vec<Val> = vec![];
            let mut indented = false;
            if opening.starts_with(b"<<~")
                && let Some(prefix) = first_line_prefix
                && matches!(parts.first(), Some(HPart::Node(_)))
            {
                children.push(mk_str(prefix));
                indented = true;
            }
            // The Parser gem unescapes `\\` in a single-quoted heredoc.
            let squote = opening.ends_with(b"'") && matches!(self.o.engine, Engine::Whitequark(_));
            for mut part in parts {
                if squote && let HPart::Str(unescaped, _) = &mut part {
                    *unescaped = unescape_backslashes(unescaped);
                }
                let pushing = match part {
                    HPart::Str(unescaped, content) if content.contains(&b'\n') => {
                        self.line_continuations(&unescaped, content, Some(opening))
                    }
                    HPart::Str(unescaped, _) => vec![mk_str(&unescaped)],
                    HPart::Node(node) => vec![self.node(&node)],
                };
                for child in pushing {
                    if child.str_value() == Some(b"") {
                        continue;
                    }
                    if let Some(v) = child.str_value()
                        && let Some(Val::Node(last)) = children.last_mut()
                        && last.ty == "str"
                        && let Some(Val::Str(lv)) = last.children.first_mut()
                        && !lv.ends_with(b"\n")
                    {
                        lv.extend_from_slice(v);
                        continue;
                    }
                    children.push(child);
                }
            }
            let rest = if indented {
                children[1..].to_vec()
            } else {
                vec![]
            };
            let composed = if xstr {
                n("xstr", children)
            } else {
                string_compose(true, children)
            };
            match composed {
                Val::Node(mut p) if indented => {
                    p.children = rest;
                    Val::Node(p)
                }
                other => other,
            }
        }

        /// The text from the start of the line to `offset`.
        fn line_prefix(&self, offset: usize) -> &'a [u8] {
            let src = self.o.source;
            let start = src[..offset]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |p| p + 1);
            &src[start..offset]
        }

        fn string(&self, s: &ruby_prism::StringNode<'_>) -> Val {
            let opening = s.opening_loc().map(|l| l.as_slice());
            let content = s.content_loc().as_slice();
            let unescaped = s.unescaped();
            match opening {
                Some(op) if op.starts_with(b"<<") => self.heredoc(
                    op,
                    None,
                    vec![HPart::Str(unescaped.to_vec(), content)],
                    false,
                ),
                Some(b"?") => mk_str(unescaped),
                Some(op) if op.starts_with(b"%") && unescaped.is_empty() => n0("dstr"),
                _ => string_compose(
                    opening.is_some() || s.closing_loc().is_some(),
                    self.literal_parts(unescaped, content, opening, false),
                ),
            }
        }

        fn symbol(&self, s: &ruby_prism::SymbolNode<'_>) -> Val {
            if s.closing_loc().is_none() {
                return sym_node(s.unescaped());
            }
            let opening = s.opening_loc().map(|l| l.as_slice());
            symbol_compose(self.literal_parts(
                s.unescaped(),
                s.content_loc().as_slice(),
                opening,
                true,
            ))
        }

        fn regexp(&self, closing: &[u8], mut parts: Vec<Val>) -> Val {
            let mut flags: Vec<u8> = closing.get(1..).unwrap_or(b"").to_vec();
            flags.sort_unstable();
            flags.dedup();
            parts.push(n("regopt", flags.iter().map(|&f| sym(&[f])).collect()));
            n("regexp", parts)
        }

        /// `visit_block`'s and `visit_lambda_node`'s block.
        fn block(&self, call: Val, params: Option<Node<'_>>, body: Option<Node<'_>>) -> Val {
            let body = self.opt(body);
            let Some(params) = params else {
                return n("block", vec![call, n0("args"), body]);
            };
            if let Some(np) = params.as_numbered_parameters_node() {
                let max = Int::from_u128(false, np.maximum() as u128);
                return n("numblock", vec![call, Val::Int(max), body]);
            }
            if params.as_it_parameters_node().is_some() {
                return match self.o.engine {
                    Engine::Translation { it_blocks: true } => {
                        n("itblock", vec![call, sym(b"it"), body])
                    }
                    _ => n("block", vec![call, n0("args"), body]),
                };
            }
            let args = match params.as_block_parameters_node() {
                Some(bp) => self.block_params(&bp),
                None => vec![self.node(&params)],
            };
            n("block", vec![call, n("args", args), body])
        }

        fn block_params(&self, bp: &ruby_prism::BlockParametersNode<'_>) -> Vec<Val> {
            let mut v = bp.parameters().map(|p| self.params(&p)).unwrap_or_default();
            v.extend(self.all(bp.locals()));
            v
        }

        fn with_block(&self, call: Val, block: Option<ruby_prism::BlockNode<'_>>) -> Val {
            match block {
                Some(b) => self.block(call, b.parameters(), b.body()),
                None => call,
            }
        }

        /// `visit_parameters_node`.
        fn params(&self, p: &ParametersNode<'_>) -> Vec<Val> {
            let req = |n: Node<'_>| {
                if n.as_required_parameter_node().is_some() {
                    self.node(&n)
                } else {
                    self.in_destructure().node(&n)
                }
            };
            let mut v: Vec<Val> = p.requireds().iter().map(req).collect();
            v.extend(self.all(p.optionals()));
            if let Some(r) = p.rest()
                && r.as_implicit_rest_node().is_none()
            {
                v.push(self.node(&r));
            }
            v.extend(p.posts().iter().map(req));
            v.extend(self.all(p.keywords()));
            if let Some(k) = p.keyword_rest() {
                v.push(self.node(&k));
            }
            if let Some(b) = p.block() {
                v.push(self.node(&b));
            }
            v
        }

        /// Whether `recv =~ arg` is `match_op`'s `match_with_lvasgn`.
        fn match_op(&self, recv: &Node<'_>) -> bool {
            if recv.as_regular_expression_node().is_some() {
                return true;
            }
            match (
                self.o.engine,
                recv.as_interpolated_regular_expression_node(),
            ) {
                (Engine::Whitequark(v), Some(re)) if v < 3.3 => static_string(
                    &self.interpolation(re.parts(), Some(re.opening_loc().as_slice())),
                ),
                _ => false,
            }
        }

        fn call(&self, c: &CallNode<'_>) -> Val {
            let name = c.name().as_slice();
            let mut args = self.arguments(c.arguments());
            let mut block = c.block();
            if let Some(b) = &block
                && b.as_block_argument_node().is_some()
            {
                args.push(self.node(b));
                block = None;
            }
            let block = block.and_then(|b| b.as_block_node());
            if c.call_operator_loc().is_none() {
                match name {
                    b"!" => {
                        let r = c
                            .receiver()
                            .map_or_else(|| n0("begin"), |r| check_condition(self.node(&r)));
                        return self.with_block(n("send", vec![r, sym(b"!")]), block);
                    }
                    b"=~" => {
                        if let Some(r) = c.receiver()
                            && self.match_op(&r)
                        {
                            let arg = c.arguments().and_then(|a| a.arguments().first());
                            return n("match_with_lvasgn", vec![self.node(&r), self.opt(arg)]);
                        }
                    }
                    b"[]=" => {
                        if let Some(a) = c.arguments()
                            && c.message_loc().is_none_or(|m| m.as_slice() != b"[]=")
                            && block.is_none()
                            && !c.is_safe_navigation()
                        {
                            let list: Vec<Node<'_>> = a.arguments().iter().collect();
                            if let Some((last, init)) = list.split_last() {
                                let mut ch = vec![self.opt(c.receiver()), sym(b"[]=")];
                                ch.extend(init.iter().map(|x| self.node(x)));
                                if let Some(b) = c.block() {
                                    ch.push(self.node(&b));
                                }
                                ch.push(self.node(last));
                                return n("send", ch);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Some(r) = c.receiver()
                && self.uminus_num(c, &r)
            {
                let mut v = self.node(&r);
                if name == b"-@" {
                    negate_leftmost(&mut v);
                }
                return v;
            }
            let ty = if c.is_safe_navigation() {
                "csend"
            } else {
                "send"
            };
            let recv = self.opt(c.receiver());
            let msg = c.message_loc();
            if name.ends_with(b"=")
                && let Some(m) = &msg
                && !m.as_slice().ends_with(b"=")
                && let Some(a) = c.arguments()
                && block.is_none()
            {
                let mut sel = m.as_slice().to_vec();
                sel.push(b'=');
                return n(
                    ty,
                    vec![recv, Val::Sym(sel), self.opt(a.arguments().last())],
                );
            }
            let sel = match &msg {
                None => sym(b"call"),
                // The Parser gem keeps the selector as written.
                Some(m)
                    if matches!(m.as_slice(), b"~@" | b"!@")
                        && matches!(self.o.engine, Engine::Whitequark(_)) =>
                {
                    sym(m.as_slice())
                }
                Some(_) => sym(name),
            };
            let mut ch = vec![recv, sel];
            ch.extend(args);
            self.with_block(n(ty, ch), block)
        }

        /// Whether the Parser gem reads `- 1.abs` (`-@`/`+@` on a chain
        /// starting at a numeric literal after blanks) as `(-1).abs`.
        fn uminus_num(&self, c: &CallNode<'_>, recv: &Node<'_>) -> bool {
            if !matches!(self.o.engine, Engine::Whitequark(_))
                || !matches!(c.name().as_slice(), b"-@" | b"+@")
                || c.call_operator_loc().is_some()
                || c.arguments().is_some()
                || c.block().is_some()
            {
                return false;
            }
            let Some(msg) = c.message_loc() else {
                return false;
            };
            self.numeric_chain(recv, msg.end() as usize)
        }

        fn numeric_chain(&self, cur: &Node<'_>, after: usize) -> bool {
            if matches!(
                cur,
                Node::IntegerNode { .. }
                    | Node::FloatNode { .. }
                    | Node::RationalNode { .. }
                    | Node::ImaginaryNode { .. }
            ) {
                let gap = &self.o.source[after..cur.location().start() as usize];
                return gap.iter().all(|&b| b == b' ' || b == b'\t');
            }
            let Some(call) = cur.as_call_node() else {
                return false;
            };
            let Some(r) = call.receiver() else {
                return false;
            };
            if call.name().as_slice() == b"**" && r.as_call_node().is_none() {
                return false;
            }
            self.numeric_chain(&r, after)
        }

        /// The `send` an operator-write on a call reads.
        fn op_call(
            &self,
            recv: Option<Node<'_>>,
            op: Option<ruby_prism::Location<'_>>,
            msg: bool,
            read: &[u8],
        ) -> Val {
            let ty = if op.is_some_and(|o| o.as_slice() == b"&.") {
                "csend"
            } else {
                "send"
            };
            let sel = if msg { sym(read) } else { sym(b"call") };
            n(ty, vec![self.opt(recv), sel])
        }

        fn index(
            &self,
            recv: Option<Node<'_>>,
            args: Option<ruby_prism::ArgumentsNode<'_>>,
            block: Option<ruby_prism::BlockArgumentNode<'_>>,
        ) -> Val {
            let mut ch = vec![self.opt(recv), sym(b"[]")];
            ch.extend(self.arguments(args));
            if let Some(b) = block {
                ch.push(self.node(&b.as_node()));
            }
            n("send", ch)
        }

        fn op_asgn(lhs: Val, op: &[u8], value: Val) -> Val {
            match op {
                b"&&" => n("and_asgn", vec![lhs, value]),
                b"||" => n("or_asgn", vec![lhs, value]),
                _ => n("op_asgn", vec![lhs, sym(op), value]),
            }
        }

        fn const_path(&self, parent: Option<Node<'_>>, name: &[u8], ty: &'static str) -> Val {
            let scope = match parent {
                None => n0("cbase"),
                Some(p) => self.node(&p),
            };
            n(ty, vec![scope, sym(name)])
        }

        /// `visit_begin_node`.
        fn begin_node(&self, b: &ruby_prism::BeginNode<'_>) -> Val {
            let mut rescues = vec![];
            let mut clause = b.rescue_clause();
            while let Some(r) = clause {
                let exceptions = r.exceptions();
                let list = if exceptions.is_empty() {
                    Val::Nil
                } else {
                    n("array", self.all(exceptions))
                };
                rescues.push(n(
                    "resbody",
                    vec![list, self.opt(r.reference()), self.stmts(r.statements())],
                ));
                clause = r.subsequent();
            }
            let body = begin_body(
                self.stmts(b.statements()),
                rescues,
                b.else_clause().map(|e| self.stmts(e.statements())),
                b.ensure_clause().map(|e| self.stmts(e.statements())),
            );
            if b.begin_keyword_loc().is_some() {
                kwbegin(body)
            } else {
                body
            }
        }

        fn multi_elements(
            &self,
            lefts: NodeList<'_>,
            rest: Option<Node<'_>>,
            rights: NodeList<'_>,
        ) -> Vec<Val> {
            let mut v = self.all(lefts);
            if let Some(r) = rest
                && r.as_implicit_rest_node().is_none()
            {
                // The Parser gem forwards only a call's bare `*`.
                let bare = r.as_splat_node().is_some_and(|s| s.expression().is_none());
                if bare
                    && !self.pattern
                    && !self.destructure
                    && matches!(self.o.engine, Engine::Whitequark(_))
                {
                    v.push(n0("splat"));
                } else {
                    v.push(self.node(&r));
                }
            }
            v.extend(self.all(rights));
            v
        }

        fn match_var(name: &[u8]) -> Val {
            n("match_var", vec![sym(name)])
        }

        /// `match_rest` with the source of the variable, if any.
        fn match_rest(name: Option<Node<'_>>) -> Val {
            match name {
                None => n0("match_rest"),
                Some(v) => n("match_rest", vec![Self::match_var(v.location().as_slice())]),
            }
        }

        fn assoc(&self, a: &ruby_prism::AssocNode<'_>) -> Val {
            let key = a.key();
            let value = a.value();
            if let Some(imp) = value.as_implicit_node() {
                if self.pattern {
                    return Self::match_var(&self.label_name(&key));
                }
                let v = imp.value();
                let iv = if let Some(c) = v.as_call_node() {
                    n("send", vec![Val::Nil, sym(c.name().as_slice())])
                } else if let Some(k) = v.as_constant_read_node() {
                    n("const", vec![Val::Nil, sym(k.name().as_slice())])
                } else if let Some(l) = v.as_local_variable_read_node() {
                    n("lvar", vec![sym(l.name().as_slice())])
                } else {
                    self.node(&v)
                };
                let k = key
                    .as_symbol_node()
                    .map_or(Val::Nil, |s| sym_node(s.unescaped()));
                return n("pair", vec![k, iv]);
            }
            if a.operator_loc().is_some() {
                return n("pair", vec![self.node(&key), self.node(&value)]);
            }
            let k = if let Some(s) = key.as_symbol_node() {
                self.symbol(&s)
            } else if let Some(i) = key.as_interpolated_symbol_node() {
                symbol_compose(self.all(i.parts()))
            } else {
                self.node(&key)
            };
            n("pair", vec![k, self.node(&value)])
        }

        /// A hash pattern label's variable name.
        fn label_name(&self, key: &Node<'_>) -> Vec<u8> {
            if let Some(s) = key.as_symbol_node() {
                return s.unescaped().to_vec();
            }
            fn first_str(v: &[Val]) -> Option<Vec<u8>> {
                v.iter().find_map(|v| match v {
                    Val::Node(p) if p.ty == "str" => v.str_value().map(<[u8]>::to_vec),
                    Val::Node(p) if p.ty == "begin" => first_str(&p.children),
                    _ => None,
                })
            }
            key.as_interpolated_symbol_node()
                .and_then(|i| first_str(&self.all(i.parts())))
                .unwrap_or_default()
        }

        /// A node kind upstream never builds on its own: equal only to
        /// itself.
        fn unsupported(node: &Node<'_>) -> Val {
            let l = node.location();
            let at = |v: u32| Val::Int(Int::from_u128(false, v as u128));
            n("<unsupported>", vec![at(l.start()), at(l.end())])
        }

        fn node(&self, node: &Node<'_>) -> Val {
            let v = self.node_untagged(node);
            if self.utf8_tags && forced_utf8(node) {
                tag_utf8(v)
            } else {
                v
            }
        }

        fn node_untagged(&self, node: &Node<'_>) -> Val {
            macro_rules! cast {
                ($f:ident) => {
                    node.$f().unwrap()
                };
            }
            match node {
                Node::AliasGlobalVariableNode { .. } => {
                    let a = cast!(as_alias_global_variable_node);
                    n(
                        "alias",
                        vec![self.node(&a.new_name()), self.node(&a.old_name())],
                    )
                }
                Node::AliasMethodNode { .. } => {
                    let a = cast!(as_alias_method_node);
                    n(
                        "alias",
                        vec![self.node(&a.new_name()), self.node(&a.old_name())],
                    )
                }
                Node::AlternationPatternNode { .. } => {
                    let a = cast!(as_alternation_pattern_node);
                    n(
                        "match_alt",
                        vec![self.node(&a.left()), self.node(&a.right())],
                    )
                }
                Node::AndNode { .. } => {
                    let a = cast!(as_and_node);
                    n("and", vec![self.node(&a.left()), self.node(&a.right())])
                }
                Node::OrNode { .. } => {
                    let a = cast!(as_or_node);
                    n("or", vec![self.node(&a.left()), self.node(&a.right())])
                }
                Node::ArrayNode { .. } => {
                    let a = cast!(as_array_node);
                    let opening = a.opening_loc().map(|l| l.as_slice());
                    let words = opening.is_some_and(|o| {
                        [b"%w", b"%W", b"%i", b"%I"]
                            .iter()
                            .any(|p| o.starts_with(*p))
                    });
                    if !words {
                        return n("array", self.all(a.elements()));
                    }
                    let mut v = vec![];
                    for e in a.elements().iter() {
                        if let Some(s) = e.as_string_node() {
                            v.extend(self.literal_parts(
                                s.unescaped(),
                                s.content_loc().as_slice(),
                                opening,
                                false,
                            ));
                        } else if let Some(i) = e.as_interpolated_string_node() {
                            v.push(string_compose(
                                i.opening_loc().is_some() || i.closing_loc().is_some(),
                                self.interpolation(i.parts(), opening),
                            ));
                        } else {
                            v.push(self.node(&e));
                        }
                    }
                    n("array", v)
                }
                Node::ArrayPatternNode { .. } => {
                    let a = cast!(as_array_pattern_node);
                    let implicit = a
                        .rest()
                        .is_some_and(|r| r.as_implicit_rest_node().is_some());
                    let elements = self.multi_elements(a.requireds(), a.rest(), a.posts());
                    let pat = n(
                        if implicit && !elements.is_empty() {
                            "array_pattern_with_tail"
                        } else {
                            "array_pattern"
                        },
                        elements,
                    );
                    match a.constant() {
                        Some(c) => n("const_pattern", vec![self.node(&c), pat]),
                        None => pat,
                    }
                }
                Node::FindPatternNode { .. } => {
                    let f = cast!(as_find_pattern_node);
                    let mut v = vec![self.node(&f.left().as_node())];
                    v.extend(self.all(f.requireds()));
                    v.push(self.node(&f.right().as_node()));
                    let pat = n("find_pattern", v);
                    match f.constant() {
                        Some(c) => n("const_pattern", vec![self.node(&c), pat]),
                        None => pat,
                    }
                }
                Node::HashPatternNode { .. } => {
                    let h = cast!(as_hash_pattern_node);
                    let mut v = self.all(h.elements());
                    if let Some(r) = h.rest() {
                        v.push(self.node(&r));
                    }
                    let pat = n("hash_pattern", v);
                    match h.constant() {
                        Some(c) => n("const_pattern", vec![self.node(&c), pat]),
                        None => pat,
                    }
                }
                Node::AssocNode { .. } => self.assoc(&cast!(as_assoc_node)),
                Node::AssocSplatNode { .. } => {
                    let a = cast!(as_assoc_splat_node);
                    if self.pattern {
                        Self::match_rest(a.value())
                    } else if a.value().is_none() && self.fwd & FWD_KWREST != 0 {
                        n0("forwarded_kwrestarg")
                    } else {
                        n("kwsplat", vec![self.opt(a.value())])
                    }
                }
                Node::SplatNode { .. } => {
                    let s = cast!(as_splat_node);
                    let e = s.expression();
                    let whitequark_pattern =
                        self.pattern && matches!(self.o.engine, Engine::Whitequark(_));
                    if e.is_none() && self.fwd & FWD_REST != 0 && !whitequark_pattern {
                        n0("forwarded_restarg")
                    } else if self.destructure {
                        match e {
                            Some(e) => n("restarg", vec![sym(e.location().as_slice())]),
                            None => n0("restarg"),
                        }
                    } else if self.pattern {
                        Self::match_rest(e)
                    } else {
                        match e {
                            Some(e) => n("splat", vec![self.node(&e)]),
                            None => n0("splat"),
                        }
                    }
                }
                Node::BackReferenceReadNode { .. } => n(
                    "back_ref",
                    vec![sym(cast!(as_back_reference_read_node).name().as_slice())],
                ),
                Node::NumberedReferenceReadNode { .. } => {
                    let v = cast!(as_numbered_reference_read_node).number();
                    n("nth_ref", vec![Val::Int(Int::from_u128(false, v as u128))])
                }
                Node::BeginNode { .. } => self.begin_node(&cast!(as_begin_node)),
                Node::BlockArgumentNode { .. } => n(
                    "block_pass",
                    vec![self.opt(cast!(as_block_argument_node).expression())],
                ),
                Node::BlockLocalVariableNode { .. } => n(
                    "shadowarg",
                    vec![sym(cast!(as_block_local_variable_node).name().as_slice())],
                ),
                Node::BlockParameterNode { .. } => {
                    let b = cast!(as_block_parameter_node);
                    n(
                        "blockarg",
                        vec![b.name().map_or(Val::Nil, |x| sym(x.as_slice()))],
                    )
                }
                Node::NoBlockParameterNode { .. } => n0("blocknilarg"),
                Node::BreakNode { .. } => {
                    n("break", self.arguments(cast!(as_break_node).arguments()))
                }
                Node::NextNode { .. } => n("next", self.arguments(cast!(as_next_node).arguments())),
                Node::ReturnNode { .. } => {
                    n("return", self.arguments(cast!(as_return_node).arguments()))
                }
                Node::YieldNode { .. } => {
                    n("yield", self.arguments(cast!(as_yield_node).arguments()))
                }
                Node::RedoNode { .. } => n0("redo"),
                Node::RetryNode { .. } => n0("retry"),
                Node::CallNode { .. } => self.call(&cast!(as_call_node)),
                Node::CallOperatorWriteNode { .. } => {
                    let c = cast!(as_call_operator_write_node);
                    let lhs = self.op_call(
                        c.receiver(),
                        c.call_operator_loc(),
                        c.message_loc().is_some(),
                        c.read_name().as_slice(),
                    );
                    let op = c.binary_operator_loc().as_slice();
                    Self::op_asgn(
                        lhs,
                        op.strip_suffix(b"=").unwrap_or(op),
                        self.node(&c.value()),
                    )
                }
                Node::CallAndWriteNode { .. } => {
                    let c = cast!(as_call_and_write_node);
                    let lhs = self.op_call(
                        c.receiver(),
                        c.call_operator_loc(),
                        c.message_loc().is_some(),
                        c.read_name().as_slice(),
                    );
                    Self::op_asgn(lhs, b"&&", self.node(&c.value()))
                }
                Node::CallOrWriteNode { .. } => {
                    let c = cast!(as_call_or_write_node);
                    let lhs = self.op_call(
                        c.receiver(),
                        c.call_operator_loc(),
                        c.message_loc().is_some(),
                        c.read_name().as_slice(),
                    );
                    Self::op_asgn(lhs, b"||", self.node(&c.value()))
                }
                Node::CallTargetNode { .. } => {
                    let c = cast!(as_call_target_node);
                    let ty = if c.call_operator_loc().as_slice() == b"&." {
                        "csend"
                    } else {
                        "send"
                    };
                    let mut sel = c.message_loc().as_slice().to_vec();
                    sel.push(b'=');
                    n(ty, vec![self.node(&c.receiver()), Val::Sym(sel)])
                }
                Node::IndexOperatorWriteNode { .. } => {
                    let c = cast!(as_index_operator_write_node);
                    let lhs = self.index(c.receiver(), c.arguments(), c.block());
                    let op = c.binary_operator_loc().as_slice();
                    Self::op_asgn(
                        lhs,
                        op.strip_suffix(b"=").unwrap_or(op),
                        self.node(&c.value()),
                    )
                }
                Node::IndexAndWriteNode { .. } => {
                    let c = cast!(as_index_and_write_node);
                    let lhs = self.index(c.receiver(), c.arguments(), c.block());
                    Self::op_asgn(lhs, b"&&", self.node(&c.value()))
                }
                Node::IndexOrWriteNode { .. } => {
                    let c = cast!(as_index_or_write_node);
                    let lhs = self.index(c.receiver(), c.arguments(), c.block());
                    Self::op_asgn(lhs, b"||", self.node(&c.value()))
                }
                Node::IndexTargetNode { .. } => {
                    let c = cast!(as_index_target_node);
                    let mut ch = vec![self.node(&c.receiver()), sym(b"[]=")];
                    ch.extend(self.arguments(c.arguments()));
                    n("send", ch)
                }
                Node::CapturePatternNode { .. } => {
                    let c = cast!(as_capture_pattern_node);
                    n(
                        "match_as",
                        vec![self.node(&c.value()), self.node(&c.target().as_node())],
                    )
                }
                Node::CaseNode { .. } => {
                    let c = cast!(as_case_node);
                    let mut ch = vec![self.opt(c.predicate())];
                    ch.extend(self.all(c.conditions()));
                    ch.push(
                        c.else_clause()
                            .map_or(Val::Nil, |e| self.stmts(e.statements())),
                    );
                    n("case", ch)
                }
                Node::CaseMatchNode { .. } => {
                    let c = cast!(as_case_match_node);
                    let mut ch = vec![self.opt(c.predicate())];
                    ch.extend(self.all(c.conditions()));
                    ch.push(match c.else_clause() {
                        None => Val::Nil,
                        Some(e) => match self.stmts(e.statements()) {
                            Val::Nil => n0("empty_else"),
                            v => v,
                        },
                    });
                    n("case_match", ch)
                }
                Node::WhenNode { .. } => {
                    let w = cast!(as_when_node);
                    let mut ch = self.all(w.conditions());
                    ch.push(self.stmts(w.statements()));
                    n("when", ch)
                }
                Node::InNode { .. } => {
                    let i = cast!(as_in_node);
                    let p = i.pattern();
                    let pat = self.in_pattern(true);
                    let (pattern, guard) = if let Some(c) = p.as_if_node() {
                        (
                            pat.stmts(c.statements()),
                            n("if_guard", vec![self.node(&c.predicate())]),
                        )
                    } else if let Some(c) = p.as_unless_node() {
                        (
                            pat.stmts(c.statements()),
                            n("unless_guard", vec![self.node(&c.predicate())]),
                        )
                    } else {
                        (pat.node(&p), Val::Nil)
                    };
                    n(
                        "in_pattern",
                        vec![pattern, guard, self.stmts(i.statements())],
                    )
                }
                Node::ClassNode { .. } => {
                    let c = cast!(as_class_node);
                    let body = self.with_fwd(0).opt(c.body());
                    n(
                        "class",
                        vec![
                            self.node(&c.constant_path()),
                            self.opt(c.superclass()),
                            body,
                        ],
                    )
                }
                Node::ModuleNode { .. } => {
                    let m = cast!(as_module_node);
                    let body = self.with_fwd(0).opt(m.body());
                    n("module", vec![self.node(&m.constant_path()), body])
                }
                Node::SingletonClassNode { .. } => {
                    let s = cast!(as_singleton_class_node);
                    let body = self.with_fwd(0).opt(s.body());
                    n("sclass", vec![self.node(&s.expression()), body])
                }
                Node::ClassVariableReadNode { .. } => n(
                    "cvar",
                    vec![sym(cast!(as_class_variable_read_node).name().as_slice())],
                ),
                Node::ClassVariableTargetNode { .. } => n(
                    "cvasgn",
                    vec![sym(cast!(as_class_variable_target_node).name().as_slice())],
                ),
                Node::ClassVariableWriteNode { .. } => {
                    let w = cast!(as_class_variable_write_node);
                    n(
                        "cvasgn",
                        vec![sym(w.name().as_slice()), self.node(&w.value())],
                    )
                }
                Node::ClassVariableOperatorWriteNode { .. } => {
                    let w = cast!(as_class_variable_operator_write_node);
                    Self::op_asgn(
                        n("cvasgn", vec![sym(w.name().as_slice())]),
                        w.binary_operator().as_slice(),
                        self.node(&w.value()),
                    )
                }
                Node::ClassVariableAndWriteNode { .. } => {
                    let w = cast!(as_class_variable_and_write_node);
                    Self::op_asgn(
                        n("cvasgn", vec![sym(w.name().as_slice())]),
                        b"&&",
                        self.node(&w.value()),
                    )
                }
                Node::ClassVariableOrWriteNode { .. } => {
                    let w = cast!(as_class_variable_or_write_node);
                    Self::op_asgn(
                        n("cvasgn", vec![sym(w.name().as_slice())]),
                        b"||",
                        self.node(&w.value()),
                    )
                }
                Node::InstanceVariableReadNode { .. } => n(
                    "ivar",
                    vec![sym(cast!(as_instance_variable_read_node).name().as_slice())],
                ),
                Node::InstanceVariableTargetNode { .. } => n(
                    "ivasgn",
                    vec![sym(cast!(as_instance_variable_target_node)
                        .name()
                        .as_slice())],
                ),
                Node::InstanceVariableWriteNode { .. } => {
                    let w = cast!(as_instance_variable_write_node);
                    n(
                        "ivasgn",
                        vec![sym(w.name().as_slice()), self.node(&w.value())],
                    )
                }
                Node::InstanceVariableOperatorWriteNode { .. } => {
                    let w = cast!(as_instance_variable_operator_write_node);
                    Self::op_asgn(
                        n("ivasgn", vec![sym(w.name().as_slice())]),
                        w.binary_operator().as_slice(),
                        self.node(&w.value()),
                    )
                }
                Node::InstanceVariableAndWriteNode { .. } => {
                    let w = cast!(as_instance_variable_and_write_node);
                    Self::op_asgn(
                        n("ivasgn", vec![sym(w.name().as_slice())]),
                        b"&&",
                        self.node(&w.value()),
                    )
                }
                Node::InstanceVariableOrWriteNode { .. } => {
                    let w = cast!(as_instance_variable_or_write_node);
                    Self::op_asgn(
                        n("ivasgn", vec![sym(w.name().as_slice())]),
                        b"||",
                        self.node(&w.value()),
                    )
                }
                Node::GlobalVariableReadNode { .. } => n(
                    "gvar",
                    vec![sym(cast!(as_global_variable_read_node).name().as_slice())],
                ),
                Node::GlobalVariableTargetNode { .. } => n(
                    "gvasgn",
                    vec![sym(cast!(as_global_variable_target_node).name().as_slice())],
                ),
                Node::GlobalVariableWriteNode { .. } => {
                    let w = cast!(as_global_variable_write_node);
                    n(
                        "gvasgn",
                        vec![sym(w.name().as_slice()), self.node(&w.value())],
                    )
                }
                Node::GlobalVariableOperatorWriteNode { .. } => {
                    let w = cast!(as_global_variable_operator_write_node);
                    Self::op_asgn(
                        n("gvasgn", vec![sym(w.name().as_slice())]),
                        w.binary_operator().as_slice(),
                        self.node(&w.value()),
                    )
                }
                Node::GlobalVariableAndWriteNode { .. } => {
                    let w = cast!(as_global_variable_and_write_node);
                    Self::op_asgn(
                        n("gvasgn", vec![sym(w.name().as_slice())]),
                        b"&&",
                        self.node(&w.value()),
                    )
                }
                Node::GlobalVariableOrWriteNode { .. } => {
                    let w = cast!(as_global_variable_or_write_node);
                    Self::op_asgn(
                        n("gvasgn", vec![sym(w.name().as_slice())]),
                        b"||",
                        self.node(&w.value()),
                    )
                }
                Node::LocalVariableReadNode { .. } => n(
                    "lvar",
                    vec![sym(cast!(as_local_variable_read_node).name().as_slice())],
                ),
                Node::ItLocalVariableReadNode { .. } => match self.o.engine {
                    Engine::Translation { it_blocks: true } => n("lvar", vec![sym(b"it")]),
                    _ => n("send", vec![Val::Nil, sym(b"it")]),
                },
                Node::LocalVariableTargetNode { .. } => {
                    let name = cast!(as_local_variable_target_node).name();
                    if self.pattern {
                        Self::match_var(name.as_slice())
                    } else {
                        n("lvasgn", vec![sym(name.as_slice())])
                    }
                }
                Node::LocalVariableWriteNode { .. } => {
                    let w = cast!(as_local_variable_write_node);
                    n(
                        "lvasgn",
                        vec![sym(w.name().as_slice()), self.node(&w.value())],
                    )
                }
                Node::LocalVariableOperatorWriteNode { .. } => {
                    let w = cast!(as_local_variable_operator_write_node);
                    Self::op_asgn(
                        n("lvasgn", vec![sym(w.name().as_slice())]),
                        w.binary_operator().as_slice(),
                        self.node(&w.value()),
                    )
                }
                Node::LocalVariableAndWriteNode { .. } => {
                    let w = cast!(as_local_variable_and_write_node);
                    Self::op_asgn(
                        n("lvasgn", vec![sym(w.name().as_slice())]),
                        b"&&",
                        self.node(&w.value()),
                    )
                }
                Node::LocalVariableOrWriteNode { .. } => {
                    let w = cast!(as_local_variable_or_write_node);
                    Self::op_asgn(
                        n("lvasgn", vec![sym(w.name().as_slice())]),
                        b"||",
                        self.node(&w.value()),
                    )
                }
                Node::ConstantReadNode { .. } => n(
                    "const",
                    vec![
                        Val::Nil,
                        sym(cast!(as_constant_read_node).name().as_slice()),
                    ],
                ),
                Node::ConstantTargetNode { .. } => n(
                    "casgn",
                    vec![
                        Val::Nil,
                        sym(cast!(as_constant_target_node).name().as_slice()),
                    ],
                ),
                Node::ConstantWriteNode { .. } => {
                    let w = cast!(as_constant_write_node);
                    n(
                        "casgn",
                        vec![Val::Nil, sym(w.name().as_slice()), self.node(&w.value())],
                    )
                }
                Node::ConstantOperatorWriteNode { .. } => {
                    let w = cast!(as_constant_operator_write_node);
                    let lhs = n("casgn", vec![Val::Nil, sym(w.name().as_slice())]);
                    Self::op_asgn(lhs, w.binary_operator().as_slice(), self.node(&w.value()))
                }
                Node::ConstantAndWriteNode { .. } => {
                    let w = cast!(as_constant_and_write_node);
                    Self::op_asgn(
                        n("casgn", vec![Val::Nil, sym(w.name().as_slice())]),
                        b"&&",
                        self.node(&w.value()),
                    )
                }
                Node::ConstantOrWriteNode { .. } => {
                    let w = cast!(as_constant_or_write_node);
                    Self::op_asgn(
                        n("casgn", vec![Val::Nil, sym(w.name().as_slice())]),
                        b"||",
                        self.node(&w.value()),
                    )
                }
                Node::ConstantPathNode { .. } => {
                    let c = cast!(as_constant_path_node);
                    let name = c
                        .name()
                        .map_or_else(|| c.name_loc().as_slice(), |x| x.as_slice());
                    self.const_path(c.parent(), name, "const")
                }
                Node::ConstantPathTargetNode { .. } => {
                    let c = cast!(as_constant_path_target_node);
                    let name = c
                        .name()
                        .map_or_else(|| c.name_loc().as_slice(), |x| x.as_slice());
                    self.const_path(c.parent(), name, "casgn")
                }
                Node::ConstantPathWriteNode { .. } => {
                    let w = cast!(as_constant_path_write_node);
                    let mut lhs = self.casgn_path(&w.target());
                    if let Val::Node(p) = &mut lhs {
                        p.children.push(self.node(&w.value()));
                    }
                    lhs
                }
                Node::ConstantPathOperatorWriteNode { .. } => {
                    let w = cast!(as_constant_path_operator_write_node);
                    Self::op_asgn(
                        self.casgn_path(&w.target()),
                        w.binary_operator().as_slice(),
                        self.node(&w.value()),
                    )
                }
                Node::ConstantPathAndWriteNode { .. } => {
                    let w = cast!(as_constant_path_and_write_node);
                    Self::op_asgn(self.casgn_path(&w.target()), b"&&", self.node(&w.value()))
                }
                Node::ConstantPathOrWriteNode { .. } => {
                    let w = cast!(as_constant_path_or_write_node);
                    Self::op_asgn(self.casgn_path(&w.target()), b"||", self.node(&w.value()))
                }
                Node::DefNode { .. } => {
                    let d = cast!(as_def_node);
                    let args = n(
                        "args",
                        d.parameters().map(|p| self.params(&p)).unwrap_or_default(),
                    );
                    let body = self.with_fwd(def_forwarding(d.parameters())).opt(d.body());
                    // As written: Prism names `def ~@` `~`.
                    let name = sym(d.name_loc().as_slice());
                    match d.receiver() {
                        None => n("def", vec![name, args, body]),
                        Some(r) => {
                            let r = match r.as_parentheses_node() {
                                Some(p) => self.opt(p.body()),
                                None => self.node(&r),
                            };
                            n("defs", vec![r, name, args, body])
                        }
                    }
                }
                Node::DefinedNode { .. } => {
                    let d = cast!(as_defined_node);
                    let value = self.node(&d.value());
                    let newline = d.lparen_loc().is_some_and(|l| {
                        let start = d.keyword_loc().start() as usize;
                        self.o.source[start..l.end() as usize].contains(&b'\n')
                    });
                    n("defined?", vec![if newline { paren(value) } else { value }])
                }
                Node::ElseNode { .. } => self.stmts(cast!(as_else_node).statements()),
                Node::EmbeddedStatementsNode { .. } => {
                    paren(self.stmts(cast!(as_embedded_statements_node).statements()))
                }
                Node::EmbeddedVariableNode { .. } => {
                    self.node(&cast!(as_embedded_variable_node).variable())
                }
                Node::ErrorRecoveryNode { .. } => n0("missing"),
                Node::FalseNode { .. } => n0("false"),
                Node::TrueNode { .. } => n0("true"),
                Node::NilNode { .. } => n0("nil"),
                Node::SelfNode { .. } => n0("self"),
                Node::FloatNode { .. } => {
                    n("float", vec![Val::Float(cast!(as_float_node).value())])
                }
                Node::IntegerNode { .. } => n(
                    "int",
                    vec![Val::Int(Int::prism(&cast!(as_integer_node).value()))],
                ),
                Node::RationalNode { .. } => {
                    let r = cast!(as_rational_node);
                    n(
                        "rational",
                        vec![rational(
                            Int::prism(&r.numerator()),
                            Int::prism(&r.denominator()),
                        )],
                    )
                }
                Node::ImaginaryNode { .. } => {
                    let i = cast!(as_imaginary_node);
                    let num = match self.node(&i.numeric()) {
                        Val::Node(p) => match p.children.into_iter().next() {
                            Some(Val::Int(v)) => Num::Int(v),
                            Some(Val::Float(v)) => Num::Float(v),
                            Some(Val::Rational(a, b)) => Num::Rational(a, b),
                            _ => return Self::unsupported(node),
                        },
                        _ => return Self::unsupported(node),
                    };
                    n("complex", vec![Val::Complex(num)])
                }
                Node::FlipFlopNode { .. } => {
                    let r = cast!(as_flip_flop_node);
                    n(
                        if r.is_exclude_end() {
                            "erange"
                        } else {
                            "irange"
                        },
                        vec![self.opt(r.left()), self.opt(r.right())],
                    )
                }
                Node::RangeNode { .. } => {
                    let r = cast!(as_range_node);
                    n(
                        if r.is_exclude_end() {
                            "erange"
                        } else {
                            "irange"
                        },
                        vec![self.opt(r.left()), self.opt(r.right())],
                    )
                }
                Node::ForNode { .. } => {
                    let f = cast!(as_for_node);
                    n(
                        "for",
                        vec![
                            self.node(&f.index()),
                            self.node(&f.collection()),
                            self.stmts(f.statements()),
                        ],
                    )
                }
                Node::ForwardingArgumentsNode { .. } => n0("forwarded_args"),
                Node::ForwardingParameterNode { .. } => n0("forward_arg"),
                Node::ForwardingSuperNode { .. } => {
                    let s = cast!(as_forwarding_super_node);
                    self.with_block(n0("zsuper"), s.block())
                }
                Node::SuperNode { .. } => {
                    let s = cast!(as_super_node);
                    let mut args = self.arguments(s.arguments());
                    let mut block = s.block();
                    if let Some(b) = &block
                        && b.as_block_argument_node().is_some()
                    {
                        args.push(self.node(b));
                        block = None;
                    }
                    self.with_block(n("super", args), block.and_then(|b| b.as_block_node()))
                }
                Node::HashNode { .. } => n("hash", self.all(cast!(as_hash_node).elements())),
                Node::KeywordHashNode { .. } => {
                    n("hash", self.all(cast!(as_keyword_hash_node).elements()))
                }
                Node::IfNode { .. } => {
                    let i = cast!(as_if_node);
                    n(
                        "if",
                        vec![
                            check_condition(self.node(&i.predicate())),
                            self.stmts(i.statements()),
                            self.opt(i.subsequent()),
                        ],
                    )
                }
                Node::UnlessNode { .. } => {
                    let u = cast!(as_unless_node);
                    let else_ = u
                        .else_clause()
                        .map_or(Val::Nil, |e| self.stmts(e.statements()));
                    n(
                        "if",
                        vec![
                            check_condition(self.node(&u.predicate())),
                            else_,
                            self.stmts(u.statements()),
                        ],
                    )
                }
                Node::WhileNode { .. } => {
                    let w = cast!(as_while_node);
                    let modifier = w.location().start() != w.while_keyword_loc().start();
                    self.while_node("while", modifier, &w.predicate(), w.statements())
                }
                Node::UntilNode { .. } => {
                    let w = cast!(as_until_node);
                    let modifier = w.location().start() != w.until_keyword_loc().start();
                    self.while_node("until", modifier, &w.predicate(), w.statements())
                }
                Node::InterpolatedMatchLastLineNode { .. } => {
                    let r = cast!(as_interpolated_match_last_line_node);
                    let opening = r.opening_loc().as_slice();
                    self.regexp(
                        r.closing_loc().as_slice(),
                        self.interpolation(r.parts(), Some(opening)),
                    )
                }
                Node::InterpolatedRegularExpressionNode { .. } => {
                    let r = cast!(as_interpolated_regular_expression_node);
                    let opening = r.opening_loc().as_slice();
                    self.regexp(
                        r.closing_loc().as_slice(),
                        self.interpolation(r.parts(), Some(opening)),
                    )
                }
                Node::MatchLastLineNode { .. } => {
                    let r = cast!(as_match_last_line_node);
                    let opening = r.opening_loc().as_slice();
                    let parts = self.literal_parts(
                        r.unescaped(),
                        r.content_loc().as_slice(),
                        Some(opening),
                        true,
                    );
                    self.regexp(r.closing_loc().as_slice(), parts)
                }
                Node::RegularExpressionNode { .. } => {
                    let r = cast!(as_regular_expression_node);
                    let opening = r.opening_loc().as_slice();
                    let parts = self.literal_parts(
                        r.unescaped(),
                        r.content_loc().as_slice(),
                        Some(opening),
                        true,
                    );
                    self.regexp(r.closing_loc().as_slice(), parts)
                }
                Node::InterpolatedStringNode { .. } => {
                    let s = cast!(as_interpolated_string_node);
                    let opening = s.opening_loc().map(|l| l.as_slice());
                    match opening {
                        Some(op) if op.starts_with(b"<<") => {
                            self.heredoc_parts(op, s.parts(), false)
                        }
                        _ => string_compose(
                            opening.is_some() || s.closing_loc().is_some(),
                            self.interpolation(s.parts(), opening),
                        ),
                    }
                }
                Node::InterpolatedSymbolNode { .. } => {
                    let s = cast!(as_interpolated_symbol_node);
                    let opening = s.opening_loc().map(|l| l.as_slice());
                    symbol_compose(self.interpolation(s.parts(), opening))
                }
                Node::InterpolatedXStringNode { .. } => {
                    let s = cast!(as_interpolated_x_string_node);
                    let opening = s.opening_loc().as_slice();
                    if opening.starts_with(b"<<") {
                        self.heredoc_parts(opening, s.parts(), true)
                    } else {
                        n("xstr", self.interpolation(s.parts(), Some(opening)))
                    }
                }
                Node::StringNode { .. } => self.string(&cast!(as_string_node)),
                Node::SymbolNode { .. } => self.symbol(&cast!(as_symbol_node)),
                Node::XStringNode { .. } => {
                    let s = cast!(as_x_string_node);
                    let opening = s.opening_loc().as_slice();
                    let content = s.content_loc().as_slice();
                    if opening.starts_with(b"<<") {
                        self.heredoc(
                            opening,
                            None,
                            vec![HPart::Str(s.unescaped().to_vec(), content)],
                            true,
                        )
                    } else {
                        n(
                            "xstr",
                            self.literal_parts(s.unescaped(), content, Some(opening), true),
                        )
                    }
                }
                Node::KeywordRestParameterNode { .. } => {
                    let k = cast!(as_keyword_rest_parameter_node);
                    match k.name() {
                        Some(x) => n("kwrestarg", vec![sym(x.as_slice())]),
                        None => n0("kwrestarg"),
                    }
                }
                Node::RestParameterNode { .. } => {
                    let k = cast!(as_rest_parameter_node);
                    match k.name() {
                        Some(x) => n("restarg", vec![sym(x.as_slice())]),
                        None => n0("restarg"),
                    }
                }
                Node::NoKeywordsParameterNode { .. } => n0(if self.pattern {
                    "match_nil_pattern"
                } else {
                    "kwnilarg"
                }),
                Node::OptionalKeywordParameterNode { .. } => {
                    let p = cast!(as_optional_keyword_parameter_node);
                    n(
                        "kwoptarg",
                        vec![sym(p.name().as_slice()), self.node(&p.value())],
                    )
                }
                Node::OptionalParameterNode { .. } => {
                    let p = cast!(as_optional_parameter_node);
                    n(
                        "optarg",
                        vec![sym(p.name().as_slice()), self.node(&p.value())],
                    )
                }
                Node::RequiredKeywordParameterNode { .. } => n(
                    "kwarg",
                    vec![sym(cast!(as_required_keyword_parameter_node)
                        .name()
                        .as_slice())],
                ),
                Node::RequiredParameterNode { .. } => n(
                    "arg",
                    vec![sym(cast!(as_required_parameter_node).name().as_slice())],
                ),
                Node::LambdaNode { .. } => {
                    let l = cast!(as_lambda_node);
                    self.block(
                        n("send", vec![Val::Nil, sym(b"lambda")]),
                        l.parameters(),
                        l.body(),
                    )
                }
                Node::MatchPredicateNode { .. } => {
                    let m = cast!(as_match_predicate_node);
                    // `expr in pattern` was 2.7's rightward assignment.
                    let ty = match self.o.engine {
                        Engine::Whitequark(v) if v < 3.0 => "match_pattern",
                        _ => "match_pattern_p",
                    };
                    n(
                        ty,
                        vec![
                            self.node(&m.value()),
                            self.in_pattern(true).node(&m.pattern()),
                        ],
                    )
                }
                Node::MatchRequiredNode { .. } => {
                    let m = cast!(as_match_required_node);
                    n(
                        "match_pattern",
                        vec![
                            self.node(&m.value()),
                            self.in_pattern(true).node(&m.pattern()),
                        ],
                    )
                }
                Node::MatchWriteNode { .. } => {
                    let c = cast!(as_match_write_node).call();
                    let arg = c.arguments().and_then(|a| a.arguments().first());
                    n(
                        "match_with_lvasgn",
                        vec![self.opt(c.receiver()), self.opt(arg)],
                    )
                }
                Node::MultiTargetNode { .. } => {
                    let m = cast!(as_multi_target_node);
                    n("mlhs", self.multi_elements(m.lefts(), m.rest(), m.rights()))
                }
                Node::MultiWriteNode { .. } => {
                    let m = cast!(as_multi_write_node);
                    let lefts: Vec<Node<'_>> = m.lefts().iter().collect();
                    let elements = match (&lefts[..], m.rest(), m.rights().is_empty()) {
                        ([only], None, true) if only.as_multi_target_node().is_some() => {
                            let t = only.as_multi_target_node().unwrap();
                            self.multi_elements(t.lefts(), t.rest(), t.rights())
                        }
                        _ => self.multi_elements(m.lefts(), m.rest(), m.rights()),
                    };
                    n("masgn", vec![n("mlhs", elements), self.node(&m.value())])
                }
                Node::NumberedParametersNode { .. } | Node::ItParametersNode { .. } => {
                    Self::unsupported(node)
                }
                Node::ParenthesesNode { .. } => paren(self.opt(cast!(as_parentheses_node).body())),
                Node::PinnedExpressionNode { .. } => {
                    let p = cast!(as_pinned_expression_node);
                    n(
                        "pin",
                        vec![paren(self.in_pattern(false).node(&p.expression()))],
                    )
                }
                Node::PinnedVariableNode { .. } => n(
                    "pin",
                    vec![self.node(&cast!(as_pinned_variable_node).variable())],
                ),
                Node::PostExecutionNode { .. } => n(
                    "postexe",
                    vec![self.stmts(cast!(as_post_execution_node).statements())],
                ),
                Node::PreExecutionNode { .. } => n(
                    "preexe",
                    vec![self.stmts(cast!(as_pre_execution_node).statements())],
                ),
                Node::ProgramNode { .. } => self.stmts(Some(cast!(as_program_node).statements())),
                Node::StatementsNode { .. } => self.stmts(Some(cast!(as_statements_node))),
                Node::RescueModifierNode { .. } => {
                    let r = cast!(as_rescue_modifier_node);
                    let body = n(
                        "resbody",
                        vec![Val::Nil, Val::Nil, self.node(&r.rescue_expression())],
                    );
                    begin_body(self.node(&r.expression()), vec![body], None, None)
                }
                Node::ShareableConstantNode { .. } => {
                    self.node(&cast!(as_shareable_constant_node).write())
                }
                Node::SourceEncodingNode { .. } => n(
                    "const",
                    vec![n("const", vec![Val::Nil, sym(b"Encoding")]), sym(b"UTF_8")],
                ),
                Node::SourceFileNode { .. } => mk_str(self.o.path),
                Node::SourceLineNode { .. } => {
                    let line = node.location().start_line().max(0) as u128;
                    n("int", vec![Val::Int(Int::from_u128(false, line))])
                }
                Node::UndefNode { .. } => n("undef", self.all(cast!(as_undef_node).names())),
                Node::ArgumentsNode { .. }
                | Node::BlockNode { .. }
                | Node::BlockParametersNode { .. }
                | Node::EnsureNode { .. }
                | Node::ImplicitNode { .. }
                | Node::ImplicitRestNode { .. }
                | Node::ParametersNode { .. }
                | Node::RescueNode { .. } => Self::unsupported(node),
            }
        }

        fn casgn_path(&self, c: &ruby_prism::ConstantPathNode<'_>) -> Val {
            let name = c
                .name()
                .map_or_else(|| c.name_loc().as_slice(), |x| x.as_slice());
            self.const_path(c.parent(), name, "casgn")
        }

        fn while_node(
            &self,
            ty: &'static str,
            modifier: bool,
            pred: &Node<'_>,
            body: Option<StatementsNode<'_>>,
        ) -> Val {
            let body = self.stmts(body);
            let ty = match (modifier, body.ty(), ty) {
                (true, Some("kwbegin"), "while") => "while_post",
                (true, Some("kwbegin"), _) => "until_post",
                _ => ty,
            };
            n(ty, vec![check_condition(self.node(pred)), body])
        }

        fn heredoc_parts(&self, opening: &[u8], parts: NodeList<'_>, xstr: bool) -> Val {
            let forced = self.utf8_tags && parts.iter().any(|p| forced_utf8(&p));
            let prefix = parts
                .first()
                .map(|p| self.line_prefix(p.location().start() as usize));
            let parts = parts
                .iter()
                .map(|p| match p.as_string_node() {
                    Some(s) => HPart::Str(s.unescaped().to_vec(), s.content_loc().as_slice()),
                    None => HPart::Node(p),
                })
                .collect();
            let v = self.heredoc(opening, prefix, parts, xstr);
            if forced { tag_utf8(v) } else { v }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_with_errors(src: &str) -> (Vec<Offense>, Vec<usize>) {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = crate::source::SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let engine = parser_eq::Engine::Translation { it_blocks: false };
        let mut errors = vec![];
        let nodes = crate::cops::nodes::NodeIndex::build(&result.node());
        let mut offs = check(&file, &nodes, engine, b"/x/t.rb", &mut errors);
        crate::offense::sort(&mut offs);
        (offs, errors)
    }

    fn run(src: &str) -> Vec<Offense> {
        run_with_errors(src).0
    }

    /// (offense source, start, message method) of each offense.
    fn offenses(src: &str) -> Vec<(usize, String)> {
        run(src)
            .into_iter()
            .map(|o| (o.begin, src[o.begin..o.end].to_string()))
            .collect()
    }

    fn corrected(src: &str) -> String {
        let mut out = src.to_string();
        let mut edits: Vec<Edit> = run(src).into_iter().flat_map(|o| o.edits).collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.begin));
        for e in edits {
            out.replace_range(e.begin..e.end, &e.replacement_str());
        }
        out
    }

    #[test]
    fn variables() {
        for (src, fixed) in [
            ("foo = foo.concat(ary)\n", "foo.concat(ary)\n"),
            ("@foo = @foo.concat(ary)\n", "@foo.concat(ary)\n"),
            ("@@foo = @@foo.concat(ary)\n", "@@foo.concat(ary)\n"),
            ("$foo = $foo.concat(ary)\n", "$foo.concat(ary)\n"),
            ("foo = foo&.concat(ary)\n", "foo&.concat(ary)\n"),
            ("foo = foo.delete_if { true }\n", "foo.delete_if { true }\n"),
            ("a = a.map!(&:x)\n", "a.map!(&:x)\n"),
            ("a = a.map! do\r\n1\r\nend\r\n", "a.map! do\n1\nend\r\n"),
        ] {
            assert_eq!(offenses(src).len(), 1, "{src}");
            assert_eq!(corrected(src), fixed);
        }
        let o = run("foo = foo.concat(ary)\n");
        assert_eq!(
            o[0].message,
            "Redundant self assignment detected. Method `concat` modifies its receiver in place."
        );
        assert_eq!((o[0].begin, o[0].end), (4, 5));
    }

    #[test]
    fn variables_accepted() {
        for src in [
            "foo = bar.concat(ary)\n",
            "foo = concat(ary)\n",
            "@foo = foo.concat(ary)\n",
            "foo = foo.map(&:x)\n",
            "foo ||= foo.concat(x)\n",
            "foo = (foo.concat x)\n",
            "foo = foo.concat(x) rescue nil\n",
        ] {
            assert_eq!(offenses(src), vec![], "{src}");
        }
    }

    #[test]
    fn setters() {
        for (src, fixed) in [
            (
                "other.foo = other.foo.concat(ary)\n",
                "other.foo.concat(ary)\n",
            ),
            (
                "other&.foo = other&.foo&.concat(ary)\n",
                "other&.foo&.concat(ary)\n",
            ),
            ("foo[] = foo[].concat(x)\n", "foo[].concat(x)\n"),
            ("a().b = a.b().concat(1)\n", "a.b().concat(1)\n"),
            ("1.c = 0x1.c.push(1)\n", "0x1.c.push(1)\n"),
            ("\"a\".c = 'a'.c.push(1)\n", "'a'.c.push(1)\n"),
            ("A::B.c = A::B.c.push(1)\n", "A::B.c.push(1)\n"),
            ("x.y = x.y.map!(&:z)\n", "x.y.map!(&:z)\n"),
            (
                "foo([1]).bar = foo([0x1]).bar.concat(x)\n",
                "foo([0x1]).bar.concat(x)\n",
            ),
            (
                "foo({a: 1}).bar = foo({a: 0x1}).bar.concat(x)\n",
                "foo({a: 0x1}).bar.concat(x)\n",
            ),
            (
                "foo(\"a\").bar = foo('a').bar.concat(x)\n",
                "foo('a').bar.concat(x)\n",
            ),
            (
                "foo(1..2).bar = foo(1..0x2).bar.concat(x)\n",
                "foo(1..0x2).bar.concat(x)\n",
            ),
            (
                "foo(:\"a\").bar = foo(:a).bar.concat(x)\n",
                "foo(:a).bar.concat(x)\n",
            ),
            (
                "foo([1, [2]]).bar = foo([1, [0b10]]).bar.concat(x)\n",
                "foo([1, [0b10]]).bar.concat(x)\n",
            ),
            (
                "foo(1.0).bar = foo(1.00).bar.concat(x)\n",
                "foo(1.00).bar.concat(x)\n",
            ),
            (
                "foo(%w[a]).bar = foo([\"a\"]).bar.concat(x)\n",
                "foo([\"a\"]).bar.concat(x)\n",
            ),
            ("f(a: 1).b = f({a: 1}).b.push(1)\n", "f({a: 1}).b.push(1)\n"),
        ] {
            assert_eq!(offenses(src).len(), 1, "{src}");
            assert_eq!(corrected(src), fixed);
        }
    }

    #[test]
    fn setters_accepted() {
        for src in [
            "self.foo = foo.concat(ary)\n",
            "self.foo = foo&.concat(ary)\n",
            "self.foo = bar.concat(ary)\n",
            "foo[1] = foo[1].concat(x)\n",
            "foo.bar = foo.bar.map! { |x| x }\n",
            "foo.bar = foo.bar(&b).concat(x)\n",
            "foo.bar = foo.bar.concat(x), 2\n",
            "foo.bar = (foo.bar.concat x)\n",
            "::A.c = A.c.push(1)\n",
            "a&.b.c = a.b.c.push(1)\n",
            "foo.[]=(foo.[].concat(x))\n",
            "foo == foo.concat(x)\n",
            "(a).b = a.b.push(1)\n",
            "f(\"a\" \"b\").c = f(\"ab\").c.push(1)\n",
            "f(/a/).c = f(/a/i).c.push(1)\n",
            "f(-1).c = f(- 1).c.push(1)\n",
        ] {
            assert_eq!(offenses(src), vec![], "{src}");
        }
    }

    /// A setter called as a method has no `loc.operator`: upstream's
    /// `add_offense(nil)` raises at the setter.
    #[test]
    fn setter_called_as_method_raises() {
        for (src, at) in [
            (
                "foo.[]=(foo.[].concat(x))
",
                vec![0],
            ),
            (
                "foo&.[]=(foo.[].concat(x))
",
                vec![0],
            ),
            (
                "  foo.[]=(foo&.[].push(x))
",
                vec![2],
            ),
            (
                "a.b.[]=(a.b.[].concat(x)) { }
",
                vec![0],
            ),
            (
                "x = foo.[]=(foo.[].concat(x))
",
                vec![4],
            ),
            (
                "foo.[]=(foo.[].concat(x) { })
",
                vec![],
            ),
            (
                "foo.[]=(bar.[].concat(x))
",
                vec![],
            ),
            (
                "foo.[]=(foo.[].concat(x), 1)
",
                vec![],
            ),
        ] {
            let (offs, errors) = run_with_errors(src);
            assert_eq!(offs.len(), 0, "{src}");
            assert_eq!(errors, at, "{src}");
        }
    }

    /// Parses `a` and `b` and compares their roots as `engine` builds them.
    fn same_tree(a: &str, b: &str, engine: parser_eq::Engine) -> bool {
        let (ra, rb) = (
            ruby_prism::parse(a.as_bytes()),
            ruby_prism::parse(b.as_bytes()),
        );
        fn opts(src: &str, engine: parser_eq::Engine) -> parser_eq::Options<'_> {
            parser_eq::Options {
                source: src.as_bytes(),
                path: b"/x/t.rb",
                engine,
                forwarding: 0,
            }
        }
        let (oa, ob) = (opts(a, engine), opts(b, engine));
        parser_eq::lower(&oa, &ra.node()) == parser_eq::lower(&ob, &rb.node())
    }

    #[test]
    fn parser_eq_matches_upstream() {
        use parser_eq::Engine;
        // Upstream's `==` of the two ASTs under Ruby 2.7 (Parser gem), 3.3
        // and 3.4 (Prism's translation).
        let cases: &[(&str, &str, [bool; 3])] = &[
            ("[1]", "[0x1]", [true, true, true]),
            ("{a: 1}", "{a: 0x1}", [true, true, true]),
            ("\"a\"", "'a'", [true, true, true]),
            ("1..2", "1..0x2", [true, true, true]),
            (":\"a\"", ":a", [true, true, true]),
            ("[1, [2]]", "[1, [0b10]]", [true, true, true]),
            ("1.0", "1.00", [true, true, true]),
            ("%w[a]", "[\"a\"]", [true, true, true]),
            ("f(a: 1)", "f({a: 1})", [true, true, true]),
            ("f { }", "f do end", [true, true, true]),
            ("-> { }", "lambda { }", [true, true, true]),
            ("1i", "1.0i", [true, true, true]),
            ("1ri", "1i", [true, true, true]),
            ("1r", "1.0r", [true, true, true]),
            ("-0.0", "0.0", [true, true, true]),
            ("\"a\" \"b\"", "\"ab\"", [false, false, false]),
            ("\"a\\nb\"", "\"a\nb\"", [false, false, false]),
            ("'a\nb'", "\"a\n\" \"b\"", [true, true, true]),
            ("?a", "\"a\"", [true, true, true]),
            ("`a`", "%x(a)", [true, true, true]),
            ("/a/im", "/a/mi", [true, true, true]),
            ("/a/", "/a/i", [false, false, false]),
            ("a.b()", "a.b", [true, true, true]),
            ("a&.b", "a.b", [false, false, false]),
            ("(a)", "a", [false, false, false]),
            ("((a))", "(a)", [false, false, false]),
            ("\"#{a}\"", "\"#@a\"", [false, false, false]),
            ("\"#{@a}\"", "\"#@a\"", [false, false, false]),
            ("%i[a b]", "[:a, :b]", [true, true, true]),
            ("%I[a#{1}]", "[:\"a#{1}\"]", [true, true, true]),
            ("self.a", "a", [false, false, false]),
            ("__LINE__", "1", [true, true, true]),
            ("__ENCODING__", "Encoding::UTF_8", [true, true, true]),
            ("a.!", "!a", [true, true, true]),
            ("not a", "!a", [true, true, true]),
            ("a[1]", "a.[](1)", [true, true, true]),
            ("-1", "- 1", [true, false, false]),
            ("+1", "1", [true, true, true]),
            ("f(&b)", "f(&(b))", [false, false, false]),
            ("a::B", "a.B", [false, false, false]),
            ("A::B", "::A::B", [false, false, false]),
            ("{\"a\": 1}", "{a: 1}", [true, true, true]),
            ("{\"a\" => 1}", "{a: 1}", [false, false, false]),
            ("<<~E\n  a\nE", "\"a\\n\"", [true, true, true]),
            ("f(*a)", "f(*(a))", [false, false, false]),
            ("\"\"", "''", [true, true, true]),
            ("%()", "\"\"", [false, false, false]),
            ("1_000", "1000", [true, true, true]),
            ("0d10", "10", [true, true, true]),
            ("a if b", "if b then a end", [true, true, true]),
            ("a unless b", "if !b then a end", [false, false, false]),
            ("\"\u{e9}\"", "\"\u{e9}\"", [true, true, true]),
            ("\"\\x41\"", "\"A\"", [true, true, true]),
            (":\"#{}a\"", ":a", [false, false, false]),
            ("f { |x| x }", "f { _1 }", [false, false, false]),
            ("f { _1 }", "f { it }", [false, false, false]),
            ("x.y z", "x.y(z)", [true, true, true]),
            ("3/2r", "1.5r", [false, false, false]),
        ];
        let engines = [
            Engine::Whitequark(2.7),
            Engine::Translation { it_blocks: false },
            Engine::Translation { it_blocks: true },
        ];
        for (a, b, want) in cases {
            for (engine, want) in engines.iter().zip(want) {
                assert_eq!(
                    same_tree(a, b, *engine),
                    *want,
                    "{a:?} == {b:?} under {engine:?}"
                );
            }
        }
    }

    #[test]
    fn parser_eq_lowering() {
        use parser_eq::{Engine, Options};
        let lower = |src: &str, engine| {
            let r = ruby_prism::parse(src.as_bytes());
            let o = Options {
                source: src.as_bytes(),
                path: b"/x/t.rb",
                engine,
                forwarding: 0,
            };
            parser_eq::lower(&o, &r.node()).to_string()
        };
        let pr34 = Engine::Translation { it_blocks: true };
        let pr33 = Engine::Translation { it_blocks: false };
        let wq = Engine::Whitequark(2.7);
        for (src, engine, want) in [
            ("f { it }", pr34, "(itblock (send nil :f) :it (lvar :it))"),
            (
                "f { it }",
                pr33,
                "(block (send nil :f) (args) (send nil :it))",
            ),
            (
                "\"a\\x0ab\nc\"",
                pr33,
                "(dstr (str \"a\\x0A\") (str \"b\\x0A\"))",
            ),
            (
                "\"a\\x0ab\nc\"",
                wq,
                "(dstr (str \"a\\x0Ab\\x0A\") (str \"c\"))",
            ),
            (
                "/#{\"a\"}/ =~ b",
                wq,
                "(match_with_lvasgn (regexp (begin (str \"a\")) (regopt)) (send nil :b))",
            ),
            (
                "/#{\"a\"}/ =~ b",
                pr33,
                "(send (regexp (begin (str \"a\")) (regopt)) :=~ (send nil :b))",
            ),
            ("- 1.abs", wq, "(send (int -1) :abs)"),
            ("- 1.abs", pr33, "(send (send (int 1) :abs) :-@)"),
            (
                "if !(a..b); end",
                pr33,
                "(if (send (begin (iflipflop (send nil :a) (send nil :b))) :!) nil nil)",
            ),
            (
                "def f(*); a, * = 1; g(*); end",
                pr33,
                "(def :f (args (restarg)) (begin (masgn (mlhs (lvasgn :a) (forwarded_restarg)) (int 1)) (send nil :g (forwarded_restarg))))",
            ),
            (
                "def f(*); a, * = 1; g(*); end",
                wq,
                "(def :f (args (restarg)) (begin (masgn (mlhs (lvasgn :a) (splat)) (int 1)) (send nil :g (forwarded_restarg))))",
            ),
            (
                "((a; b))",
                pr33,
                "(begin (begin (send nil :a) (send nil :b)))",
            ),
            (
                "begin; a; rescue; else; c; end",
                pr33,
                "(kwbegin (rescue (send nil :a) (resbody nil nil nil) (send nil :c)))",
            ),
            ("__FILE__", pr33, "(str \"/x/t.rb\")"),
            ("1ri", pr33, "(complex c(r(1/1)))"),
            (
                "12345678901234567890123",
                pr33,
                "(int 12345678901234567890123)",
            ),
        ] {
            assert_eq!(lower(src, engine), want, "{src:?}");
        }
    }

    /// Prints the lowering of each snippet in `$PARSER_EQ_SNIPPETS`
    /// (separated by `----` lines) as `index<TAB>mode<TAB>tree`, to diff
    /// against upstream's ASTs.
    #[test]
    #[ignore]
    fn dump_parser_eq_snippets() {
        use parser_eq::{Engine, Options};
        let Ok(path) = std::env::var("PARSER_EQ_SNIPPETS") else {
            return;
        };
        let text = std::fs::read(path).unwrap();
        let mut snippets: Vec<Vec<u8>> = vec![];
        let mut cur = vec![];
        for line in text.split_inclusive(|&b| b == b'\n') {
            if line == b"----\n" {
                snippets.push(std::mem::take(&mut cur));
            } else {
                cur.extend_from_slice(line);
            }
        }
        snippets.push(cur);
        for (i, mut code) in snippets.into_iter().enumerate() {
            if code.last() == Some(&b'\n') {
                code.pop();
            }
            let result = ruby_prism::parse(&code);
            let modes = [
                ("wq27", Engine::Whitequark(2.7)),
                ("pr33", Engine::Translation { it_blocks: false }),
                ("pr34", Engine::Translation { it_blocks: true }),
            ];
            for (label, engine) in modes {
                let o = Options {
                    source: &code,
                    path: b"/x/t.rb",
                    engine,
                    forwarding: 0,
                };
                let tree = parser_eq::lower(&o, &result.node()).to_string();
                println!("{i}\t{label}\t{tree}");
            }
        }
    }
}
