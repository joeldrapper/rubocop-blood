//! `Style/MethodCallWithoutArgsParentheses`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) collects every parenthesized call without
//! arguments that passes its filters and then keeps only those whose
//! correction (removing `()`) is verified by reparsing
//! (`ReparsedEquivalence`, ported here as [`reparsed_equivalence`]).
//!
//! Parser node shapes this relies on:
//!
//! * The cop sees `send`/`csend` nodes: Prism `CallNode`s other than index
//!   calls (`a[]` is an `index` node; its closing is `]` anyway). A
//!   block-pass (`foo(&b)`) is an argument in Parser, Prism's `block`.
//! * A call with a literal block is the `send_node` of a `block` node: that
//!   block is the call's parent, and an ancestor of the call's receiver and
//!   arguments (in Prism it is the call's child). The same holds for `super`
//!   and `zsuper`, and `-> {}` is a `block` around a `lambda`.
//! * `numblock`/`itblock` are Prism blocks with `NumberedParametersNode` /
//!   `ItParametersNode` parameters; a block's `args` have a source range
//!   exactly when Prism has a `BlockParametersNode` (`||`, `()` or params).
//! * Assignment ancestors (`lvasgn`... `masgn`, `op_asgn`, `or_asgn`,
//!   `and_asgn`) are Prism's `*WriteNode`s. Their `loc.name` is the
//!   variable's name (the last segment of a constant path). `Call*Write` and
//!   `Index*Write` have a call-type lhs and are skipped. In a `masgn`,
//!   `CallTargetNode`/`IndexTargetNode` are `send`s (rejected); an anonymous
//!   splat reached before a match makes upstream's `on_send` raise
//!   `NoMethodError` (`splat.name`): the call gets no offense and we report
//!   the same cop error at it.
//! * `processed_source.contains_comment?` is line based: any comment
//!   starting on a line of the `()` range.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, MultiTargetNode, MultiWriteNode, Node, NodeList, Visit};

pub const COP_NAME: &str = "Style/MethodCallWithoutArgsParentheses";

const MSG: &str = "Do not use parentheses for method calls with no arguments.";

pub const COP: super::Cop = super::Cop {
    native: Some(&MethodCallWithoutArgsParentheses),
    status: super::Status::Ported,
    notes: "0 diffs incl. edits: spec corpus (87), 9 real-world runs (264), scratch configs (AllowedMethods/AllowedPatterns/IgnoredMethods, Safe/AutoCorrect, Ruby 2.7/3.3/3.4, CRLF, Latin-1, binary, Shift_JIS, >64KiB); ReparsedEquivalence emulated by reparsing with Prism and comparing trees; an anonymous splat in a masgn crashes upstream: same cop error",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MethodCallWithoutArgsParentheses;

enum Pattern {
    Owned(onig::Regex),
    Shared(std::sync::Arc<crate::config::value::Regexp>),
}

impl Pattern {
    fn is_match(&self, text: &str) -> bool {
        match self {
            Pattern::Owned(re) => re.find(text).is_some(),
            Pattern::Shared(re) => re.is_match(text),
        }
    }
}

struct Configured {
    allowed_methods: Vec<String>,
    patterns: Vec<Pattern>,
    safe: bool,
    parser: reparsed_equivalence::Parser,
}

impl super::NativeCop for MethodCallWithoutArgsParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // `Array(cop_config.fetch(key, []))`.
        let arr = |k: &str| cop_config.get(k).map(Value::to_array).unwrap_or_default();
        let mut deprecated = arr("IgnoredMethods");
        deprecated.extend(arr("ExcludedMethods"));
        let deprecated_regexp = deprecated.iter().any(|v| matches!(v, Value::Regexp(_)));
        // AllowedMethods#allowed_methods; `include?(name.to_s)` only ever
        // matches strings.
        let mut methods = arr("AllowedMethods");
        if !deprecated_regexp {
            methods.extend(deprecated.iter().cloned());
        }
        let allowed_methods = methods
            .iter()
            .filter_map(|v| v.as_str().map(str::to_string))
            .collect();
        // AllowedPattern#allowed_patterns, then `Regexp.new(pattern)`, which
        // raises for anything but a string or regexp (left to upstream).
        let mut pats = arr("AllowedPatterns");
        pats.extend(arr("IgnoredPatterns"));
        if deprecated_regexp {
            pats.extend(deprecated);
        }
        let mut patterns = vec![];
        for p in pats {
            patterns.push(match p {
                Value::Str(s) => Pattern::Owned(
                    crate::config::regex::compile(&s, 0)
                        .map_err(|e| format!("invalid AllowedPatterns entry {s}: {e}"))?,
                ),
                Value::Regexp(r) => {
                    if r.compiled().is_none() {
                        return Err(format!("invalid regexp {}", r.source));
                    }
                    Pattern::Shared(r)
                }
                v => return Err(format!("unsupported AllowedPatterns entry {}", v.inspect())),
            });
        }
        // `Offense#correction_safe` is `safe_autocorrect?`.
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            allowed_methods,
            patterns,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            parser: reparsed_equivalence::Parser::for_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let mut comment_lines = std::collections::HashSet::new();
        for c in file.parse.comments() {
            comment_lines.insert(index.line_of(c.location().start() as usize));
        }
        let mut finder = Finder {
            cfg: self,
            index,
            comment_lines: &comment_lines,
            stack: vec![],
            items: vec![],
            errors: vec![],
        };
        finder.visit(&file.parse.node());
        for at in finder.errors {
            let (line, column) = index.line_col(at);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `name' for an instance of RuboCop::AST::Node".into(),
            });
        }
        let items = finder.items;
        if items.is_empty() {
            return vec![];
        }
        let verified = reparsed_equivalence::verified_by_reparse(file.source, self.parser, &items);
        verified
            .into_iter()
            .map(|it| {
                let mut o = super::util::offense(
                    COP_NAME,
                    Severity::Convention,
                    MSG.to_string(),
                    it.begin,
                    it.end,
                    Some(vec![Edit {
                        begin: it.begin,
                        end: it.end,
                        replacement: vec![],
                        replacement_json: None,
                    }]),
                );
                o.correction_safe = self.safe;
                o
            })
            .collect()
    }
}

/// Walks the file in Parser's `on_send` order, collecting the candidates
/// (`@pending_ranges`).
struct Finder<'a, 'pr> {
    cfg: &'a Configured,
    index: &'a crate::source::LineIndex,
    comment_lines: &'a std::collections::HashSet<usize>,
    /// The Prism ancestors of the node being visited, itself included.
    stack: Vec<Node<'pr>>,
    items: Vec<reparsed_equivalence::Item>,
    /// Byte starts of the calls whose `on_send` raises upstream.
    errors: Vec<usize>,
}

/// What `same_name_assignment?` does for a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Hit {
    No,
    Yes,
    /// `variable_in_mass_assignment?` reaches an anonymous splat, whose
    /// `name` raises `NoMethodError`.
    Raise,
}

fn same_loc(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start()
        && la.end() == lb.end()
        && std::mem::discriminant(a) == std::mem::discriminant(b)
}

/// The literal block of a call-like node (`send`/`super`/`zsuper` wrapped
/// in a Parser `block`).
fn literal_block<'pr>(node: &Node<'pr>) -> Option<ruby_prism::BlockNode<'pr>> {
    if let Some(c) = node.as_call_node() {
        return c.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = node.as_super_node() {
        return s.block().and_then(|b| b.as_block_node());
    }
    if let Some(s) = node.as_forwarding_super_node() {
        return s.block();
    }
    None
}

impl<'pr> Finder<'_, 'pr> {
    fn check(&mut self, call: &CallNode<'pr>) {
        // `!node.arguments? && node.parenthesized?`
        let (Some(open), Some(close)) = (call.opening_loc(), call.closing_loc()) else {
            return;
        };
        if close.as_slice() != b")" || call.arguments().is_some() {
            return;
        }
        let own_block = call.block();
        if own_block
            .as_ref()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let has_literal_block = own_block.is_some();
        let name = call.name().as_slice();
        // ineligible_node?
        if name.first().is_some_and(u8::is_ascii_uppercase) {
            return;
        }
        if name == b"call" && call.message_loc().is_none() {
            return;
        }
        if name == b"!" && call.message_loc().is_some_and(|m| m.as_slice() == b"not") {
            return;
        }
        // default_argument?: the Parser parent is an `optarg` (with a literal
        // block, the parent is the `block`).
        let n = self.stack.len();
        if !has_literal_block && n >= 2 && self.stack[n - 2].as_optional_parameter_node().is_some()
        {
            return;
        }
        let name_s = String::from_utf8_lossy(name);
        if self.cfg.allowed_methods.iter().any(|m| *m == name_s)
            || self.cfg.patterns.iter().any(|p| p.is_match(&name_s))
        {
            return;
        }
        if call.receiver().is_none() {
            match self.same_name_assignment(name) {
                Hit::No => {}
                Hit::Yes => return,
                Hit::Raise => {
                    // `node.loc.line`/`column` of the (receiverless) call.
                    self.errors.push(call.location().start() as usize);
                    return;
                }
            }
        }
        if name == b"it" && !has_literal_block && self.parenthesized_it_method_in_block(call) {
            return;
        }
        // register_offense
        let begin = open.start() as usize;
        let end = close.end() as usize;
        let (l0, l1) = (self.index.line_of(begin), self.index.line_of(end));
        if (l0..=l1).any(|l| self.comment_lines.contains(&l)) {
            return;
        }
        let scope = self.reparse_scope(begin, end);
        self.items
            .push(reparsed_equivalence::Item { begin, end, scope });
    }

    /// `same_name_assignment?` for a receiverless call.
    fn same_name_assignment(&self, name: &[u8]) -> Hit {
        let n = self.stack.len();
        for anc in self.stack[..n - 1].iter().rev() {
            if let Some(m) = anc.as_multi_write_node() {
                match masgn_matches(&m, name) {
                    Hit::No => continue,
                    hit => return hit,
                }
            }
            if let Some(var) = asgn_name(anc)
                && var == name
            {
                return Hit::Yes;
            }
        }
        Hit::No
    }

    /// `parenthesized_it_method_in_block?` for a receiverless `it()` without
    /// a literal block of its own.
    fn parenthesized_it_method_in_block(&self, call: &CallNode<'pr>) -> bool {
        if call.receiver().is_some() {
            return false;
        }
        let n = self.stack.len();
        // The nearest Parser `any_block` ancestor.
        let mut params: Option<Option<Node<'pr>>> = None;
        for i in (0..n - 1).rev() {
            let anc = &self.stack[i];
            if let Some(b) = anc.as_block_node() {
                params = Some(b.parameters());
                break;
            }
            if let Some(l) = anc.as_lambda_node() {
                params = Some(l.parameters());
                break;
            }
            if let Some(b) = literal_block(anc)
                && !same_loc(&b.as_node(), &self.stack[i + 1])
            {
                params = Some(b.parameters());
                break;
            }
        }
        let Some(params) = params else {
            return false;
        };
        // `block_type? && !arguments.empty_and_without_delimiters?`
        if params.is_some_and(|p| p.as_block_parameters_node().is_some()) {
            return false;
        }
        true
    }

    /// `reparse_scope`: the innermost `def`/`defs`/`class`/`module`/`sclass`
    /// met descending from the root through the nodes containing the range.
    fn reparse_scope(&self, begin: usize, end: usize) -> Option<(usize, usize)> {
        let mut scope = None;
        for anc in &self.stack {
            let l = anc.location();
            if (l.start() as usize) > begin || (l.end() as usize) < end {
                break;
            }
            if anc.as_def_node().is_some()
                || anc.as_class_node().is_some()
                || anc.as_module_node().is_some()
                || anc.as_singleton_class_node().is_some()
            {
                scope = Some((l.start() as usize, l.end() as usize));
            }
        }
        scope
    }
}

/// `loc.name.source` of a non-`masgn` assignment node, `None` for anything
/// else (and for the shorthand assignments to a call, which upstream
/// skips).
fn asgn_name<'pr>(node: &Node<'pr>) -> Option<&'pr [u8]> {
    macro_rules! named {
        ($($as:ident),*) => {
            $(if let Some(x) = node.$as() { return Some(x.name().as_slice()); })*
        };
    }
    named!(
        as_local_variable_write_node,
        as_local_variable_operator_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_instance_variable_write_node,
        as_instance_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_class_variable_write_node,
        as_class_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_global_variable_write_node,
        as_global_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_constant_write_node,
        as_constant_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node
    );
    macro_rules! path {
        ($($as:ident),*) => {
            $(if let Some(x) = node.$as() { return x.target().name().map(|n| n.as_slice()); })*
        };
    }
    path!(
        as_constant_path_write_node,
        as_constant_path_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node
    );
    None
}

/// `variable_in_mass_assignment?`: walks `masgn.assignments` (flattened,
/// `send`s rejected) in order (`any?` stops at the first match); an
/// anonymous splat reached first raises upstream.
fn masgn_matches(m: &MultiWriteNode<'_>, name: &[u8]) -> Hit {
    targets_match(m.lefts(), m.rest(), m.rights(), name)
}

fn targets_match(
    lefts: NodeList<'_>,
    rest: Option<Node<'_>>,
    rights: NodeList<'_>,
    name: &[u8],
) -> Hit {
    let mut all: Vec<Node<'_>> = lefts.iter().collect();
    all.extend(rest);
    all.extend(rights.iter());
    for t in all {
        match target_matches(&t, name) {
            Hit::No => {}
            hit => return hit,
        }
    }
    Hit::No
}

fn target_matches(t: &Node<'_>, name: &[u8]) -> Hit {
    if let Some(mt) = t.as_multi_target_node() {
        return multi_target_matches(&mt, name);
    }
    if let Some(s) = t.as_splat_node() {
        return match s.expression() {
            // `node.child_nodes.first || node`: the splat itself, whose
            // `name` raises.
            None => Hit::Raise,
            Some(e) => target_matches(&e, name),
        };
    }
    if t.as_implicit_rest_node().is_some()
        || t.as_call_target_node().is_some()
        || t.as_index_target_node().is_some()
    {
        return Hit::No;
    }
    let n = if let Some(x) = t.as_local_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_instance_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_class_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_global_variable_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_constant_target_node() {
        Some(x.name().as_slice())
    } else if let Some(x) = t.as_constant_path_target_node() {
        x.name().map(|n| n.as_slice())
    } else {
        None
    };
    if n == Some(name) { Hit::Yes } else { Hit::No }
}

fn multi_target_matches(m: &MultiTargetNode<'_>, name: &[u8]) -> Hit {
    targets_match(m.lefts(), m.rest(), m.rights(), name)
}

impl<'pr> Visit<'pr> for Finder<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// `ReparsedEquivalence`: verifies that corrections (here: removals) leave
/// the AST unchanged, by reparsing. Only `verified_by_reparse` with the
/// default hooks (no `normalize_reparsed_ast`/`preprocess_reparsed_source`)
/// and removal corrections is ported so far.
///
/// Upstream compares Parser ASTs (`==`: types and children, no locations).
/// This port reparses with Prism (with the target Ruby's syntax version, so
/// that `it` resolves as upstream's parser would) and compares the trees
/// node by node: kind, shape, and each node's own source text (what its
/// children and comments do not cover: names, operators, keywords, literal
/// text), with a call's parentheses left out (Parser does not record them)
/// and `__LINE__` standing for its line number (Parser's `int`). The
/// removed `()` only ever belong to the call's own text, so identical trees
/// compare equal, and a reparse that Parser would see differently (a call
/// becoming a local variable, a following operator becoming an argument)
/// does not.
///
/// Everything is compared on the source as Parser's buffer holds it
/// (UTF-8, LF line endings). Upstream quirks reproduced:
///
/// * The corrected scope fragment is cut from the corrected source with a
///   length delta against `raw_source`, which still has its CRLFs, so in a
///   CRLF file every fragment loses that many trailing characters (and
///   fails to verify).
/// * The whole corrected file is the buffer's UTF-8 text, still carrying
///   the file's encoding magic comment, so Parser decodes it a second time:
///   non-ASCII text in a non-UTF-8 file no longer compares equal.
/// * With `parser_whitequark`, an identifier starting with a non-ASCII
///   capital is a method name (Prism: a constant), so a `ConstantReadNode`
///   so named compares as a call.
pub mod reparsed_equivalence {
    use crate::source::SourceFile;
    use ruby_prism::{Node, Visit};
    use std::collections::HashMap;
    use std::hash::{DefaultHasher, Hash, Hasher};

    /// `MAX_VERIFICATION_FRAGMENT_SIZE`.
    pub const MAX_VERIFICATION_FRAGMENT_SIZE: usize = 64 * 1024;

    /// A correction to verify: removing the raw byte range `begin..end`,
    /// inside `scope` (the raw byte range of its `reparse_scope` node; `None`
    /// for the whole file).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Item {
        pub begin: usize,
        pub end: usize,
        pub scope: Option<(usize, usize)>,
    }

    /// How upstream parses: the syntax version and engine.
    #[derive(Debug, Clone, Copy)]
    pub struct Parser {
        pub version: ruby_prism::Version,
        pub whitequark: bool,
    }

    impl Parser {
        /// For a configuration (`Config#target_ruby_version`,
        /// `Config#parser_engine`).
        pub fn for_config(config: &crate::config::Config) -> Parser {
            let target = config.target_ruby_version();
            let version = if target < 3.4 {
                ruby_prism::Version::CRuby3_3
            } else if target < 3.5 {
                ruby_prism::Version::CRuby3_4
            } else if target < 4.1 {
                ruby_prism::Version::CRuby4_0
            } else {
                ruby_prism::Version::CRuby4_1
            };
            Parser {
                version,
                whitequark: config.parser_engine() == "parser_whitequark",
            }
        }
    }

    /// `verified_by_reparse(items)` (`oversized: :report`), for removals.
    pub fn verified_by_reparse(source: &SourceFile, parser: Parser, items: &[Item]) -> Vec<Item> {
        let mut v = Verifier::new(source, parser);
        v.precompute(items);
        // scope_groups, in first-seen order.
        let mut order: Vec<Option<(usize, usize)>> = vec![];
        let mut groups: HashMap<Option<(usize, usize)>, Vec<Item>> = HashMap::new();
        for it in items {
            groups
                .entry(it.scope)
                .or_insert_with(|| {
                    order.push(it.scope);
                    vec![]
                })
                .push(*it);
        }
        let mut out = vec![];
        for scope in order {
            let group = &groups[&scope];
            if v.too_large(scope) {
                out.extend_from_slice(group);
            } else {
                out.extend(v.verified_subset(scope, group));
            }
        }
        out
    }

    struct Verifier<'a> {
        source: &'a SourceFile,
        parser: Parser,
        /// `Buffer#source` (UTF-8, LF) and the raw offset of each byte.
        buffer: Vec<u8>,
        map: Option<Vec<u32>>,
        /// CRLFs in the raw source (`raw_source.length - buffer.length`).
        crlf: usize,
        originals: HashMap<Option<(usize, usize)>, Option<Vec<u64>>>,
    }

    impl<'a> Verifier<'a> {
        fn new(source: &'a SourceFile, parser: Parser) -> Verifier<'a> {
            let (buffer, map) = match source.buffer_source() {
                Some((b, m)) => (b, Some(m)),
                None => (source.raw.clone(), None),
            };
            let crlf = source.raw.windows(2).filter(|w| w == b"\r\n").count();
            Verifier {
                source,
                parser,
                buffer,
                map,
                crlf,
                originals: HashMap::new(),
            }
        }

        /// The in-context trees of the scopes that need them, from one parse.
        fn precompute(&mut self, items: &[Item]) {
            let mut wanted = HashMap::new();
            for it in items {
                if let Some((b, e)) = it.scope {
                    let (bb, be) = (self.pos(b), self.pos(e));
                    if !self.buffer[bb..be].windows(8).any(|w| w == b"__LINE__") {
                        wanted.insert((bb, be), (b, e));
                    }
                }
            }
            if wanted.is_empty() {
                return;
            }
            let opts = options(self.parser, self.binary());
            let parse = ruby_prism::parse_with_options(&self.buffer, &opts);
            let mut finder = ScopeFinder {
                buffer: &self.buffer,
                comments: comment_ranges(&parse),
                whitequark: self.parser.whitequark,
                wanted: &wanted,
                found: HashMap::new(),
            };
            finder.visit(&parse.node());
            let found = finder.found;
            for (bufr, rawr) in &wanted {
                self.originals.insert(Some(*rawr), found.get(bufr).cloned());
            }
        }

        fn binary(&self) -> bool {
            self.source.encoding().is_binary()
        }

        /// The buffer offset of a raw offset.
        fn pos(&self, raw: usize) -> usize {
            match &self.map {
                None => raw,
                Some(m) => m.partition_point(|&r| (r as usize) < raw),
            }
        }

        fn too_large(&self, scope: Option<(usize, usize)>) -> bool {
            let idx = self.source.line_index();
            let size = match scope {
                Some((b, e)) => idx.char_len(b, e),
                None => idx.char_len(0, self.source.raw.len()) + self.crlf,
            };
            size > MAX_VERIFICATION_FRAGMENT_SIZE
        }

        fn verified_subset(&mut self, scope: Option<(usize, usize)>, group: &[Item]) -> Vec<Item> {
            if self.corrections_verify(scope, group) {
                return group.to_vec();
            }
            if group.len() == 1 {
                return vec![];
            }
            let half = group.len() / 2;
            let mut out = self.verified_subset(scope, &group[..half]);
            out.extend(self.verified_subset(scope, &group[half..]));
            out
        }

        fn corrections_verify(&mut self, scope: Option<(usize, usize)>, items: &[Item]) -> bool {
            let mut ranges: Vec<(usize, usize)> = items
                .iter()
                .map(|i| (self.pos(i.begin), self.pos(i.end)))
                .collect();
            ranges.sort_unstable();
            if ranges.windows(2).any(|w| w[1].0 < w[0].1) {
                return false; // Parser::ClobberingError
            }
            let (from, to) = match scope {
                Some((b, e)) => (self.pos(b), self.pos(e)),
                None => (0, self.buffer.len()),
            };
            let mut corrected = Vec::with_capacity(to - from);
            let mut cursor = from;
            for &(b, e) in &ranges {
                corrected.extend_from_slice(&self.buffer[cursor..b]);
                cursor = e;
            }
            corrected.extend_from_slice(&self.buffer[cursor..to]);
            if scope.is_some() {
                // corrected_scope_fragment: `scope.end_pos + delta`, where the
                // delta also counts the raw source's CRs.
                let mut len = corrected.len();
                for _ in 0..self.crlf {
                    if len == 0 {
                        break;
                    }
                    len -= 1;
                    while len > 0 && (corrected[len] & 0xC0) == 0x80 {
                        len -= 1;
                    }
                }
                corrected.truncate(len);
            } else if self.source.encoding() != crate::source::encodings::Encoding::UTF_8 {
                // The magic comment makes Parser decode the UTF-8 text again.
                let again = SourceFile::from_bytes(self.source.path.clone(), corrected);
                if again.encoding_error().is_some() {
                    return false;
                }
                corrected = match again.buffer_source() {
                    Some((b, _)) => b,
                    None => again.raw,
                };
            }
            let Some(original) = self.original(scope) else {
                return false;
            };
            let magic = scope.is_none() && self.binary();
            signature(&corrected, self.parser, scope.is_some(), magic)
                .is_some_and(|sig| sig == original)
        }

        /// `normalized_original`: the original side's tree, cached.
        fn original(&mut self, scope: Option<(usize, usize)>) -> Option<Vec<u64>> {
            if let Some(o) = self.originals.get(&scope) {
                return o.clone();
            }
            let sig = match scope {
                None => signature(&self.buffer, self.parser, false, self.binary()),
                Some((b, e)) => {
                    let (bb, be) = (self.pos(b), self.pos(e));
                    // Only reached with `__LINE__` (see `precompute`): reparsed
                    // standalone, so fragment lines cancel out.
                    signature(&self.buffer[bb..be], self.parser, true, false)
                }
            };
            self.originals.insert(scope, sig.clone());
            sig
        }
    }

    /// Parses as UTF-8 (the buffer's text, a fragment without the magic
    /// comment), or with `magic` as the encoding magic comment says (a binary
    /// file's buffer holds its raw bytes).
    fn options(parser: Parser, magic: bool) -> ruby_prism::ParseOptions {
        let opts = ruby_prism::Options::default().version(parser.version);
        if magic {
            opts.build()
        } else {
            opts.encoding("UTF-8").encoding_locked(true).build()
        }
    }

    fn comment_ranges(parse: &ruby_prism::ParseResult<'_>) -> Vec<(usize, usize)> {
        let mut v: Vec<(usize, usize)> = parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        v.sort_unstable();
        v
    }

    /// The tree of `text` (`None` unless it parses without errors): the
    /// whole program, or with `single` its only top-level node (Parser's
    /// root; several statements make a `begin`, which never equals a scope
    /// node).
    pub(super) fn signature(
        text: &[u8],
        parser: Parser,
        single: bool,
        magic: bool,
    ) -> Option<Vec<u64>> {
        let opts = options(parser, magic);
        let parse = ruby_prism::parse_with_options(text, &opts);
        if parse.errors().next().is_some() {
            return None;
        }
        let root = parse.node();
        let mut sig = Sig::new(text, comment_ranges(&parse), parser.whitequark);
        if single {
            let program = root.as_program_node()?;
            let body: Vec<Node<'_>> = program.statements().body().iter().collect();
            if body.len() != 1 {
                return None;
            }
            sig.visit(&body[0]);
        } else {
            sig.visit(&root);
        }
        Some(sig.out)
    }

    /// Collects the trees of the scope nodes at the wanted buffer ranges
    /// inside the whole buffer's parse (upstream's already parsed nodes).
    struct ScopeFinder<'a> {
        buffer: &'a [u8],
        comments: Vec<(usize, usize)>,
        whitequark: bool,
        wanted: &'a HashMap<(usize, usize), (usize, usize)>,
        found: HashMap<(usize, usize), Vec<u64>>,
    }

    impl<'pr> Visit<'pr> for ScopeFinder<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            let l = node.location();
            let r = (l.start() as usize, l.end() as usize);
            if self.wanted.contains_key(&r)
                && !self.found.contains_key(&r)
                && (node.as_def_node().is_some()
                    || node.as_class_node().is_some()
                    || node.as_module_node().is_some()
                    || node.as_singleton_class_node().is_some())
            {
                let mut sig = Sig::new(self.buffer, self.comments.clone(), self.whitequark);
                sig.visit(&node);
                self.found.insert(r, sig.out);
            }
        }
    }

    struct Frame {
        start: usize,
        end: usize,
        idx: usize,
        kind: u64,
        line: Option<i32>,
        covered: Vec<(usize, usize)>,
    }

    /// Pre-order node hashes: depth, kind, own text.
    struct Sig<'a> {
        src: &'a [u8],
        /// Sorted comment ranges, left out of every node's own text.
        comments: Vec<(usize, usize)>,
        whitequark: bool,
        frames: Vec<Frame>,
        out: Vec<u64>,
    }

    /// The kind of a `send` (Prism `CallNode`).
    const CALL_KIND: u64 = 1;

    impl<'a> Sig<'a> {
        fn new(src: &'a [u8], comments: Vec<(usize, usize)>, whitequark: bool) -> Sig<'a> {
            Sig {
                src,
                comments,
                whitequark,
                frames: vec![],
                out: vec![],
            }
        }

        fn enter(&mut self, node: Node<'_>) {
            let loc = node.location();
            let mut covered = vec![];
            let kind = if let Some(c) = node.as_call_node() {
                if let (Some(o), Some(cl)) = (c.opening_loc(), c.closing_loc())
                    && o.as_slice() == b"("
                {
                    covered.push((o.start() as usize, cl.end() as usize));
                }
                CALL_KIND
            } else if self.whitequark
                && node
                    .as_constant_read_node()
                    .is_some_and(|c| c.name().as_slice().first().is_some_and(|&b| b >= 0x80))
            {
                CALL_KIND
            } else {
                let mut h = DefaultHasher::new();
                std::mem::discriminant(&node).hash(&mut h);
                h.finish() | 2
            };
            let line = node.as_source_line_node().map(|_| loc.start_line());
            self.frames.push(Frame {
                start: loc.start() as usize,
                end: loc.end() as usize,
                idx: self.out.len(),
                kind,
                line,
                covered,
            });
            self.out.push(0);
        }

        /// Hashes `src[a..b]` without the comments in it.
        fn hash_text(&self, h: &mut DefaultHasher, a: usize, b: usize) {
            let mut cursor = a;
            let mut i = self.comments.partition_point(|c| c.1 <= a);
            while i < self.comments.len() && self.comments[i].0 < b {
                let (cs, ce) = self.comments[i];
                if cs > cursor {
                    h.write(&self.src[cursor..cs]);
                }
                cursor = cursor.max(ce.min(b));
                i += 1;
            }
            if cursor < b {
                h.write(&self.src[cursor..b]);
            }
        }

        fn leave(&mut self) {
            let Some(mut f) = self.frames.pop() else {
                return;
            };
            let mut h = DefaultHasher::new();
            (self.frames.len(), f.kind, f.line).hash(&mut h);
            f.covered.sort_unstable();
            let mut cursor = f.start;
            for &(s, e) in &f.covered {
                let s = s.clamp(f.start, f.end);
                let e = e.clamp(f.start, f.end);
                if s > cursor {
                    self.hash_text(&mut h, cursor, s);
                }
                cursor = cursor.max(e);
            }
            if cursor < f.end {
                self.hash_text(&mut h, cursor, f.end);
            }
            self.out[f.idx] = h.finish();
            if let Some(parent) = self.frames.last_mut() {
                parent.covered.push((f.start, f.end));
                parent.covered.extend(
                    f.covered
                        .into_iter()
                        .filter(|&(s, e)| s < f.start || e > f.end),
                );
            }
        }
    }

    impl<'pr> Visit<'pr> for Sig<'_> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }

        fn visit_branch_node_leave(&mut self) {
            self.leave();
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }

        fn visit_leaf_node_leave(&mut self) {
            self.leave();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::reparsed_equivalence::{Parser, signature};

    const P34: Parser = Parser {
        version: ruby_prism::Version::CRuby3_4,
        whitequark: false,
    };

    fn same(a: &str, b: &str) -> bool {
        let (x, y) = (
            signature(a.as_bytes(), P34, false, false),
            signature(b.as_bytes(), P34, false, false),
        );
        x.is_some() && x == y
    }

    #[test]
    fn signatures_ignore_call_parentheses() {
        assert!(same("top.test()\n", "top.test\n"));
        assert!(same("foo(  ) {}\n", "foo {}\n"));
        assert!(same("obj.do(\n) do\nend\n", "obj.do do\nend\n"));
        assert!(same(
            "x = <<~X\n  #{foo()}\nX\ny\n",
            "x = <<~X\n  #{foo}\nX\ny\n"
        ));
        assert!(same("a # c1\nb\n", "a # c2\nb\n"));
    }

    #[test]
    fn signatures_see_reparse_changes() {
        assert!(!same("foo = 1\nfoo()\n", "foo = 1\nfoo\n"));
        assert!(!same("p test() -1\n", "p test -1\n"));
        assert!(!same("p test() [1]\n", "p test [1]\n"));
        assert!(!same("foo(\n)\nx = __LINE__\n", "foo\nx = __LINE__\n"));
        assert!(!same(
            "foo { bar { |y| it() } }\n",
            "foo { bar { |y| it } }\n"
        ));
        assert!(!same("a = 1\n", "a = 2\n"));
        assert!(!same("a.b\n", "a&.b\n"));
    }

    /// (candidate starts, raising call starts) for `src`.
    fn candidates(src: &str) -> (Vec<usize>, Vec<usize>) {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let index = crate::source::LineIndex::new(src.as_bytes());
        let cfg = super::Configured {
            allowed_methods: vec![],
            patterns: vec![],
            safe: true,
            parser: P34,
        };
        let comment_lines = std::collections::HashSet::new();
        let mut f = super::Finder {
            cfg: &cfg,
            index: &index,
            comment_lines: &comment_lines,
            stack: vec![],
            items: vec![],
            errors: vec![],
        };
        ruby_prism::Visit::visit(&mut f, &result.node());
        (f.items.iter().map(|i| i.begin).collect(), f.errors)
    }

    /// `variable_in_mass_assignment?` raises on an anonymous splat it
    /// reaches before a match (`any?` stops at the first one).
    #[test]
    fn anonymous_splat_in_masgn_raises() {
        for (src, items, errors) in [
            ("a, * = b()\n", vec![], vec![7]),
            ("b, * = b()\n", vec![], vec![]),
            ("*, b = b()\n", vec![], vec![7]),
            ("x, (y, *) = b()\n", vec![], vec![12]),
            ("(a, *), c = c()\n", vec![], vec![12]),
            ("a, (*) = b()\n", vec![], vec![9]),
            ("a[0], * = b()\n", vec![], vec![10]),
            ("A::B, * = b()\n", vec![], vec![10]),
            ("a, * = [b(), c()]\n", vec![], vec![8, 13]),
            ("b = (a, * = b())\n", vec![], vec![12]),
            ("a, * = (b = b())\n", vec![], vec![]),
            ("a, * = x.b()\n", vec![10], vec![]),
            ("a, * = Foo()\n", vec![], vec![]),
            ("a, *b = c()\n", vec![9], vec![]),
            ("a, = b()\n", vec![6], vec![]),
        ] {
            assert_eq!(candidates(src), (items, errors), "{src}");
        }
    }
}
