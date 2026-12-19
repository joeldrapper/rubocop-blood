//! `Style/TrivialAccessors`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `def`/`defs` that is not the
//! whole file's AST, is not inside a `module` or an `instance_eval` block
//! before it is inside a `class`/`sclass`, and (with `IgnoreClassMethods`)
//! has no receiver. A trivial reader is a def without arguments whose body
//! is one `ivar`; a trivial writer has exactly one `arg` and a body
//! `(ivasgn _ (lvar _))`. The offense is at the `def` keyword; the
//! correction replaces the whole def with `attr_<kind> :name` (or a
//! `class << self` block for `def self.x`), unless the def's parent is a
//! `send`.
//!
//! Parser-vs-Prism mapping:
//!
//! * Parser's root is the def itself when the file holds one statement:
//!   Prism's `ProgramNode` whose statements are exactly that `DefNode`.
//! * A Parser block wraps its send, so a def in the receiver or arguments
//!   of `x.instance_eval(...) { }` has the block as an ancestor: the frame
//!   is opened at the `CallNode` that owns a `BlockNode`.
//! * A def's parent is a `send` when it is the receiver or a direct
//!   argument of a `CallNode` without `&.` (index calls included, since
//!   RuboCop's builder does not emit `index`), or the receiver/index
//!   arguments of the `Call*Write`, `Index*Write`, `CallTarget` and
//!   `IndexTarget` nodes, which Parser builds around a `send`.
//! * `def (self).x` keeps its parentheses in Prism (`ParenthesesNode`);
//!   Parser's definee is the bare `self`.
//! * The body is Prism's `StatementsNode` of one statement (a `BeginNode`
//!   for an implicit `rescue`/`ensure`, which is never trivial).
//! * `AllowedMethods` is `allowed_methods.map(&:to_sym)`: string and symbol
//!   entries both count; any other entry makes upstream raise
//!   `NoMethodError` on the first candidate def, so `configure` returns
//!   `Err` and the bridge reproduces it.

use crate::config::value::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode, DefNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode, Node,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/TrivialAccessors";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrivialAccessors),
    notes: "0 diffs (offenses + -a/-A): spec corpus (7 configs), 5 repos default+src, all options flipped together (ExactNameMatch/AllowPredicates/AllowDSLWriters false, IgnoreClassMethods both, AllowedMethods custom/empty) on repos + edge file (CRLF, multibyte, endless, def (self), send-parent, instance_eval/numblock/itblock, module), Ruby 2.7/3.4, parser_prism",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrivialAccessors;

#[derive(Debug, Clone)]
pub struct Config {
    pub exact_name_match: bool,
    pub allow_predicates: bool,
    pub allow_dsl_writers: bool,
    pub ignore_class_methods: bool,
    /// `allowed_methods.map(&:to_sym) + [:initialize]`.
    pub allowed: Vec<Vec<u8>>,
}

impl Default for Config {
    fn default() -> Self {
        let allowed = [
            "to_ary",
            "to_a",
            "to_c",
            "to_enum",
            "to_h",
            "to_hash",
            "to_i",
            "to_int",
            "to_io",
            "to_open",
            "to_path",
            "to_proc",
            "to_r",
            "to_regexp",
            "to_str",
            "to_s",
            "to_sym",
            "initialize",
        ];
        Config {
            exact_name_match: true,
            allow_predicates: true,
            allow_dsl_writers: true,
            ignore_class_methods: false,
            allowed: allowed.iter().map(|s| s.as_bytes().to_vec()).collect(),
        }
    }
}

impl super::NativeCop for TrivialAccessors {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |key: &str| cop_config.get(key).is_some_and(Value::truthy);
        let array = |key: &str| cop_config.get(key).map(Value::to_array).unwrap_or_default();
        // `AllowedMethods#allowed_methods`.
        let mut deprecated = array("IgnoredMethods");
        deprecated.extend(array("ExcludedMethods"));
        let mut values = array("AllowedMethods");
        if !deprecated.iter().any(|v| matches!(v, Value::Regexp(_))) {
            values.extend(deprecated);
        }
        let mut allowed = Vec::with_capacity(values.len() + 1);
        for v in values {
            match v {
                Value::Str(s) | Value::Sym(s) => allowed.push(s.into_bytes()),
                other => {
                    return Err(format!(
                        "allowed method {} has no `to_sym` (upstream raises)",
                        other.inspect()
                    ));
                }
            }
        }
        allowed.push(b"initialize".to_vec());
        Ok(Box::new(Config {
            exact_name_match: truthy("ExactNameMatch"),
            allow_predicates: truthy("AllowPredicates"),
            allow_dsl_writers: truthy("AllowDSLWriters"),
            ignore_class_methods: truthy("IgnoreClassMethods"),
            allowed,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source.line_index(), file.nodes(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    idx: &crate::source::LineIndex,
    nodes: &super::nodes::NodeIndex<'_>,
    cfg: &Config,
) -> Vec<Offense> {
    let root = nodes.node(nodes.root());
    let mut v = Checker {
        cfg,
        idx,
        top_level: None,
        send_parent: HashSet::new(),
        scope: false,
        offenses: vec![],
    };
    // `top_level_node?`: the file is the def alone.
    if let Some(program) = root.as_program_node() {
        let body = program.statements().body();
        if body.len() == 1
            && let Some(d) = body.iter().next().and_then(|n| n.as_def_node())
        {
            v.top_level = Some(d.location().start() as usize);
        }
    }
    v.walk(nodes);
    v.offenses
}

struct Checker<'c> {
    cfg: &'c Config,
    idx: &'c crate::source::LineIndex,
    /// Start of the def that is the whole AST.
    top_level: Option<usize>,
    /// Starts of defs whose Parser parent is a `send`.
    send_parent: HashSet<usize>,
    /// `in_module_or_instance_eval?` for the def being checked: the answer
    /// of the innermost enclosing `class`, `sclass`, `module` or
    /// `instance_eval` block (false outside them).
    scope: bool,
    offenses: Vec<Offense>,
}

/// `in_module_or_instance_eval?`'s answer for a scope node: `class` and
/// `sclass` say no, `module` and an `instance_eval` call with a literal
/// block (which wraps the whole send in Parser) say yes; other nodes are
/// not scopes.
fn scope_answer(node: &Node<'_>) -> Option<bool> {
    if node.as_class_node().is_some() || node.as_singleton_class_node().is_some() {
        return Some(false);
    }
    if node.as_module_node().is_some() {
        return Some(true);
    }
    let call = node.as_call_node()?;
    (call.block().is_some_and(|b| b.as_block_node().is_some())
        && call.name().as_slice() == b"instance_eval")
        .then_some(true)
}

/// A trivial def's shape: the instance variable it reads or writes.
enum Shape<'pr> {
    Reader(&'pr [u8]),
    Writer(&'pr [u8]),
}

fn mark_send_child(set: &mut HashSet<usize>, node: Option<Node<'_>>) {
    if let Some(d) = node.and_then(|n| n.as_def_node()) {
        set.insert(d.location().start() as usize);
    }
}

impl Checker<'_> {
    fn mark_arguments(&mut self, args: Option<ruby_prism::ArgumentsNode<'_>>) {
        if let Some(args) = args {
            for a in args.arguments().iter() {
                mark_send_child(&mut self.send_parent, Some(a));
            }
        }
    }

    fn on_def(&mut self, node: &DefNode<'_>) {
        let start = node.location().start() as usize;
        if self.top_level == Some(start) {
            return;
        }
        if self.scope {
            return;
        }
        if self.cfg.ignore_class_methods && node.receiver().is_some() {
            return;
        }
        let Some(shape) = shape(node) else { return };
        let name = node.name().as_slice();
        let kind = match shape {
            Shape::Reader(ivar) if self.trivial_reader(name, ivar) => "reader",
            Shape::Writer(ivar) if self.trivial_writer(name, ivar) => "writer",
            _ => return,
        };
        let edits = if self.send_parent.contains(&start) {
            vec![]
        } else {
            self.autocorrect(node, name, &shape)
        };
        let kw = node.def_keyword_loc();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use `attr_{kind}` to define trivial {kind} methods."),
            begin: kw.start() as usize,
            end: kw.end() as usize,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }

    /// `allowed_method_name?`.
    fn allowed_method_name(&self, name: &[u8], ivar: &[u8]) -> bool {
        self.cfg.allowed.iter().any(|m| m == name)
            || (self.cfg.exact_name_match && !names_match(name, ivar))
    }

    /// `trivial_reader?` for a def that looks like one.
    fn trivial_reader(&self, name: &[u8], ivar: &[u8]) -> bool {
        !self.allowed_method_name(name, ivar)
            && !(self.cfg.allow_predicates && name.ends_with(b"?"))
    }

    /// `trivial_writer?` for a def that looks like one.
    fn trivial_writer(&self, name: &[u8], ivar: &[u8]) -> bool {
        !self.allowed_method_name(name, ivar) && !(self.cfg.allow_dsl_writers && dsl_writer(name))
    }

    /// `autocorrect`: the edits of `autocorrect_instance`/`autocorrect_class`.
    fn autocorrect(&self, node: &DefNode<'_>, name: &[u8], shape: &Shape<'_>) -> Vec<Edit> {
        let class = match node.receiver() {
            None => false,
            Some(r) if is_self(&r) => true,
            Some(_) => return vec![],
        };
        // `trivial_accessor_kind`.
        let (kind, ivar) = match *shape {
            Shape::Writer(ivar) if self.trivial_writer(name, ivar) && !dsl_writer(name) => {
                ("writer", ivar)
            }
            Shape::Reader(ivar) if self.trivial_reader(name, ivar) => ("reader", ivar),
            _ => return vec![],
        };
        if !names_match(name, ivar) || name.ends_with(b"?") {
            return vec![];
        }
        let attr_name = name.strip_suffix(b"=").unwrap_or(name);
        let mut accessor = format!("attr_{kind} :").into_bytes();
        accessor.extend_from_slice(attr_name);
        let replacement = if class {
            let (_, col) = self.idx.line_col(node.location().start() as usize);
            let indent = " ".repeat(col);
            let mut r = format!("class << self\n{indent}  ").into_bytes();
            r.extend_from_slice(&accessor);
            r.extend_from_slice(format!("\n{indent}end").as_bytes());
            r
        } else {
            accessor
        };
        let loc = node.location();
        vec![Edit {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            replacement,
            replacement_json: None,
        }]
    }
}

/// `looks_like_trivial_reader?` / `looks_like_trivial_writer?`.
fn shape<'pr>(node: &DefNode<'pr>) -> Option<Shape<'pr>> {
    let body = node.body()?.as_statements_node()?.body();
    if body.len() != 1 {
        return None;
    }
    let stmt = body.iter().next()?;
    match node.parameters() {
        None => stmt
            .as_instance_variable_read_node()
            .map(|iv| Shape::Reader(iv.name().as_slice())),
        Some(p) => {
            if p.optionals().iter().next().is_some()
                || p.rest().is_some()
                || p.posts().iter().next().is_some()
                || p.keywords().iter().next().is_some()
                || p.keyword_rest().is_some()
                || p.block().is_some()
            {
                return None;
            }
            let requireds = p.requireds();
            if requireds.is_empty() {
                // Parser's `args` is empty too.
                return stmt
                    .as_instance_variable_read_node()
                    .map(|iv| Shape::Reader(iv.name().as_slice()));
            }
            if requireds.len() != 1
                || requireds
                    .iter()
                    .next()?
                    .as_required_parameter_node()
                    .is_none()
            {
                return None;
            }
            let w = stmt.as_instance_variable_write_node()?;
            w.value().as_local_variable_read_node()?;
            Some(Shape::Writer(w.name().as_slice()))
        }
    }
}

/// `names_match?`: the method name without a trailing `=`/`?` is the
/// instance variable's name without `@`.
fn names_match(name: &[u8], ivar: &[u8]) -> bool {
    let stripped = match name.last() {
        Some(b'=' | b'?') => &name[..name.len() - 1],
        _ => name,
    };
    stripped == ivar.strip_prefix(b"@").unwrap_or(ivar)
}

/// `dsl_writer?`: not `assignment_method?`.
fn dsl_writer(name: &[u8]) -> bool {
    const COMPARISON: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];
    COMPARISON.contains(&name) || !name.ends_with(b"=")
}

/// The definee is `self` (Parser drops `def (self).x`'s parentheses).
fn is_self(node: &Node<'_>) -> bool {
    if node.as_self_node().is_some() {
        return true;
    }
    let Some(p) = node.as_parentheses_node() else {
        return false;
    };
    match p.body() {
        Some(b) => match b.as_statements_node() {
            Some(s) => {
                let body = s.body();
                body.len() == 1 && body.iter().next().is_some_and(|n| is_self(&n))
            }
            None => is_self(&b),
        },
        None => false,
    }
}

impl Checker<'_> {
    /// Runs the old visitor's checks over the shared walk, in its order.
    fn walk(&mut self, nodes: &super::nodes::NodeIndex<'_>) {
        use super::nodes::Kind;
        for id in nodes.ids_of_any(&[
            Kind::DefNode,
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallTargetNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            let node = nodes.node(id);
            match nodes.kind(id) {
                Kind::DefNode => {
                    self.scope = nodes
                        .ancestors(id)
                        .find_map(|a| scope_answer(nodes.node(a)))
                        .unwrap_or(false);
                    self.at_def(&node.as_def_node().unwrap())
                }
                Kind::CallNode => self.at_call(&node.as_call_node().unwrap()),
                Kind::CallOperatorWriteNode => {
                    self.at_call_operator_write(&node.as_call_operator_write_node().unwrap())
                }
                Kind::CallOrWriteNode => {
                    self.at_call_or_write(&node.as_call_or_write_node().unwrap())
                }
                Kind::CallAndWriteNode => {
                    self.at_call_and_write(&node.as_call_and_write_node().unwrap())
                }
                Kind::CallTargetNode => self.at_call_target(&node.as_call_target_node().unwrap()),
                Kind::IndexOperatorWriteNode => {
                    self.at_index_operator_write(&node.as_index_operator_write_node().unwrap())
                }
                Kind::IndexOrWriteNode => {
                    self.at_index_or_write(&node.as_index_or_write_node().unwrap())
                }
                Kind::IndexAndWriteNode => {
                    self.at_index_and_write(&node.as_index_and_write_node().unwrap())
                }
                Kind::IndexTargetNode => {
                    self.at_index_target(&node.as_index_target_node().unwrap())
                }
                _ => unreachable!(),
            }
        }
    }

    fn at_def(&mut self, node: &DefNode<'_>) {
        self.on_def(node);
    }

    fn at_call(&mut self, node: &CallNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
            self.mark_arguments(node.arguments());
        }
    }

    fn at_call_operator_write(&mut self, node: &CallOperatorWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
        }
    }

    fn at_call_or_write(&mut self, node: &CallOrWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
        }
    }

    fn at_call_and_write(&mut self, node: &CallAndWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
        }
    }

    fn at_call_target(&mut self, node: &CallTargetNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, Some(node.receiver()));
        }
    }

    fn at_index_operator_write(&mut self, node: &IndexOperatorWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
            self.mark_arguments(node.arguments());
        }
    }

    fn at_index_or_write(&mut self, node: &IndexOrWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
            self.mark_arguments(node.arguments());
        }
    }

    fn at_index_and_write(&mut self, node: &IndexAndWriteNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, node.receiver());
            self.mark_arguments(node.arguments());
        }
    }

    fn at_index_target(&mut self, node: &IndexTargetNode<'_>) {
        if !node.is_safe_navigation() {
            mark_send_child(&mut self.send_parent, Some(node.receiver()));
            self.mark_arguments(node.arguments());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, cfg: &Config) -> Vec<(usize, usize, String, Vec<String>)> {
        let result = ruby_prism::parse(src.as_bytes());
        let idx = crate::source::LineIndex::new(src.as_bytes());
        let mut out: Vec<_> = check(
            &idx,
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            cfg,
        )
        .into_iter()
        .map(|o| {
            let edits = o
                .edits
                .iter()
                .map(|e| String::from_utf8(e.replacement.clone()).unwrap())
                .collect();
            (o.begin, o.end, o.message, edits)
        })
        .collect();
        out.sort();
        out
    }

    #[test]
    fn reader_and_writer() {
        let src = "class A\n  def foo\n    @foo\n  end\n  def bar=(v)\n    @bar = v\n  end\nend\n";
        let got = run(src, &Config::default());
        assert_eq!(got.len(), 2);
        assert_eq!(
            got[0].2,
            "Use `attr_reader` to define trivial reader methods."
        );
        assert_eq!(got[0].3, vec!["attr_reader :foo"]);
        assert_eq!(
            got[1].2,
            "Use `attr_writer` to define trivial writer methods."
        );
        assert_eq!(got[1].3, vec!["attr_writer :bar"]);
    }

    #[test]
    fn class_method_correction_indents() {
        let src = "class A\n  def self.foo\n    @foo\n  end\nend\n";
        let got = run(src, &Config::default());
        assert_eq!(
            got[0].3,
            vec!["class << self\n    attr_reader :foo\n  end".to_string()]
        );
    }

    #[test]
    fn skips_top_level_module_and_instance_eval() {
        assert!(run("def foo\n  @foo\nend\n", &Config::default()).is_empty());
        assert!(
            run(
                "module M\n  def foo\n    @foo\n  end\nend\n",
                &Config::default()
            )
            .is_empty()
        );
        assert!(
            run(
                "x.instance_eval do\n  def foo\n    @foo\n  end\nend\n",
                &Config::default()
            )
            .is_empty()
        );
        assert_eq!(
            run(
                "module M\n  class C\n    def foo\n      @foo\n    end\n  end\nend\n",
                &Config::default()
            )
            .len(),
            1
        );
    }

    #[test]
    fn send_parent_is_not_corrected() {
        let got = run(
            "class A\n  private def foo\n    @foo\n  end\nend\n",
            &Config::default(),
        );
        assert_eq!(got.len(), 1);
        assert!(got[0].3.is_empty());
    }
}
