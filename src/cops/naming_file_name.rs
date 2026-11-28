//! `Naming/FileName`, on the file's path and Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works in `on_new_investigation`: it skips files
//! in `AllCops: Exclude` (`Config#file_to_exclude?`) and camel-case files an
//! `AllCops: Include` pattern with a capital letter names, or `.gemspec`s
//! (`Config#allowed_camel_case_file?`), then checks the basename against
//! `Regex` or `SNAKE_CASE` (after dropping a leading `.`, the last
//! extension and turning the first `+` into `_`). A bad name is a global
//! offense unless `IgnoreExecutableScripts` holds and the first line starts
//! with `#!`. A good name, with `ExpectMatchingDefinition`, needs a matching
//! definition (with `CheckDefinitionPathHierarchy`, the namespace from the
//! path below the innermost `CheckDefinitionPathHierarchyRoots` entry; then
//! the basename alone).
//!
//! The definition search is `on_node(%i[class module casgn], ast)`: a
//! pre-order walk over every node. Parser shapes and their Prism forms:
//!
//! - `(class (const ns name) ...)` / `(module ...)`: `ClassNode` /
//!   `ModuleNode` whose `constant_path` is a `ConstantReadNode` (ns nil) or
//!   a `ConstantPathNode` (ns its parent, or `cbase` without one).
//! - `casgn` with a value: `ConstantWriteNode` (ns nil) and
//!   `ConstantPathWriteNode`. The valueless `casgn`s of `||=`, `&&=`, `+=`,
//!   multiple assignment and `rescue => Foo` never define anything (their
//!   Prism forms are other nodes and are not visited as definitions).
//!   A `casgn` defines `ns::name` when its value is `(send (const {nil?
//!   cbase} {:Class :Module :Struct}) :new ...)` (not `&.`; a `&blk` is an
//!   argument, so still a `send`) or a `block` (not `numblock`/`itblock`) on
//!   one: a Prism `CallNode` whose `block` is absent, a `BlockArgumentNode`,
//!   or a `BlockNode` without numbered (Ruby 2.7+) or `it` (Ruby 3.4+)
//!   parameters. Only `Class`/`Module` ones count as an ancestor's
//!   `defined_module`.
//! - Ancestors (`each_ancestor(:class, :module, :sclass, :casgn)`): a stack
//!   pushed on entering those nodes (`SingletonClassNode` is `sclass`).
//! - A namespace is walked as `namespace, name = *namespace`: `const` gives
//!   (parent, name); `send` (a `CallNode`) gives (receiver, method name), a
//!   `block` (a `CallNode` with a `BlockNode`) gives (its send, args); a
//!   `(begin ...)` (`ParenthesesNode`), arrays, hashes, ranges, `and`/`or`,
//!   `defined?`, splats and interpolations give their first child;
//!   `self`/`nil`/`true`/`false` end the walk; variables, symbols, strings,
//!   numbers and regexps make the next step raise `NoMethodError` on the
//!   child value, which is reproduced as a cop error. Other expressions end
//!   the walk (an approximation; upstream would destructure them further).
//!
//! Upstream bugs kept: the expected namespace array is shared by every
//! candidate, so a candidate whose name matches but whose nesting does not
//! still pops elements for later candidates; the `+` substitution runs
//! after the extension is removed.

use crate::config::value::Regexp;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Naming/FileName";

pub const COP: super::Cop = super::Cop {
    native: Some(&FileName),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, corpus (own and default config), ExpectMatchingDefinition, \
            CheckDefinitionPathHierarchy(+Roots, empty Roots), Regex (string and regexp), \
            IgnoreExecutableScripts, AllowedAcronyms, AllCops/cop Include/Exclude; \
            NoMethodError on odd namespaces reproduced",
};

static SNAKE_CASE: crate::config::regex::Lazy =
    crate::config::regex::Lazy::new(r"^[\d[[:lower:]]_.?!]+$");
static LAST_EXTENSION: crate::config::regex::Lazy = crate::config::regex::Lazy::new(r"\.[^.]+$");

pub struct FileName;

struct Cfg {
    ignore_executable_scripts: bool,
    expect_matching_definition: bool,
    check_definition_path_hierarchy: bool,
    roots: Vec<String>,
    /// `Regex`, compiled, and as `format('%s')` prints it.
    regex: Option<(Regexp, String)>,
    acronyms: Vec<String>,
    numblock: bool,
    itblock: bool,
    /// Whether the filesystem encoding (the locale's) is UTF-8. Otherwise
    /// paths are US-ASCII strings: non-ASCII bytes are no `[[:lower:]]`,
    /// `capitalize` leaves them alone, and a non-ASCII name from the path
    /// never equals a (UTF-8) constant name.
    utf8: bool,
}

impl super::NativeCop for FileName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        let roots = match cop_config.get("CheckDefinitionPathHierarchyRoots") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => vec![],
            Some(Value::Array(a)) => a
                .iter()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect(),
            Some(other) => {
                return Err(format!(
                    "CheckDefinitionPathHierarchyRoots: {}",
                    other.inspect()
                ))
            }
        };
        let acronyms = match cop_config.get("AllowedAcronyms") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => vec![],
            Some(Value::Array(a)) => a
                .iter()
                .map(|v| match v {
                    Value::Str(s) => Ok(s.clone()),
                    other => Err(format!("AllowedAcronyms: {}", other.inspect())),
                })
                .collect::<Result<_, _>>()?,
            Some(other) => return Err(format!("AllowedAcronyms: {}", other.inspect())),
        };
        let regex = match cop_config.get("Regex") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => None,
            Some(Value::Str(s)) => {
                let re = Regexp::new(s.clone(), 0);
                if re.compiled().is_none() {
                    return Err(format!("Regex: invalid regexp {s}"));
                }
                Some((re, s.clone()))
            }
            Some(v @ Value::Regexp(r)) => {
                // `Regexp#to_s` folds a source that is one `(?...)` group
                // and escapes `/` and unprintable characters.
                if r.source.starts_with("(?")
                    || r.source.contains('/')
                    || r.source.chars().any(|c| !(' '..='~').contains(&c))
                {
                    return Err(format!("Regex: {}", v.inspect()));
                }
                let re = Regexp::new(r.source.clone(), r.options);
                if re.compiled().is_none() {
                    return Err(format!("Regex: invalid regexp {}", v.inspect()));
                }
                Some((re, v.to_s()))
            }
            Some(other) => return Err(format!("Regex: {}", other.inspect())),
        };
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            ignore_executable_scripts: truthy("IgnoreExecutableScripts"),
            expect_matching_definition: truthy("ExpectMatchingDefinition"),
            check_definition_path_hierarchy: truthy("CheckDefinitionPathHierarchy"),
            roots,
            regex,
            acronyms,
            numblock: ruby >= 2.7,
            itblock: ruby >= 3.4,
            utf8: matches!(
                crate::source::encodings::Encoding::find("filesystem"),
                Ok(Some(e)) if e.name == "UTF-8"
            ),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if file.config.file_to_exclude(file.path) || file.config.allowed_camel_case_file(file.path)
        {
            return vec![];
        }
        let path = file.path.to_string_lossy();
        let basename = path.rsplit('/').next().unwrap_or("");
        let msg = if self.filename_good(basename) {
            match self.naming_checks(file, &path, basename) {
                Ok(msg) => msg,
                Err(class) => {
                    file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: None,
                        column: None,
                        class: "NoMethodError".into(),
                        message: format!(
                            "undefined method `cbase_type?' for an instance of {class}"
                        ),
                    });
                    None
                }
            }
        } else if self.ignore_executable_scripts && file.source.raw.starts_with(b"#!") {
            None
        } else {
            Some(match &self.regex {
                Some((_, shown)) => format!("`{basename}` should match `{shown}`."),
                None => {
                    format!("The name of this source file (`{basename}`) should use snake_case.")
                }
            })
        };
        match msg {
            Some(message) => vec![Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message,
                global: true,
                ..Default::default()
            }],
            None => vec![],
        }
    }
}

impl Cfg {
    fn filename_good(&self, basename: &str) -> bool {
        let mut name = basename.strip_prefix('.').unwrap_or(basename).to_string();
        if let Some((b, e)) = LAST_EXTENSION.get().find(&name) {
            name.replace_range(b..e, "");
        }
        let name = name.replacen('+', "_", 1);
        match &self.regex {
            Some((re, _)) => re.is_match(&name),
            None => (self.utf8 || name.is_ascii()) && SNAKE_CASE.is_match(&name),
        }
    }

    /// `perform_class_and_module_naming_checks`; `Err` is upstream's
    /// `NoMethodError` (the class of the value `cbase_type?` was sent to).
    fn naming_checks(
        &self,
        file: &super::FileContext<'_>,
        path: &str,
        basename: &str,
    ) -> Result<Option<String>, &'static str> {
        if !self.expect_matching_definition {
            return Ok(None);
        }
        let message = |p: &str| {
            format!(
                "`{basename}` should define a class or module called `{}`.",
                self.to_namespace(p).join("::")
            )
        };
        Ok(
            if self.check_definition_path_hierarchy && !self.find(file, self.to_namespace(path))? {
                Some(message(path))
            } else if !self.find(file, self.to_namespace(basename))? {
                Some(message(basename))
            } else {
                None
            },
        )
    }

    /// `find_class_or_module`.
    fn find(
        &self,
        file: &super::FileContext<'_>,
        mut namespace: Vec<String>,
    ) -> Result<bool, &'static str> {
        let name = namespace.pop();
        let mut s = Search {
            cfg: self,
            name,
            expected: namespace,
            ancestors: vec![],
            found: false,
            error: None,
        };
        s.visit(&file.parse.node());
        match s.error {
            Some(class) => Err(class),
            None => Ok(s.found),
        }
    }

    fn to_namespace(&self, path: &str) -> Vec<String> {
        let components: Vec<&str> = path.split('/').filter(|c| !c.is_empty()).collect();
        let start = components
            .iter()
            .rposition(|c| self.roots.iter().any(|r| r == c))
            .map(|i| i + 1);
        match start {
            None => vec![to_module_name(
                components.last().copied().unwrap_or(""),
                self.utf8,
            )],
            Some(i) => components[i..]
                .iter()
                .map(|c| to_module_name(c, self.utf8))
                .collect(),
        }
    }

    fn match_acronym(&self, expected: Option<&str>, name: &str) -> bool {
        let name = self.acronyms.iter().fold(name.to_string(), |acc, a| {
            acc.replace(a.as_str(), &capitalize(a, true))
        });
        self.name_eq(Some(expected.unwrap_or("")), &name)
    }

    /// `expected == name` for a name from the path and a constant name.
    fn name_eq(&self, expected: Option<&str>, name: &str) -> bool {
        expected.is_some_and(|e| (self.utf8 || e.is_ascii()) && e == name)
    }

    fn plain_block(&self, call: &CallNode<'_>) -> bool {
        match call.block() {
            None => true,
            Some(b) => match b.as_block_node() {
                None => true,
                Some(block) => match super::util::block_kind(&block) {
                    super::util::BlockKind::Block => true,
                    super::util::BlockKind::Numblock => !self.numblock,
                    super::util::BlockKind::Itblock => !self.itblock,
                },
            },
        }
    }

    /// What a `casgn` value defines: `Some(true)` for `Class`/`Module.new`
    /// (`defined_module`), `Some(false)` for `Struct.new`.
    fn constructor(&self, value: &Node<'_>) -> Option<bool> {
        let call = value.as_call_node()?;
        if call.is_safe_navigation() || call.name().as_slice() != b"new" || !self.plain_block(&call)
        {
            return None;
        }
        let recv = call.receiver()?;
        if super::util::is_global_const(&recv, &[b"Class", b"Module"]) {
            Some(true)
        } else if super::util::is_global_const(&recv, &[b"Struct"]) {
            Some(false)
        } else {
            None
        }
    }
}

/// `to_module_name`.
fn to_module_name(basename: &str, unicode: bool) -> String {
    let stem = match basename.find('.') {
        Some(i) => {
            let rest = &basename[i..];
            let cut = rest.find('\n').unwrap_or(rest.len());
            format!("{}{}", &basename[..i], &rest[cut..])
        }
        None => basename.to_string(),
    };
    let mut words: Vec<&str> = stem.split('_').collect();
    while words.last() == Some(&"") {
        words.pop();
    }
    words.iter().map(|w| capitalize(w, unicode)).collect()
}

/// `String#capitalize`: the first character titlecased, the rest
/// downcased (full case mapping, no context-dependent rules; ASCII only
/// unless `unicode`).
fn capitalize(s: &str, unicode: bool) -> String {
    if !unicode {
        let mut out = s.to_ascii_lowercase();
        if let Some(first) = out.get_mut(..1) {
            first.make_ascii_uppercase();
        }
        return out;
    }
    let mut chars = s.chars();
    let mut out = String::with_capacity(s.len());
    if let Some(c) = chars.next() {
        match c {
            'ß' => out.push_str("Ss"),
            '\u{01C4}'..='\u{01C6}' => out.push('\u{01C5}'),
            '\u{01C7}'..='\u{01C9}' => out.push('\u{01C8}'),
            '\u{01CA}'..='\u{01CC}' => out.push('\u{01CB}'),
            '\u{01F1}'..='\u{01F3}' => out.push('\u{01F2}'),
            '\u{FB00}' => out.push_str("Ff"),
            '\u{FB01}' => out.push_str("Fi"),
            '\u{FB02}' => out.push_str("Fl"),
            '\u{FB03}' => out.push_str("Ffi"),
            '\u{FB04}' => out.push_str("Ffl"),
            '\u{FB05}' | '\u{FB06}' => out.push_str("St"),
            '\u{0587}' => out.push_str("\u{0535}\u{0582}"),
            c => out.extend(c.to_uppercase()),
        }
    }
    for c in chars {
        out.extend(c.to_lowercase());
    }
    out
}

/// A namespace as `partial_matcher!` walks it: the names it meets, in
/// order (`None` for a child that is not a symbol), and the class of the
/// value it then sends `cbase_type?` to, if that raises.
#[derive(Default)]
struct Chain {
    names: Vec<Option<String>>,
    error: Option<&'static str>,
}

fn name_of(id: ruby_prism::ConstantId<'_>) -> String {
    String::from_utf8_lossy(id.as_slice()).into_owned()
}

/// The chain of a Parser namespace child (`None` is `nil`).
fn chain(ns: Option<Node<'_>>) -> Chain {
    let mut c = Chain::default();
    let mut cur = ns;
    while let Some(n) = cur.take() {
        if let Some(r) = n.as_constant_read_node() {
            c.names.push(Some(name_of(r.name())));
        } else if let Some(p) = n.as_constant_path_node() {
            c.names.push(p.name().map(name_of));
            // No parent: `cbase`, which ends the walk.
            cur = p.parent();
        } else if let Some(call) = n.as_call_node() {
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                // `(block send args body)`: the args node is no name.
                c.names.push(None);
            }
            c.names.push(Some(name_of(call.name())));
            cur = call.receiver();
        } else {
            match first_child(&n) {
                First::Node(next) => cur = next,
                First::Raises(class) => c.error = Some(class),
            }
        }
    }
    c
}

/// What `namespace, _ = *node` makes of a Parser node other than a
/// `const` or `send`: its first child, a node or `nil` (the second child,
/// the next "name", is a node or `nil` here, never a symbol, so it matches
/// nothing), or a plain value whose `cbase_type?` raises (its class).
enum First<'pr> {
    Node(Option<Node<'pr>>),
    Raises(&'static str),
}

fn first_child<'pr>(n: &Node<'pr>) -> First<'pr> {
    use First::{Node as N, Raises};
    fn first_part<'pr>(mut parts: impl Iterator<Item = Node<'pr>>) -> First<'pr> {
        First::Node(parts.next())
    }
    if let Some(p) = n.as_parentheses_node() {
        // `(begin a b)`.
        return N(p.body().and_then(|b| match b.as_statements_node() {
            Some(s) => s.body().iter().next(),
            None => Some(b),
        }));
    }
    if let Some(e) = n.as_embedded_statements_node() {
        // `"#{a}"`'s `(begin a)`.
        return N(e.statements().and_then(|s| s.body().iter().next()));
    }
    if let Some(e) = n.as_embedded_variable_node() {
        return N(Some(e.variable()));
    }
    // `(lvar :a)`, `(ivar :@a)`, `(sym :a)`, `(back_ref :$&)`, ...
    if n.as_local_variable_read_node().is_some()
        || n.as_instance_variable_read_node().is_some()
        || n.as_global_variable_read_node().is_some()
        || n.as_class_variable_read_node().is_some()
        || n.as_back_reference_read_node().is_some()
        || n.as_symbol_node().is_some()
    {
        return Raises("Symbol");
    }
    if n.as_string_node().is_some() || n.as_source_file_node().is_some() {
        return Raises("String");
    }
    if n.as_integer_node().is_some()
        || n.as_numbered_reference_read_node().is_some()
        || n.as_source_line_node().is_some()
    {
        return Raises("Integer");
    }
    if n.as_float_node().is_some() {
        return Raises("Float");
    }
    if n.as_rational_node().is_some() {
        return Raises("Rational");
    }
    if n.as_imaginary_node().is_some() {
        return Raises("Complex");
    }
    if let Some(a) = n.as_array_node() {
        return first_part(a.elements().iter());
    }
    if let Some(h) = n.as_hash_node() {
        return first_part(h.elements().iter());
    }
    if let Some(a) = n.as_assoc_node() {
        return N(Some(a.key()));
    }
    if let Some(s) = n.as_splat_node() {
        return N(s.expression());
    }
    if let Some(s) = n.as_assoc_splat_node() {
        return N(s.value());
    }
    if let Some(r) = n.as_range_node() {
        return N(r.left());
    }
    if let Some(a) = n.as_and_node() {
        return N(Some(a.left()));
    }
    if let Some(o) = n.as_or_node() {
        return N(Some(o.left()));
    }
    if let Some(d) = n.as_defined_node() {
        return N(Some(d.value()));
    }
    if let Some(s) = n.as_interpolated_string_node() {
        return first_part(s.parts().iter());
    }
    if let Some(s) = n.as_interpolated_symbol_node() {
        return first_part(s.parts().iter());
    }
    if let Some(s) = n.as_interpolated_x_string_node() {
        return first_part(s.parts().iter());
    }
    if let Some(s) = n.as_interpolated_regular_expression_node() {
        return first_part(s.parts().iter());
    }
    if let Some(x) = n.as_x_string_node() {
        // `(xstr (str ...))`, or `(xstr)` when empty.
        return if x.unescaped().is_empty() {
            N(None)
        } else {
            Raises("String")
        };
    }
    if let Some(r) = n.as_regular_expression_node() {
        // `(regexp (str ...) (regopt ...))`: the `str` unless empty, then
        // the `regopt`, whose first option is a symbol.
        let closing = r.closing_loc();
        return if !r.unescaped().is_empty() || closing.as_slice().len() > 1 {
            Raises(if r.unescaped().is_empty() {
                "Symbol"
            } else {
                "String"
            })
        } else {
            N(None)
        };
    }
    // `self`, `nil`, `true`, `false`, `(hash)` and the rest: no symbol
    // or value comes first, or (an approximation for odd expressions)
    // the walk is taken to end.
    N(None)
}

/// A definition's `(const ns name)`.
struct Def {
    name: String,
    ns: Chain,
}

enum Ancestor {
    Sclass,
    /// A `class`, `module` or `casgn`, with its `defined_module`.
    Module(Option<Def>),
}

struct Search<'c> {
    cfg: &'c Cfg,
    name: Option<String>,
    expected: Vec<String>,
    ancestors: Vec<Ancestor>,
    found: bool,
    error: Option<&'static str>,
}

impl Search<'_> {
    fn done(&self) -> bool {
        self.found || self.error.is_some()
    }

    fn candidate(&mut self, def: Option<&Def>) {
        if self.done() {
            return;
        }
        let Some(def) = def else { return };
        if !self.cfg.name_eq(self.name.as_deref(), &def.name)
            && !self.cfg.match_acronym(self.name.as_deref(), &def.name)
        {
            return;
        }
        if self.expected.is_empty() {
            self.found = true;
            return;
        }
        match self.namespace_matches(&def.ns) {
            Err(class) => self.error = Some(class),
            Ok(true) => self.found = true,
            Ok(false) => {}
        }
    }

    fn namespace_matches(&mut self, ns: &Chain) -> Result<bool, &'static str> {
        let cfg = self.cfg;
        pop_matches(
            &mut self.expected,
            cfg,
            ns.names.iter().map(Option::as_deref),
        );
        if let Some(class) = ns.error {
            return Err(class);
        }
        for anc in self.ancestors.iter().rev() {
            match anc {
                Ancestor::Sclass => return Ok(false),
                Ancestor::Module(None) => {}
                Ancestor::Module(Some(def)) => {
                    let names = std::iter::once(Some(def.name.as_str()))
                        .chain(def.ns.names.iter().map(Option::as_deref));
                    pop_matches(&mut self.expected, cfg, names);
                    if let Some(class) = def.ns.error {
                        return Err(class);
                    }
                }
            }
        }
        Ok(is_match(&self.expected))
    }

    fn casgn(&mut self, name: String, ns: Chain, value: &Node<'_>) -> Ancestor {
        match self.cfg.constructor(value) {
            Some(class_new) => {
                let def = Def { name, ns };
                self.candidate(Some(&def));
                Ancestor::Module(if class_new { Some(def) } else { None })
            }
            None => Ancestor::Module(None),
        }
    }
}

fn pop_matches<'n>(
    expected: &mut Vec<String>,
    cfg: &Cfg,
    names: impl Iterator<Item = Option<&'n str>>,
) {
    for name in names {
        let Some(name) = name else {
            // A child that is not a symbol never equals `expected.last`,
            // except that `nil == nil` on an empty array pops nothing.
            continue;
        };
        let last = expected.last().map(String::as_str);
        if cfg.name_eq(last, name) || cfg.match_acronym(last, name) {
            expected.pop();
        }
    }
}

/// `match?`.
fn is_match(expected: &[String]) -> bool {
    expected.is_empty() || expected == ["Object"]
}

/// The `(const ns name)` of a class or module's `constant_path`.
fn const_def(path: &Node<'_>) -> Option<Def> {
    if let Some(c) = path.as_constant_read_node() {
        return Some(Def {
            name: name_of(c.name()),
            ns: Chain::default(),
        });
    }
    let p = path.as_constant_path_node()?;
    Some(Def {
        name: name_of(p.name()?),
        ns: chain(p.parent()),
    })
}

impl<'pr> Visit<'pr> for Search<'_> {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        if self.done() {
            return;
        }
        let def = const_def(&node.constant_path());
        self.candidate(def.as_ref());
        self.ancestors.push(Ancestor::Module(def));
        ruby_prism::visit_class_node(self, node);
        self.ancestors.pop();
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        if self.done() {
            return;
        }
        let def = const_def(&node.constant_path());
        self.candidate(def.as_ref());
        self.ancestors.push(Ancestor::Module(def));
        ruby_prism::visit_module_node(self, node);
        self.ancestors.pop();
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        if self.done() {
            return;
        }
        self.ancestors.push(Ancestor::Sclass);
        ruby_prism::visit_singleton_class_node(self, node);
        self.ancestors.pop();
    }

    fn visit_constant_write_node(&mut self, node: &ruby_prism::ConstantWriteNode<'pr>) {
        if self.done() {
            return;
        }
        let anc = self.casgn(name_of(node.name()), Chain::default(), &node.value());
        self.ancestors.push(anc);
        ruby_prism::visit_constant_write_node(self, node);
        self.ancestors.pop();
    }

    fn visit_constant_path_write_node(&mut self, node: &ruby_prism::ConstantPathWriteNode<'pr>) {
        if self.done() {
            return;
        }
        let target = node.target();
        let anc = match target.name() {
            Some(name) => self.casgn(name_of(name), chain(target.parent()), &node.value()),
            None => Ancestor::Module(None),
        };
        self.ancestors.push(anc);
        ruby_prism::visit_constant_path_write_node(self, node);
        self.ancestors.pop();
    }
}
