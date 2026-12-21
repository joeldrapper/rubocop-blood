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

use super::nodes::{Id, Kind, NodeIndex};
use crate::config::value::Regexp;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node};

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
                ));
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
            itblock: config.it_block(),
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
            src: file.source,
            name,
            expected: namespace,
            ancestors: vec![],
            found: false,
            error: None,
        };
        s.run(file.nodes());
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
/// downcased (full case mapping, no context-dependent rules such as final
/// sigma; ASCII only unless `unicode`), as Ruby 3.3's Unicode 15.0 tables
/// have it.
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
        match TITLECASE.binary_search_by_key(&c, |&(k, _)| k) {
            Ok(i) => out.push_str(TITLECASE[i].1),
            Err(_) => out.extend(c.to_uppercase()),
        }
    }
    for c in chars {
        if DOWNCASE_KEPT.binary_search(&c).is_ok() {
            out.push(c);
        } else {
            out.extend(c.to_lowercase());
        }
    }
    out
}

/// `String#capitalize`'s first character (Ruby 3.3, Unicode 15.0) where it
/// differs from `char::to_uppercase`: titlecase mappings, and characters
/// newer Unicode versions map but Ruby leaves alone.
const TITLECASE: &[(char, &str)] = &[
    ('\u{DF}', "\u{53}\u{73}"),
    ('\u{19B}', "\u{19B}"),
    ('\u{1C4}', "\u{1C5}"),
    ('\u{1C5}', "\u{1C5}"),
    ('\u{1C6}', "\u{1C5}"),
    ('\u{1C7}', "\u{1C8}"),
    ('\u{1C8}', "\u{1C8}"),
    ('\u{1C9}', "\u{1C8}"),
    ('\u{1CA}', "\u{1CB}"),
    ('\u{1CB}', "\u{1CB}"),
    ('\u{1CC}', "\u{1CB}"),
    ('\u{1F1}', "\u{1F2}"),
    ('\u{1F2}', "\u{1F2}"),
    ('\u{1F3}', "\u{1F2}"),
    ('\u{264}', "\u{264}"),
    ('\u{587}', "\u{535}\u{582}"),
    ('\u{10D0}', "\u{10D0}"),
    ('\u{10D1}', "\u{10D1}"),
    ('\u{10D2}', "\u{10D2}"),
    ('\u{10D3}', "\u{10D3}"),
    ('\u{10D4}', "\u{10D4}"),
    ('\u{10D5}', "\u{10D5}"),
    ('\u{10D6}', "\u{10D6}"),
    ('\u{10D7}', "\u{10D7}"),
    ('\u{10D8}', "\u{10D8}"),
    ('\u{10D9}', "\u{10D9}"),
    ('\u{10DA}', "\u{10DA}"),
    ('\u{10DB}', "\u{10DB}"),
    ('\u{10DC}', "\u{10DC}"),
    ('\u{10DD}', "\u{10DD}"),
    ('\u{10DE}', "\u{10DE}"),
    ('\u{10DF}', "\u{10DF}"),
    ('\u{10E0}', "\u{10E0}"),
    ('\u{10E1}', "\u{10E1}"),
    ('\u{10E2}', "\u{10E2}"),
    ('\u{10E3}', "\u{10E3}"),
    ('\u{10E4}', "\u{10E4}"),
    ('\u{10E5}', "\u{10E5}"),
    ('\u{10E6}', "\u{10E6}"),
    ('\u{10E7}', "\u{10E7}"),
    ('\u{10E8}', "\u{10E8}"),
    ('\u{10E9}', "\u{10E9}"),
    ('\u{10EA}', "\u{10EA}"),
    ('\u{10EB}', "\u{10EB}"),
    ('\u{10EC}', "\u{10EC}"),
    ('\u{10ED}', "\u{10ED}"),
    ('\u{10EE}', "\u{10EE}"),
    ('\u{10EF}', "\u{10EF}"),
    ('\u{10F0}', "\u{10F0}"),
    ('\u{10F1}', "\u{10F1}"),
    ('\u{10F2}', "\u{10F2}"),
    ('\u{10F3}', "\u{10F3}"),
    ('\u{10F4}', "\u{10F4}"),
    ('\u{10F5}', "\u{10F5}"),
    ('\u{10F6}', "\u{10F6}"),
    ('\u{10F7}', "\u{10F7}"),
    ('\u{10F8}', "\u{10F8}"),
    ('\u{10F9}', "\u{10F9}"),
    ('\u{10FA}', "\u{10FA}"),
    ('\u{10FD}', "\u{10FD}"),
    ('\u{10FE}', "\u{10FE}"),
    ('\u{10FF}', "\u{10FF}"),
    ('\u{1C8A}', "\u{1C8A}"),
    ('\u{1C90}', "\u{10D0}"),
    ('\u{1C91}', "\u{10D1}"),
    ('\u{1C92}', "\u{10D2}"),
    ('\u{1C93}', "\u{10D3}"),
    ('\u{1C94}', "\u{10D4}"),
    ('\u{1C95}', "\u{10D5}"),
    ('\u{1C96}', "\u{10D6}"),
    ('\u{1C97}', "\u{10D7}"),
    ('\u{1C98}', "\u{10D8}"),
    ('\u{1C99}', "\u{10D9}"),
    ('\u{1C9A}', "\u{10DA}"),
    ('\u{1C9B}', "\u{10DB}"),
    ('\u{1C9C}', "\u{10DC}"),
    ('\u{1C9D}', "\u{10DD}"),
    ('\u{1C9E}', "\u{10DE}"),
    ('\u{1C9F}', "\u{10DF}"),
    ('\u{1CA0}', "\u{10E0}"),
    ('\u{1CA1}', "\u{10E1}"),
    ('\u{1CA2}', "\u{10E2}"),
    ('\u{1CA3}', "\u{10E3}"),
    ('\u{1CA4}', "\u{10E4}"),
    ('\u{1CA5}', "\u{10E5}"),
    ('\u{1CA6}', "\u{10E6}"),
    ('\u{1CA7}', "\u{10E7}"),
    ('\u{1CA8}', "\u{10E8}"),
    ('\u{1CA9}', "\u{10E9}"),
    ('\u{1CAA}', "\u{10EA}"),
    ('\u{1CAB}', "\u{10EB}"),
    ('\u{1CAC}', "\u{10EC}"),
    ('\u{1CAD}', "\u{10ED}"),
    ('\u{1CAE}', "\u{10EE}"),
    ('\u{1CAF}', "\u{10EF}"),
    ('\u{1CB0}', "\u{10F0}"),
    ('\u{1CB1}', "\u{10F1}"),
    ('\u{1CB2}', "\u{10F2}"),
    ('\u{1CB3}', "\u{10F3}"),
    ('\u{1CB4}', "\u{10F4}"),
    ('\u{1CB5}', "\u{10F5}"),
    ('\u{1CB6}', "\u{10F6}"),
    ('\u{1CB7}', "\u{10F7}"),
    ('\u{1CB8}', "\u{10F8}"),
    ('\u{1CB9}', "\u{10F9}"),
    ('\u{1CBA}', "\u{10FA}"),
    ('\u{1CBD}', "\u{10FD}"),
    ('\u{1CBE}', "\u{10FE}"),
    ('\u{1CBF}', "\u{10FF}"),
    ('\u{1F80}', "\u{1F88}"),
    ('\u{1F81}', "\u{1F89}"),
    ('\u{1F82}', "\u{1F8A}"),
    ('\u{1F83}', "\u{1F8B}"),
    ('\u{1F84}', "\u{1F8C}"),
    ('\u{1F85}', "\u{1F8D}"),
    ('\u{1F86}', "\u{1F8E}"),
    ('\u{1F87}', "\u{1F8F}"),
    ('\u{1F88}', "\u{1F88}"),
    ('\u{1F89}', "\u{1F89}"),
    ('\u{1F8A}', "\u{1F8A}"),
    ('\u{1F8B}', "\u{1F8B}"),
    ('\u{1F8C}', "\u{1F8C}"),
    ('\u{1F8D}', "\u{1F8D}"),
    ('\u{1F8E}', "\u{1F8E}"),
    ('\u{1F8F}', "\u{1F8F}"),
    ('\u{1F90}', "\u{1F98}"),
    ('\u{1F91}', "\u{1F99}"),
    ('\u{1F92}', "\u{1F9A}"),
    ('\u{1F93}', "\u{1F9B}"),
    ('\u{1F94}', "\u{1F9C}"),
    ('\u{1F95}', "\u{1F9D}"),
    ('\u{1F96}', "\u{1F9E}"),
    ('\u{1F97}', "\u{1F9F}"),
    ('\u{1F98}', "\u{1F98}"),
    ('\u{1F99}', "\u{1F99}"),
    ('\u{1F9A}', "\u{1F9A}"),
    ('\u{1F9B}', "\u{1F9B}"),
    ('\u{1F9C}', "\u{1F9C}"),
    ('\u{1F9D}', "\u{1F9D}"),
    ('\u{1F9E}', "\u{1F9E}"),
    ('\u{1F9F}', "\u{1F9F}"),
    ('\u{1FA0}', "\u{1FA8}"),
    ('\u{1FA1}', "\u{1FA9}"),
    ('\u{1FA2}', "\u{1FAA}"),
    ('\u{1FA3}', "\u{1FAB}"),
    ('\u{1FA4}', "\u{1FAC}"),
    ('\u{1FA5}', "\u{1FAD}"),
    ('\u{1FA6}', "\u{1FAE}"),
    ('\u{1FA7}', "\u{1FAF}"),
    ('\u{1FA8}', "\u{1FA8}"),
    ('\u{1FA9}', "\u{1FA9}"),
    ('\u{1FAA}', "\u{1FAA}"),
    ('\u{1FAB}', "\u{1FAB}"),
    ('\u{1FAC}', "\u{1FAC}"),
    ('\u{1FAD}', "\u{1FAD}"),
    ('\u{1FAE}', "\u{1FAE}"),
    ('\u{1FAF}', "\u{1FAF}"),
    ('\u{1FB2}', "\u{1FBA}\u{345}"),
    ('\u{1FB3}', "\u{1FBC}"),
    ('\u{1FB4}', "\u{386}\u{345}"),
    ('\u{1FB7}', "\u{391}\u{342}\u{345}"),
    ('\u{1FBC}', "\u{1FBC}"),
    ('\u{1FC2}', "\u{1FCA}\u{345}"),
    ('\u{1FC3}', "\u{1FCC}"),
    ('\u{1FC4}', "\u{389}\u{345}"),
    ('\u{1FC7}', "\u{397}\u{342}\u{345}"),
    ('\u{1FCC}', "\u{1FCC}"),
    ('\u{1FF2}', "\u{1FFA}\u{345}"),
    ('\u{1FF3}', "\u{1FFC}"),
    ('\u{1FF4}', "\u{38F}\u{345}"),
    ('\u{1FF7}', "\u{3A9}\u{342}\u{345}"),
    ('\u{1FFC}', "\u{1FFC}"),
    ('\u{A7CD}', "\u{A7CD}"),
    ('\u{A7CF}', "\u{A7CF}"),
    ('\u{A7D3}', "\u{A7D3}"),
    ('\u{A7D5}', "\u{A7D5}"),
    ('\u{A7DB}', "\u{A7DB}"),
    ('\u{FB00}', "\u{46}\u{66}"),
    ('\u{FB01}', "\u{46}\u{69}"),
    ('\u{FB02}', "\u{46}\u{6C}"),
    ('\u{FB03}', "\u{46}\u{66}\u{69}"),
    ('\u{FB04}', "\u{46}\u{66}\u{6C}"),
    ('\u{FB05}', "\u{53}\u{74}"),
    ('\u{FB06}', "\u{53}\u{74}"),
    ('\u{FB13}', "\u{544}\u{576}"),
    ('\u{FB14}', "\u{544}\u{565}"),
    ('\u{FB15}', "\u{544}\u{56B}"),
    ('\u{FB16}', "\u{54E}\u{576}"),
    ('\u{FB17}', "\u{544}\u{56D}"),
    ('\u{10D70}', "\u{10D70}"),
    ('\u{10D71}', "\u{10D71}"),
    ('\u{10D72}', "\u{10D72}"),
    ('\u{10D73}', "\u{10D73}"),
    ('\u{10D74}', "\u{10D74}"),
    ('\u{10D75}', "\u{10D75}"),
    ('\u{10D76}', "\u{10D76}"),
    ('\u{10D77}', "\u{10D77}"),
    ('\u{10D78}', "\u{10D78}"),
    ('\u{10D79}', "\u{10D79}"),
    ('\u{10D7A}', "\u{10D7A}"),
    ('\u{10D7B}', "\u{10D7B}"),
    ('\u{10D7C}', "\u{10D7C}"),
    ('\u{10D7D}', "\u{10D7D}"),
    ('\u{10D7E}', "\u{10D7E}"),
    ('\u{10D7F}', "\u{10D7F}"),
    ('\u{10D80}', "\u{10D80}"),
    ('\u{10D81}', "\u{10D81}"),
    ('\u{10D82}', "\u{10D82}"),
    ('\u{10D83}', "\u{10D83}"),
    ('\u{10D84}', "\u{10D84}"),
    ('\u{10D85}', "\u{10D85}"),
    ('\u{16EBB}', "\u{16EBB}"),
    ('\u{16EBC}', "\u{16EBC}"),
    ('\u{16EBD}', "\u{16EBD}"),
    ('\u{16EBE}', "\u{16EBE}"),
    ('\u{16EBF}', "\u{16EBF}"),
    ('\u{16EC0}', "\u{16EC0}"),
    ('\u{16EC1}', "\u{16EC1}"),
    ('\u{16EC2}', "\u{16EC2}"),
    ('\u{16EC3}', "\u{16EC3}"),
    ('\u{16EC4}', "\u{16EC4}"),
    ('\u{16EC5}', "\u{16EC5}"),
    ('\u{16EC6}', "\u{16EC6}"),
    ('\u{16EC7}', "\u{16EC7}"),
    ('\u{16EC8}', "\u{16EC8}"),
    ('\u{16EC9}', "\u{16EC9}"),
    ('\u{16ECA}', "\u{16ECA}"),
    ('\u{16ECB}', "\u{16ECB}"),
    ('\u{16ECC}', "\u{16ECC}"),
    ('\u{16ECD}', "\u{16ECD}"),
    ('\u{16ECE}', "\u{16ECE}"),
    ('\u{16ECF}', "\u{16ECF}"),
    ('\u{16ED0}', "\u{16ED0}"),
    ('\u{16ED1}', "\u{16ED1}"),
    ('\u{16ED2}', "\u{16ED2}"),
    ('\u{16ED3}', "\u{16ED3}"),
];

/// Characters `String#downcase` leaves alone but `char::to_lowercase`
/// maps (added after Unicode 15.0).
const DOWNCASE_KEPT: &[char] = &[
    '\u{1C89}',
    '\u{A7CB}',
    '\u{A7CC}',
    '\u{A7CE}',
    '\u{A7D2}',
    '\u{A7D4}',
    '\u{A7DA}',
    '\u{A7DC}',
    '\u{10D50}',
    '\u{10D51}',
    '\u{10D52}',
    '\u{10D53}',
    '\u{10D54}',
    '\u{10D55}',
    '\u{10D56}',
    '\u{10D57}',
    '\u{10D58}',
    '\u{10D59}',
    '\u{10D5A}',
    '\u{10D5B}',
    '\u{10D5C}',
    '\u{10D5D}',
    '\u{10D5E}',
    '\u{10D5F}',
    '\u{10D60}',
    '\u{10D61}',
    '\u{10D62}',
    '\u{10D63}',
    '\u{10D64}',
    '\u{10D65}',
    '\u{16EA0}',
    '\u{16EA1}',
    '\u{16EA2}',
    '\u{16EA3}',
    '\u{16EA4}',
    '\u{16EA5}',
    '\u{16EA6}',
    '\u{16EA7}',
    '\u{16EA8}',
    '\u{16EA9}',
    '\u{16EAA}',
    '\u{16EAB}',
    '\u{16EAC}',
    '\u{16EAD}',
    '\u{16EAE}',
    '\u{16EAF}',
    '\u{16EB0}',
    '\u{16EB1}',
    '\u{16EB2}',
    '\u{16EB3}',
    '\u{16EB4}',
    '\u{16EB5}',
    '\u{16EB6}',
    '\u{16EB7}',
    '\u{16EB8}',
];

/// A namespace as `partial_matcher!` walks it: the names it meets, in
/// order (`None` for a child that is not a symbol), and the class of the
/// value it then sends `cbase_type?` to, if that raises.
#[derive(Default)]
struct Chain {
    names: Vec<Option<String>>,
    error: Option<&'static str>,
}

/// A constant's name decoded from the source encoding, as Parser's buffer
/// re-encodes it.
fn name_of(src: &SourceFile, id: ruby_prism::ConstantId<'_>) -> String {
    src.decode_bytes(id.as_slice()).into_owned()
}

/// The chain of a Parser namespace child (`None` is `nil`).
fn chain(src: &SourceFile, ns: Option<Node<'_>>) -> Chain {
    let mut c = Chain::default();
    let mut cur = ns;
    while let Some(n) = cur.take() {
        if let Some(r) = n.as_constant_read_node() {
            c.names.push(Some(name_of(src, r.name())));
        } else if let Some(p) = n.as_constant_path_node() {
            c.names.push(p.name().map(|id| name_of(src, id)));
            // No parent: `cbase`, which ends the walk.
            cur = p.parent();
        } else if let Some(call) = n.as_call_node() {
            if call.block().is_some_and(|b| b.as_block_node().is_some()) {
                // `(block send args body)`: the args node is no name.
                c.names.push(None);
            }
            c.names.push(Some(name_of(src, call.name())));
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
    src: &'c SourceFile,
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
fn const_def(src: &SourceFile, path: &Node<'_>) -> Option<Def> {
    if let Some(c) = path.as_constant_read_node() {
        return Some(Def {
            name: name_of(src, c.name()),
            ns: Chain::default(),
        });
    }
    let p = path.as_constant_path_node()?;
    Some(Def {
        name: name_of(src, p.name()?),
        ns: chain(src, p.parent()),
    })
}

impl Search<'_> {
    /// The old walk: every class, module, `class << x` and constant
    /// assignment in preorder, each one's `Ancestor` on the stack while its
    /// subtree is searched, stopping once `done`.
    fn run(&mut self, nodes: &NodeIndex<'_>) {
        // Where the subtree of each `self.ancestors` entry ends.
        let mut open: Vec<Id> = vec![];
        for id in nodes.ids_of_any(&[
            Kind::ClassNode,
            Kind::ModuleNode,
            Kind::SingletonClassNode,
            Kind::ConstantWriteNode,
            Kind::ConstantPathWriteNode,
        ]) {
            if self.done() {
                return;
            }
            while open.last().is_some_and(|&end| end <= id) {
                open.pop();
                self.ancestors.pop();
            }
            let n = nodes.node(id);
            let anc = if let Some(node) = n.as_class_node() {
                let def = const_def(self.src, &node.constant_path());
                self.candidate(def.as_ref());
                Ancestor::Module(def)
            } else if let Some(node) = n.as_module_node() {
                let def = const_def(self.src, &node.constant_path());
                self.candidate(def.as_ref());
                Ancestor::Module(def)
            } else if n.as_singleton_class_node().is_some() {
                Ancestor::Sclass
            } else if let Some(node) = n.as_constant_write_node() {
                self.casgn(
                    name_of(self.src, node.name()),
                    Chain::default(),
                    &node.value(),
                )
            } else if let Some(node) = n.as_constant_path_write_node() {
                let target = node.target();
                match target.name() {
                    Some(name) => self.casgn(
                        name_of(self.src, name),
                        chain(self.src, target.parent()),
                        &node.value(),
                    ),
                    None => Ancestor::Module(None),
                }
            } else {
                continue;
            };
            open.push(nodes.subtree(id).end);
            self.ancestors.push(anc);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DOWNCASE_KEPT, TITLECASE, capitalize};

    #[test]
    fn tables_sorted() {
        assert!(TITLECASE.windows(2).all(|w| w[0].0 < w[1].0));
        assert!(DOWNCASE_KEPT.windows(2).all(|w| w[0] < w[1]));
    }

    #[test]
    fn capitalize_titlecases() {
        assert_eq!(capitalize("ᾀ", true), "ᾈ");
        assert_eq!(capitalize("ﬓ", true), "Մն");
        assert_eq!(capitalize("ǆǆ", true), "ǅǆ");
        assert_eq!(capitalize("ΑΣ", true), "Ασ");
        assert_eq!(capitalize("ßa", true), "Ssa");
        assert_eq!(capitalize("éA", false), "éa");
    }
}
