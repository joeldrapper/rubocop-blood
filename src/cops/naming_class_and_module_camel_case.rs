//! `Naming/ClassAndModuleCamelCase`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `class` and `module`
//! node. When the source of its name (`node.loc.name`, the whole constant
//! path) contains `_`, it builds `/#{AllowedNames.join('|')}/`, removes every
//! match from that source with `gsub`, and flags the name when an `_` is
//! still left. There is no autocorrection. Parser-vs-Prism mapping:
//!
//! * `class` = Prism's ClassNode, `module` = ModuleNode (`class << self`
//!   is Parser's `sclass`, Prism's SingletonClassNode, which upstream does
//!   not visit).
//! * `loc.name` = the Parser name node's expression = the location of
//!   Prism's `constant_path` (a ConstantReadNode, or a ConstantPathNode
//!   whose location spans its parent, `::` included, as Parser's
//!   `(const (cbase) ...)`/`(const (send nil :module_parent) ...)` do).
//! * The regexp is the joined `AllowedNames`, compiled with
//!   `crate::config::regex` (Onigmo semantics). Removing the matches keeps
//!   the text between non-empty matches; empty matches remove nothing, so
//!   `find_iter`'s handling of an empty match right after a non-empty one
//!   (which differs from Ruby's `gsub`) cannot change the result.
//! * A configuration upstream cannot run (`AllowedNames` missing or not an
//!   array, nested arrays or hashes in it, a regexp that does not compile)
//!   goes to the bridge, which reproduces upstream's error.

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{ClassNode, ModuleNode, Visit};

pub const COP_NAME: &str = "Naming/ClassAndModuleCamelCase";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassAndModuleCamelCase),
    notes: "0 diffs: spec suite; rails, mastodon, discourse, sinatra, rubocop-rspec with own and default config; default repos with AllowedNames [], a list with regexp syntax, an empty-matching alternative, nil and an integer, and a list with `\\d+` patterns; an edge-case file (`::Top`, `module_parent::`, parenthesized and multi-line constant paths, non-ASCII names, nesting) under each variant. Non-array AllowedNames, nested arrays/hashes and regexps that do not compile go to the bridge",
};

const MSG: &str = "Use CamelCase for classes and modules.";

pub struct ClassAndModuleCamelCase;

pub struct Cfg {
    allowed: onig::Regex,
}

impl super::NativeCop for ClassAndModuleCamelCase {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let names = match cop_config.get("AllowedNames") {
            Some(Value::Array(a)) => a,
            _ => return Err("AllowedNames is not an array".into()),
        };
        let mut parts = Vec::with_capacity(names.len());
        for n in names.iter() {
            if matches!(n, Value::Array(_) | Value::Hash(_)) {
                return Err("AllowedNames holds an array or hash".into());
            }
            parts.push(n.to_s());
        }
        let allowed = crate::config::regex::compile(&parts.join("|"), 0)
            .map_err(|e| format!("AllowedNames regexp does not compile: {e}"))?;
        Ok(Box::new(Cfg { allowed }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            raw: &file.source.raw,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    raw: &'a [u8],
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn on_class(&mut self, begin: usize, end: usize) {
        let name = &self.raw[begin..end];
        if !name.contains(&b'_') {
            return;
        }
        // Prism parses UTF-8 (or ASCII-compatible) source; a byte that is
        // not UTF-8 only becomes U+FFFD, which keeps every `_`.
        let name = String::from_utf8_lossy(name);
        let name: &str = &name;
        // `name.gsub(allowed, '')`, then `include?('_')`.
        let mut last = 0;
        let mut left = false;
        for (s, e) in self.cfg.allowed.find_iter(name) {
            if name[last..s].contains('_') {
                left = true;
                break;
            }
            last = e;
        }
        if !left && !name[last..].contains('_') {
            return;
        }
        if !self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                begin,
                end,
                None,
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_class_node(&mut self, node: &ClassNode<'pr>) {
        let loc = node.constant_path().location();
        self.on_class(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'pr>) {
        let loc = node.constant_path().location();
        self.on_class(loc.start() as usize, loc.end() as usize);
        ruby_prism::visit_module_node(self, node);
    }
}
