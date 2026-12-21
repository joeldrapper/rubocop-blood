//! `Gemspec/DependencyVersion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`) named
//! `add_dependency`, `add_runtime_dependency` or `add_development_dependency`
//! whose receiver is an `lvar` named like the block variable of the *first*
//! `Gem::Specification.new` block in the file (`GemspecHelp`; no `_1`/`it`
//! here, unlike `GemspecHelp`'s own searches). Then:
//!
//! * `allowed_gem?`: `AllowedGems` (`Array(...)`) includes
//!   `node.first_argument.str_content` (the value of a Parser `str`, else
//!   `nil`, so a `~` entry allows any non-`str` first argument). With no
//!   first argument (`spec.add_dependency`, or the read of
//!   `spec.add_dependency ||= x`) this raises `NoMethodError` on `nil`,
//!   which is reproduced as a cop error at the `send`.
//! * a version specification is any Parser `str` argument (the gem name
//!   included) whose value matches `/^\s*[~<>=]*\s*[0-9.]+/` at the start
//!   of any of its lines; a commit reference is any `hash` argument (braced
//!   or not) with a `pair` `(sym {:branch :ref :tag}) (str _)`.
//! * `required` flags a declaration with neither, `forbidden` one with
//!   either, on the whole `send` (not correctable, `convention`).
//!
//! Parser shapes over Prism: the `lvar` and gemspec-block shapes are
//! documented on [`gemspec_help`]. A Parser `str` is a `StringNode` Parser
//! does not split into a `dstr` (`gem_declaration::is_parser_str`), or
//! `__FILE__` (the buffer name, the file's path). The Parser arguments are
//! Prism's plus a `&blk` (a `block_pass`). Prism's `Call*WriteNode`s carry
//! the Parser `send` of an operator assignment's read.

use super::bundler_gem_comment::gem_declaration::{is_parser_str, parser_arguments};
use super::gemspec_attribute_assignment::gemspec_help;
use super::nodes::Kind;
use super::util::{column, line0, offense, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node};
use std::os::unix::ffi::OsStrExt;

pub const COP_NAME: &str = "Gemspec/DependencyVersion";

const REQUIRED_MSG: &str = "Dependency version specification is required.";
const FORBIDDEN_MSG: &str = "Dependency version specification is forbidden.";

const METHODS: [&[u8]; 3] = [
    b"add_dependency",
    b"add_runtime_dependency",
    b"add_development_dependency",
];

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DependencyVersion),
    notes: "0 diffs: spec corpus g01-g04, 10 corpus variants (copdiff + difftest), \
            fixtures (emacs output incl. cop errors) for EnforcedStyle required/forbidden, \
            AllowedGems [] / string scalar / [~] / ~ / mixed [1, true, strs, non-ASCII], \
            Include override (*.rb, Gemfile), TargetRubyVersion 2.6/3.4 (`_1`/`it` receivers), \
            csend, `::Const`, dstr/sym/splat/block-pass/`**opts` args, %q/%w/xstr/?1/adjacent \
            strs, heredocs, `__FILE__`, commit refs (branch/ref/tag, braced, str/sym/dstr values), \
            second Gem::Specification block, directives, CRLF, ISO-8859-1, \
            no-argument/`||=` NoMethodError; not correctable",
};

pub struct DependencyVersion;

struct Cfg {
    help: gemspec_help::Options,
    required: bool,
    /// The string entries of `AllowedGems`.
    allowed: Vec<Vec<u8>>,
    /// `AllowedGems` includes `nil`: a non-`str` first argument is allowed.
    allow_nil: bool,
}

impl super::NativeCop for DependencyVersion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let required = match cop_config.str("EnforcedStyle") {
            Some("required") => true,
            Some("forbidden") => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let mut allowed = vec![];
        let mut allow_nil = false;
        let mut entry = |v: &Value| match v {
            Value::Str(s) => allowed.push(s.as_bytes().to_vec()),
            Value::Nil => allow_nil = true,
            // Numbers, booleans, symbols never equal a `String`.
            _ => {}
        };
        match cop_config.get("AllowedGems") {
            None | Some(Value::Nil) => {}
            Some(Value::Array(items)) => items.iter().for_each(&mut entry),
            Some(v @ (Value::Str(_) | Value::Int(_) | Value::Float(_) | Value::Bool(_))) => {
                entry(v)
            }
            Some(_) => return Err("unsupported AllowedGems".into()),
        }
        Ok(Box::new(Cfg {
            help: gemspec_help::Options::from_config(config),
            required,
            allowed,
            allow_nil,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let nodes = file.nodes();
        // `GemspecHelp::new`: the first `Gem::Specification.new` block.
        let help = gemspec_help::GemspecHelp {
            options: self.help,
            block_var: nodes
                .calls()
                .find_map(|(_, c)| gemspec_help::gem_specification_call(&c))
                .map(|g| g.block_var),
        };
        if help.block_var.is_none() {
            return vec![];
        }
        let mut w = Walker {
            cfg: self,
            help,
            file,
            path: file.path.as_os_str().as_bytes(),
            out: vec![],
        };
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            w.visit(nodes.node(id));
        }
        w.out
    }
}

struct Walker<'a, 'f, 'pr> {
    cfg: &'a Cfg,
    help: gemspec_help::GemspecHelp<'pr>,
    file: &'a super::FileContext<'f>,
    path: &'a [u8],
    out: Vec<Offense>,
}

impl<'pr> Walker<'_, '_, 'pr> {
    /// `add_dependency_method_declaration?` on a `send`'s receiver and name.
    fn declaration(&self, receiver: Option<Node<'pr>>, safe_nav: bool, name: &[u8]) -> bool {
        !safe_nav
            && METHODS.contains(&name)
            && receiver
                .and_then(|r| self.help.lvar_name(&r))
                .is_some_and(|n| self.help.match_block_variable_name(n))
    }

    /// `nil.str_content` in `allowed_gem?`.
    fn no_method_error(&self, begin: usize) {
        let src = self.file.source;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(src, begin) as u64 + 1),
            column: Some(column(src, begin) as u64),
            class: "NoMethodError".into(),
            message: "undefined method `str_content' for nil".into(),
        });
    }

    /// The value of a Parser `str`.
    fn str_value(&self, node: &Node<'pr>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return Some(self.path.to_vec());
        }
        if is_parser_str(node) {
            return Some(super::bundler_gem_comment::gem_declaration::utf8_value(
                self.file.source,
                &node.as_string_node()?,
            ));
        }
        None
    }

    fn is_parser_str_or_file(node: &Node<'_>) -> bool {
        node.as_source_file_node().is_some() || is_parser_str(node)
    }

    fn check(&mut self, call: &CallNode<'pr>) {
        let args = parser_arguments(call);
        let (begin, end) = send_range(call);
        let Some(first) = args.first() else {
            self.no_method_error(begin);
            return;
        };
        let allowed = match self.str_value(first) {
            Some(v) => self.cfg.allowed.contains(&v),
            None => self.cfg.allow_nil,
        };
        if allowed {
            return;
        }
        let specified = args
            .iter()
            .any(|a| self.str_value(a).is_some_and(|v| version_specification(&v)))
            || args.iter().any(commit_reference);
        let (offends, msg) = if self.cfg.required {
            (!specified, REQUIRED_MSG)
        } else {
            (specified, FORBIDDEN_MSG)
        };
        if offends {
            self.out.push(offense(
                COP_NAME,
                Severity::Convention,
                msg.to_string(),
                begin,
                end,
                None,
            ));
        }
    }
}

/// `VERSION_SPECIFICATION_REGEX` (`/^\s*[~<>=]*\s*[0-9.]+/`) matches
/// somewhere: at the start of the value or after any `\n`. The three classes
/// are disjoint, so greedy skipping is exact.
fn version_specification(value: &[u8]) -> bool {
    let ws = |b: &u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r');
    let at = |mut s: &[u8]| {
        while s.first().is_some_and(ws) {
            s = &s[1..];
        }
        while s
            .first()
            .is_some_and(|b| matches!(b, b'~' | b'<' | b'>' | b'='))
        {
            s = &s[1..];
        }
        while s.first().is_some_and(ws) {
            s = &s[1..];
        }
        s.first().is_some_and(|b| b.is_ascii_digit() || *b == b'.')
    };
    at(value)
        || value
            .iter()
            .enumerate()
            .any(|(i, b)| *b == b'\n' && at(&value[i + 1..]))
}

/// `(hash <(pair (sym {:branch :ref :tag}) (str _)) ...>)`.
fn commit_reference(node: &Node<'_>) -> bool {
    let elements: Vec<Node<'_>> = if let Some(h) = node.as_hash_node() {
        h.elements().iter().collect()
    } else if let Some(h) = node.as_keyword_hash_node() {
        h.elements().iter().collect()
    } else {
        return false;
    };
    elements.iter().any(|e| {
        let Some(pair) = e.as_assoc_node() else {
            return false;
        };
        pair.key()
            .as_symbol_node()
            .is_some_and(|s| matches!(s.unescaped(), b"branch" | b"ref" | b"tag"))
            && Walker::is_parser_str_or_file(&pair.value())
    })
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn visit(&mut self, node: &Node<'pr>) {
        if let Some(node) = node.as_call_node() {
            if self.declaration(
                node.receiver(),
                node.is_safe_navigation(),
                node.name().as_slice(),
            ) {
                self.check(&node);
            }
            return;
        }
        let (receiver, safe_nav, read_name, start) =
            if let Some(n) = node.as_call_operator_write_node() {
                (
                    n.receiver(),
                    n.is_safe_navigation(),
                    n.read_name(),
                    n.location().start(),
                )
            } else if let Some(n) = node.as_call_or_write_node() {
                (
                    n.receiver(),
                    n.is_safe_navigation(),
                    n.read_name(),
                    n.location().start(),
                )
            } else if let Some(n) = node.as_call_and_write_node() {
                (
                    n.receiver(),
                    n.is_safe_navigation(),
                    n.read_name(),
                    n.location().start(),
                )
            } else {
                return;
            };
        if self.declaration(receiver, safe_nav, read_name.as_slice()) {
            self.no_method_error(start as usize);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::version_specification;

    #[test]
    fn version_regex() {
        for yes in [&b"1"[..], b">= 1", b" ~>  0.1", b".", b"x\n= 2", b"==\n3"] {
            assert!(version_specification(yes), "{yes:?}");
        }
        for no in [&b""[..], b"parser", b"~> x", b"a1", b"\t<", b"x 1"] {
            assert!(!version_specification(no), "{no:?}");
        }
    }
}
