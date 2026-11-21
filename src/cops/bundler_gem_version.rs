//! `Bundler/GemVersion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `gem_declaration?` send (`(send
//! nil? :gem str ...)`, see [`gem_declaration`]) whose first argument's
//! value is not in `AllowedGems` (`Array(...)`, only strings can match) and
//! reports the `send` (without a literal block) when, under `required`, it
//! has neither a version specification nor a commit reference, or, under
//! `forbidden`, it has either. Any other `EnforcedStyle` makes `configure`
//! return `Err` (upstream raises).
//!
//! - `includes_version_specification?`: `(send nil? :gem <(str
//!   #version_specification?) ...>)`, any Parser argument (the gem name
//!   included, so `gem '3scale'` counts as versioned: reproduced) that is a
//!   Parser `str` ([`is_parser_str`]) whose value matches
//!   `/^\s*[~<>=]*\s*[0-9.]+/` (`^` at any line start of the value).
//! - `includes_commit_reference?`: `(send nil? :gem <(hash <(pair (sym
//!   {:branch :ref :tag}) (str _)) ...>) ...>)`, any argument that is a hash
//!   (Prism's `KeywordHashNode` or `HashNode`) with a pair whose key is a
//!   `SymbolNode` (`branch:`, `:ref =>`, `"tag":`; not interpolated) named
//!   `branch`/`ref`/`tag` and whose value is a Parser `str`.
//!
//! A `&blk` argument is a Parser argument but matches neither.

use super::bundler_gem_comment::gem_declaration::{
    StrCtx, is_gem_declaration, is_parser_str, parser_arguments, parser_str_value,
};
use super::util::{offense, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Bundler/GemVersion";
const REQUIRED_MSG: &str = "Gem version specification is required.";
const FORBIDDEN_MSG: &str = "Gem version specification is forbidden.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&GemVersion),
    notes: "0 diffs: spec corpus, corpus (own/default config), extra fixtures \
            (both styles, AllowedGems, str/dstr shapes, commit-reference keys)",
};

pub struct GemVersion;

pub struct Cfg {
    required: bool,
    allowed: Vec<Vec<u8>>,
}

impl super::NativeCop for GemVersion {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let required = match cop_config.get("EnforcedStyle").and_then(Value::as_str) {
            Some("required") => true,
            Some("forbidden") => false,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let allowed = cop_config
            .get("AllowedGems")
            .map_or(vec![], Value::to_array)
            .iter()
            .filter_map(|e| match e {
                Value::Str(s) => Some(s.as_bytes().to_vec()),
                _ => None,
            })
            .collect();
        Ok(Box::new(Cfg { required, allowed }))
    }
}

/// `VERSION_SPECIFICATION_REGEX`: `/^\s*[~<>=]*\s*[0-9.]+/`, at any line
/// start (Ruby's `\s`: space, `\t`, `\n`, `\v`, `\f`, `\r`).
fn version_specification(value: &[u8]) -> bool {
    let ws = |b: &u8| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r');
    let op = |b: &u8| matches!(b, b'~' | b'<' | b'>' | b'=');
    (0..=value.len())
        .filter(|&i| i == 0 || value[i - 1] == b'\n')
        .any(|i| {
            let mut j = i;
            while j < value.len() && ws(&value[j]) {
                j += 1;
            }
            while j < value.len() && op(&value[j]) {
                j += 1;
            }
            while j < value.len() && ws(&value[j]) {
                j += 1;
            }
            value
                .get(j)
                .is_some_and(|&b| b == b'.' || b.is_ascii_digit())
        })
}

fn includes_version_specification(args: &[Node<'_>], path: StrCtx<'_>) -> bool {
    args.iter().any(|a| {
        is_parser_str(a) && parser_str_value(a, path).is_some_and(|v| version_specification(&v))
    })
}

fn includes_commit_reference(args: &[Node<'_>]) -> bool {
    args.iter().any(|a| {
        let elements = if let Some(h) = a.as_keyword_hash_node() {
            h.elements()
        } else if let Some(h) = a.as_hash_node() {
            h.elements()
        } else {
            return false;
        };
        elements.iter().any(|e| {
            e.as_assoc_node().is_some_and(|p| {
                p.key()
                    .as_symbol_node()
                    .is_some_and(|k| matches!(k.unescaped(), b"branch" | b"ref" | b"tag"))
                    && is_parser_str(&p.value())
            })
        })
    })
}

impl Cfg {
    fn offense(&self, call: &CallNode<'_>, path: StrCtx<'_>) -> bool {
        let args = parser_arguments(call);
        let name = parser_str_value(&args[0], path).expect("str");
        if self.allowed.iter().any(|a| *a == name) {
            return false;
        }
        let specified =
            includes_version_specification(&args, path) || includes_commit_reference(&args);
        specified != self.required
    }
}

struct Walk<'c> {
    cfg: &'c Cfg,
    /// The file, for string values (`__FILE__`, encoding).
    path: StrCtx<'c>,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Walk<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if is_gem_declaration(node) && self.cfg.offense(node, self.path) {
            let (begin, end) = send_range(node);
            let msg = if self.cfg.required {
                REQUIRED_MSG
            } else {
                FORBIDDEN_MSG
            };
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                msg.to_string(),
                begin,
                end,
                None,
            ));
        }
        ruby_prism::visit_call_node(self, node);
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walk {
            cfg: self,
            path: StrCtx {
                path: file.path.as_os_str().as_encoded_bytes(),
                source: file.source,
            },
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_regex() {
        assert!(version_specification(b"~> 1.0"));
        assert!(version_specification(b">= 1"));
        assert!(version_specification(b" = .5"));
        assert!(version_specification(b"3scale"));
        assert!(version_specification(b"foo\n1"));
        assert!(!version_specification(b"foo"));
        assert!(!version_specification(b"!= 1"));
        assert!(!version_specification(b""));
    }
}
