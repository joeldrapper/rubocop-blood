//! `Gemspec/DevelopmentDependencies`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has `on_send` only (no `csend` alias), with
//! `RESTRICT_ON_SEND = [:add_development_dependency, :gem]`, and by
//! `EnforcedStyle`:
//!
//! ```text
//! Gemfile, gems.rb: (send _ :add_development_dependency (str #forbidden_gem? ...) _? _?)
//! gemspec:          (send _ :gem (str #forbidden_gem? ...))
//! ```
//!
//! `forbidden_gem?` is `!Array(AllowedGems).include?(value)`. The offense is
//! the whole `send`, with `Specify development dependencies in <style>.`.
//! No autocorrect. `style` raises for an unsupported `EnforcedStyle`, and a
//! non-ASCII allowed gem would need Ruby's encoding-aware `String#==`, so
//! `configure` returns `Err` for both (the bridge runs the cop).
//!
//! Parser shapes over Prism:
//!
//! * A Parser `send` named `add_development_dependency`/`gem` is a
//!   non-safe-navigation `CallNode` with any (or no) receiver; a literal
//!   block does not matter (the `block` wraps the `send`, whose range,
//!   without the block, is the offense).
//! * Arguments are Parser's: Prism's plus a `&blk` block pass. `gem` needs
//!   exactly one (so `gem "x", "~> 1"` and `gem "x", require: false` are not
//!   reported), `add_development_dependency` one to three.
//! * The first argument must be a Parser `str`: a `StringNode` that does
//!   not span source lines (one that does, and an empty heredoc, are
//!   `dstr`s; a `\`-newline continuation in a double-quoted literal is not
//!   a split), `?a`, or `__FILE__` (the file path). Adjacent literals and
//!   interpolation are `dstr`; `%w[]`, symbols and the rest never match.

use super::util::{ParserEq, offense, parser_args, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Gemspec/DevelopmentDependencies";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&DevelopmentDependencies),
    notes: "0 diffs: spec corpus, corpus (own/default config), extra fixtures for all styles and AllowedGems shapes",
};

pub struct DevelopmentDependencies;

#[derive(Clone, Copy, PartialEq)]
enum Style {
    /// `Gemfile` or `gems.rb`: report `add_development_dependency`.
    Gemfile,
    /// `gemspec`: report `gem`.
    Gemspec,
}

struct Cfg {
    style: Style,
    message: String,
    /// The string entries of `Array(AllowedGems)` (all ASCII).
    allowed: Vec<Vec<u8>>,
}

const STYLES: [&str; 3] = ["Gemfile", "gems.rb", "gemspec"];

impl super::NativeCop for DevelopmentDependencies {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s) | Value::Sym(s)) if STYLES.contains(&s.as_str()) => s.clone(),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        // `supported_styles` is `SupportedStyles` mapped `to_sym`.
        if !cop_config.strings("SupportedStyles").contains(&name) {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        let style = if name == "gemspec" {
            Style::Gemspec
        } else {
            Style::Gemfile
        };
        let mut allowed = vec![];
        for v in cop_config
            .get("AllowedGems")
            .map(Value::to_array)
            .unwrap_or_default()
        {
            // Only strings can equal a `str` value.
            if let Value::Str(s) = v {
                if !s.is_ascii() {
                    return Err("non-ASCII AllowedGems entry".into());
                }
                allowed.push(s.into_bytes());
            }
        }
        Ok(Box::new(Cfg {
            style,
            message: format!("Specify development dependencies in {name}."),
            allowed,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let mut w = Walker {
            cfg: self,
            source: file.source,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: false,
                legacy_static_regexp: false,
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
            },
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    cfg: &'a Cfg,
    source: &'a crate::source::SourceFile,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// The value of a Parser `str` node, or `None` for anything else.
    fn str_value(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return self.eq.file_path.map(<[u8]>::to_vec);
        }
        let s = node.as_string_node()?;
        // An empty heredoc is a childless `dstr`.
        if s.opening_loc()
            .is_some_and(|o| o.as_slice().starts_with(b"<<"))
            && s.content_loc().as_slice().is_empty()
        {
            return None;
        }
        // A literal spanning lines is a `dstr`.
        if !self.eq.sexp(node).starts_with(b"(str") {
            return None;
        }
        Some(super::bundler_gem_comment::gem_declaration::utf8_value(
            self.source,
            &s,
        ))
    }

    fn check(&mut self, call: &CallNode<'_>) {
        if call.is_safe_navigation() {
            return;
        }
        let arity = match (self.cfg.style, call.name().as_slice()) {
            (Style::Gemfile, b"add_development_dependency") => 1..=3,
            (Style::Gemspec, b"gem") => 1..=1,
            _ => return,
        };
        let args = parser_args(call.arguments(), call.block());
        if !arity.contains(&args.len()) {
            return;
        }
        let Some(value) = self.str_value(&args[0]) else {
            return;
        };
        // An ASCII entry equals a value only with the same bytes (Ruby's
        // `String#==` across encodings agrees for ASCII-only strings).
        if self.cfg.allowed.contains(&value) {
            return;
        }
        let (begin, end) = send_range(call);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            self.cfg.message.clone(),
            begin,
            end,
            None,
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
