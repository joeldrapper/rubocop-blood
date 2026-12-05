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
//!   `dstr`s; a `\`-newline continuation in an interpolating literal,
//!   heredocs included, is not a split, also before `\r\n`), `?a`, or
//!   `__FILE__` (the file path). Prism splits a multi-line `<<~` heredoc
//!   into one part per line, so one joined only by continuations is an
//!   `InterpolatedStringNode` here; Parser computes the dedent of such a
//!   heredoc without the continued lines (but still dedents them).
//!   Adjacent literals and interpolation are `dstr`; `%w[]`, symbols and the rest never match.

use super::util::{offense, parser_args, send_range};
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Gemspec/DevelopmentDependencies";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DevelopmentDependencies),
    notes: "0 diffs: spec corpus (g01-g04), 10 corpus variants (copdiff + difftest), \
            fixtures in Gemfile/gems.rb/*.gemspec for EnforcedStyle Gemfile/gems.rb/gemspec \
            (plus invalid and not-in-SupportedStyles), AllowedGems none/nil/string/list/\
            symbols/hash/mixed types/escaped values, Include override, csend, cbase, \
            directives, _1/it at 2.6/3.4, dstr/%-literals/?a/__FILE__, heredocs \
            (empty, multi-line, continuations, Parser's <<~ dedent quirk), CRLF, \
            iso-8859-1/binary/invalid UTF-8; no autocorrect upstream",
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
        let mut w = Walker {
            cfg: self,
            source: file.source,
            file_path: file.path.as_os_str().as_bytes(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// Whether Parser splits the literal into one `str` per source line: a raw
/// line end before the end of its content splits it, unless the literal
/// interpolates and an odd run of backslashes escapes it (a line
/// continuation). Parser's buffer turns `\r\n` into `\n`, so a `\r`
/// right before the line end does not end the backslash run.
fn splits_lines(opening: &[u8], content: &[u8]) -> bool {
    let plain = opening.starts_with(b"'")
        || opening.starts_with(b"%q")
        || (opening.starts_with(b"<<") && opening.contains(&b'\''));
    let mut backslashes = 0;
    for (i, &b) in content.iter().enumerate() {
        match b {
            b'\n' if i + 1 < content.len() && (plain || backslashes % 2 == 0) => return true,
            b'\\' => backslashes += 1,
            b'\r' if content.get(i + 1) == Some(&b'\n') => {}
            _ => backslashes = 0,
        }
    }
    false
}

/// The indentation (in columns, a tab to the next multiple of 8) of a
/// heredoc line, `None` for a blank line.
fn indent(line: &[u8]) -> Option<usize> {
    let mut col = 0;
    for &b in line {
        match b {
            b' ' => col += 1,
            b'\t' => col = (col / 8 + 1) * 8,
            b'\r' | b'\n' => return None,
            _ => return Some(col),
        }
    }
    None
}

/// How many leading whitespace bytes a dedent by `level` columns removes.
fn dedented(line: &[u8], level: usize) -> usize {
    let mut col = 0;
    let mut n = 0;
    for &b in line {
        let next = match b {
            b' ' => col + 1,
            b'\t' => (col / 8 + 1) * 8,
            _ => break,
        };
        if next > level {
            break;
        }
        col = next;
        n += 1;
    }
    n
}

struct Walker<'a> {
    cfg: &'a Cfg,
    source: &'a crate::source::SourceFile,
    /// What `__FILE__` stands for.
    file_path: &'a [u8],
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    /// The value of a Parser `str` node, or `None` for anything else.
    fn str_value(&self, node: &Node<'_>) -> Option<Vec<u8>> {
        if node.as_source_file_node().is_some() {
            return Some(self.file_path.to_vec());
        }
        if let Some(h) = node.as_interpolated_string_node() {
            return self.heredoc_value(&h);
        }
        let s = node.as_string_node()?;
        let opening = s.opening_loc().map(|o| o.as_slice()).unwrap_or_default();
        // An empty heredoc is a childless `dstr`.
        if opening.starts_with(b"<<") && s.content_loc().as_slice().is_empty() {
            return None;
        }
        // A literal with a line end that splits it is a `dstr`.
        if splits_lines(opening, s.content_loc().as_slice()) {
            return None;
        }
        Some(super::bundler_gem_comment::gem_declaration::utf8_value(
            self.source,
            &s,
        ))
    }

    /// Prism splits a multi-line `<<~` heredoc into one part per line; with
    /// no interpolation and no line end that splits it (only continuations),
    /// Parser's node is one `str` of the parts' values.
    fn heredoc_value(&self, h: &ruby_prism::InterpolatedStringNode<'_>) -> Option<Vec<u8>> {
        let opening = h.opening_loc()?.as_slice();
        if !opening.starts_with(b"<<") {
            return None;
        }
        let parts: Vec<_> = h
            .parts()
            .iter()
            .map(|p| p.as_string_node().filter(|s| s.opening_loc().is_none()))
            .collect::<Option<_>>()?;
        let (first, last) = (parts.first()?, parts.last()?);
        let (begin, end) = (
            first.content_loc().start() as usize,
            last.content_loc().end() as usize,
        );
        if splits_lines(opening, &self.source.raw[begin..end]) {
            return None;
        }
        // Prism dedents every line by the least indentation of all lines;
        // Parser leaves the lines a continuation joins (they do not start a
        // line) out of that minimum, then still dedents them. Each part is
        // one source line.
        let raws: Vec<&[u8]> = parts.iter().map(|s| s.content_loc().as_slice()).collect();
        let continued = |i: usize| {
            i > 0 && {
                let prev = raws[i - 1];
                let prev = prev.strip_suffix(b"\n").unwrap_or(prev);
                let prev = prev.strip_suffix(b"\r").unwrap_or(prev);
                prev.iter().rev().take_while(|&&b| b == b'\\').count() % 2 == 1
            }
        };
        let level = |skip_continued: bool| {
            (0..raws.len())
                .filter(|&i| !(skip_continued && continued(i)))
                .filter_map(|i| indent(raws[i]))
                .min()
        };
        let (prism_level, parser_level) = (level(false), level(true));
        let mut value = vec![];
        for (s, raw) in parts.iter().zip(&raws) {
            let unescaped = s.unescaped();
            let extra = match (prism_level, parser_level) {
                (Some(a), Some(b)) if b > a => dedented(raw, b) - dedented(raw, a),
                _ => 0,
            };
            let extra = unescaped
                .iter()
                .take(extra)
                .take_while(|&&b| b == b' ' || b == b'\t')
                .count();
            value.extend(super::bundler_gem_comment::gem_declaration::utf8_bytes(
                self.source,
                &unescaped[extra..],
                s.is_forced_utf8_encoding(),
            ));
        }
        Some(value)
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
