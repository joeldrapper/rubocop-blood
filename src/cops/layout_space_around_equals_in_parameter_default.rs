//! `Layout/SpaceAroundEqualsInParameterDefault` (rubocop 1.92.3).
//!
//! Upstream's `on_optarg` over Prism's `OptionalParameterNode`s (Parser's
//! `optarg`, in `def`, block and lambda parameters; keyword defaults are
//! `kwoptarg` and not checked). Its location (name through value) is the
//! `optarg`'s source range in both ASTs.
//!
//! Upstream takes the first three of `processed_source.tokens_within(node)`
//! as the name, the `=` and the value, whatever they are: the "value" is the
//! first token after the `=`, which is a comment when one follows the `=`.
//! The offense covers the name's end to that token's beginning (newlines and
//! comments included), and the correction replaces it with `" = "` or `"="`
//! followed by `range.source[/=\s*(\S+)/, 1]` (non-empty only when something
//! other than whitespace, a line continuation say, follows the `=` inside
//! the range). Both are kept.

use super::FileContext;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{OptionalParameterNode, Visit};
use std::collections::HashSet;

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceAroundEqualsInParameterDefault),
    status: super::Status::Verified,
    notes: "Token-based (`tokens_within` the `optarg`); native autocorrect. Verified: spec corpus, 5 repos src+default, EnforcedStyle space/no_space, edge files.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceAroundEqualsInParameterDefault";

/// The native-cop hook.
pub struct SpaceAroundEqualsInParameterDefault;

/// `EnforcedStyle`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    Space,
    NoSpace,
}

#[derive(Debug, Clone)]
pub struct Cfg {
    pub style: Style,
}

impl super::NativeCop for SpaceAroundEqualsInParameterDefault {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises on anything else; the
        // bridge reproduces that.
        let style = match cop_config.str("EnforcedStyle") {
            Some("space") => Style::Space,
            Some("no_space") => Style::NoSpace,
            other => return Err(format!("unsupported EnforcedStyle: {other:?}")),
        };
        Ok(Box::new(Cfg { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            seen: HashSet::new(),
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_, '_> {
    fn on_optarg(&mut self, node: &OptionalParameterNode<'_>) {
        let loc = node.location();
        let tokens = self.file.tokens();
        let mut it = tokens.within(loc.start() as usize, loc.end() as usize);
        let (Some(arg), Some(equals), Some(value)) = (it.next(), it.next(), it.next()) else {
            return;
        };
        let arg_space = tokens.space_after(arg);
        let equals_space = tokens.space_after(equals);
        let ok = match self.cfg.style {
            Style::Space => arg_space && equals_space,
            Style::NoSpace => !arg_space && !equals_space,
        };
        if ok {
            return;
        }
        let (begin, end) = (arg.end, value.begin);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let raw = &self.file.source.raw;
        let rest = rest_after_equals(&raw[begin..end.max(begin)]);
        let (message, replacement) = match self.cfg.style {
            Style::Space => (
                "Surrounding space missing in default value assignment.",
                b" = ".as_slice(),
            ),
            Style::NoSpace => (
                "Surrounding space detected in default value assignment.",
                b"=".as_slice(),
            ),
        };
        let mut text = replacement.to_vec();
        text.extend_from_slice(rest);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: text,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// Ruby's `\s`.
fn ruby_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r')
}

/// `source.match(/=\s*(\S+)/)&.captures&.first || ''`: the leftmost `=`
/// whose following whitespace run is followed by a non-space, and the
/// non-space run there. (A CRLF in the raw bytes is one `"\n"` upstream;
/// both are whitespace, so the capture is the same.)
fn rest_after_equals(src: &[u8]) -> &[u8] {
    for (i, &b) in src.iter().enumerate() {
        if b != b'=' {
            continue;
        }
        let mut j = i + 1;
        while j < src.len() && ruby_space(src[j]) {
            j += 1;
        }
        let k = j + src[j..].iter().take_while(|&&c| !ruby_space(c)).count();
        if k > j {
            return &src[j..k];
        }
    }
    &[]
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_optional_parameter_node(&mut self, node: &OptionalParameterNode<'pr>) {
        self.on_optarg(node);
        ruby_prism::visit_optional_parameter_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rest_after_equals_matches_ruby() {
        assert_eq!(rest_after_equals(b" = "), b"");
        assert_eq!(rest_after_equals(b"="), b"");
        assert_eq!(rest_after_equals(b" =\\\n "), b"\\");
        assert_eq!(rest_after_equals(b" = # a=b\n "), b"#");
        assert_eq!(rest_after_equals(b" \\\n= "), b"");
    }
}
