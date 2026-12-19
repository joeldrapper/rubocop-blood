//! `Style/RescueStandardError`, matched on Prism's AST.
//!
//! Upstream's `on_resbody` sees every Parser `resbody`; `RescueNode`'s
//! `rescue_modifier?` then drops the ones whose `loc.keyword` is a
//! `kRESCUE_MOD` token. In Prism the modifier form is its own node
//! (`RescueModifierNode`), so the resbodies left are exactly Prism's
//! `RescueNode`s (each clause of a `begin`/`def`/block/class body, chained
//! through `subsequent`), with `keyword_loc` as Parser's `loc.keyword`.
//!
//! * `explicit`: `(resbody nil? _ _)` is a clause without exceptions
//!   (`rescue` or `rescue => e`); the offense is the keyword and the
//!   correction `insert_after(keyword, ' StandardError')`.
//! * `implicit`: `(resbody (array (const {nil? cbase} :StandardError)) _ _)`
//!   is a clause whose only exception is `StandardError` or
//!   `::StandardError` (`ConstantReadNode`, or a `ConstantPathNode` without
//!   a parent; `(StandardError)` or `*[StandardError]` do not match). The
//!   rescue list's `array` spans its elements, so with one element it ends
//!   where the constant ends: the offense runs from the keyword to there, and
//!   the correction removes everything after the keyword up to there.

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, RescueNode};

pub const COP_NAME: &str = "Style/RescueStandardError";

const MSG_IMPLICIT: &str = "Omit the error class when rescuing `StandardError` by itself.";
const MSG_EXPLICIT: &str = "Avoid rescuing without specifying an error class.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RescueStandardError),
    notes: "0 diffs: spec corpus; src+default repos; EnforcedStyle implicit, Preview, TargetRubyVersion 3.4 (both styles) on default repos; ISO-8859-1/Shift_JIS LF/CRLF fixtures (offenses and -A output); difftest -a/-A on rails/mastodon/discourse and -A on the spec corpus",
};

pub struct RescueStandardError;

/// The style `ConfigurableEnforcedStyle#style` resolves to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    Implicit,
    Explicit,
    /// A style listed in `SupportedStyles` that the cop's `case` does not
    /// handle: upstream reports nothing.
    Other,
}

struct Configured {
    style: Style,
}

/// A `Symbol`/`String` config value as `to_sym` names it.
fn sym_name(v: &crate::config::value::Value) -> Option<&str> {
    use crate::config::value::Value;
    match v {
        Value::Str(s) | Value::Sym(s) => Some(s),
        _ => None,
    }
}

impl super::NativeCop for RescueStandardError {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `style`: `cop_config['EnforcedStyle'].to_sym`, raising unless it is
        // one of `cop_config['SupportedStyles'].map(&:to_sym)`. Anything
        // that would raise goes to the bridge, which raises the same way (on
        // the files that have a non-modifier `rescue`).
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym_name)
            .ok_or("EnforcedStyle is not a String or Symbol")?;
        let supported = cop_config
            .get("SupportedStyles")
            .and_then(|v| v.as_array())
            .ok_or("SupportedStyles is not an Array")?;
        let mut found = false;
        for s in supported {
            found |= sym_name(s).ok_or("SupportedStyles has a non-String element")? == style;
        }
        if !found {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style {
            "implicit" => Style::Implicit,
            "explicit" => Style::Explicit,
            _ => Style::Other,
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source.raw.len(), file.nodes(), self.style)
    }
}

pub fn check(len: usize, nodes: &super::nodes::NodeIndex<'_>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        len,
        style,
        offenses: vec![],
    };
    if style != Style::Other {
        for (_, node) in nodes.of(super::nodes::Kind::RescueNode) {
            v.on_resbody(&node.as_rescue_node().unwrap());
        }
    }
    v.offenses
}

struct Checker {
    len: usize,
    style: Style,
    offenses: Vec<Offense>,
}

/// `(const {nil? cbase} :StandardError)`.
fn standard_error_const(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_constant_read_node() {
        return c.name().as_slice() == b"StandardError";
    }
    if let Some(c) = node.as_constant_path_node() {
        return c.parent().is_none() && c.name().is_some_and(|n| n.as_slice() == b"StandardError");
    }
    false
}

impl Checker {
    fn on_resbody(&mut self, node: &RescueNode<'_>) {
        let kw = node.keyword_loc();
        let (kw_begin, kw_end) = (kw.start() as usize, kw.end() as usize);
        let exceptions = node.exceptions();
        match self.style {
            Style::Explicit if exceptions.iter().next().is_none() => {
                let mut corrector = Corrector::new(self.len);
                corrector
                    .insert_after(kw_begin, kw_end, " StandardError")
                    .expect("insertion after the rescue keyword");
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG_EXPLICIT.to_string(),
                    begin: kw_begin,
                    end: kw_end,
                    correctable: true,
                    corrector: Some(corrector),
                    ..Default::default()
                });
            }
            Style::Implicit => {
                let mut it = exceptions.iter();
                let (Some(error), None) = (it.next(), it.next()) else {
                    return;
                };
                if !standard_error_const(&error) {
                    return;
                }
                let error_end = error.location().end() as usize;
                self.offenses.push(Offense {
                    cop_name: COP_NAME.to_string(),
                    severity: Severity::Convention,
                    message: MSG_IMPLICIT.to_string(),
                    begin: kw_begin,
                    end: error_end,
                    correctable: true,
                    edits: vec![Edit {
                        begin: kw_end,
                        end: error_end,
                        replacement: vec![],
                        replacement_json: None,
                    }],
                    ..Default::default()
                });
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source)
    fn run(src: &str, style: Style) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offenses = check(
            src.len(),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            style,
        );
        offenses.sort_by_key(|o| o.begin);
        offenses
            .into_iter()
            .map(|o| {
                let fixed = match &o.corrector {
                    Some(c) => c.rewrite(src.as_bytes()),
                    None => {
                        let e = &o.edits[0];
                        let mut b = src.as_bytes()[..e.begin].to_vec();
                        b.extend_from_slice(&e.replacement);
                        b.extend_from_slice(&src.as_bytes()[e.end..]);
                        b
                    }
                };
                (
                    src[o.begin..o.end].to_string(),
                    o.message,
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect()
    }

    fn found(src: &str, style: Style) -> Vec<String> {
        run(src, style).into_iter().map(|(s, _, _)| s).collect()
    }

    #[test]
    fn explicit() {
        let s = Style::Explicit;
        assert_eq!(
            run("begin\n  foo\nrescue => e\n  bar\nend\n", s),
            vec![(
                "rescue".into(),
                MSG_EXPLICIT.into(),
                "begin\n  foo\nrescue StandardError => e\n  bar\nend\n".into()
            )]
        );
        assert_eq!(
            found("def a\nrescue\nrescue X\nrescue\nend\n", s),
            vec!["rescue", "rescue"]
        );
        assert_eq!(
            found("foo do\nrescue\nend\n-> do\nrescue\nend\n", s).len(),
            2
        );
        assert!(found("a rescue b\nx = (y rescue z)\ndef f = g rescue h\n", s).is_empty());
        assert!(found("begin\nrescue StandardError\nend\n", s).is_empty());
    }

    #[test]
    fn implicit() {
        let s = Style::Implicit;
        assert_eq!(
            run("begin\nrescue ::StandardError => e\nend\n", s),
            vec![(
                "rescue ::StandardError".into(),
                MSG_IMPLICIT.into(),
                "begin\nrescue => e\nend\n".into()
            )]
        );
        assert_eq!(
            found(
                "begin\nrescue StandardError\nrescue \\\n StandardError then 1\nend\n",
                s
            ),
            vec!["rescue StandardError", "rescue \\\n StandardError"]
        );
        assert!(
            found(
                "begin\nrescue\nrescue StandardError, X\nrescue A::StandardError\nrescue (StandardError)\nrescue *[StandardError]\nend\n",
                s
            )
            .is_empty()
        );
        assert!(found("a rescue StandardError\n", s).is_empty());
    }
}
