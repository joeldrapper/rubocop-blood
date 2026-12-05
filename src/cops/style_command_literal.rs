//! `Style/CommandLiteral`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every non-heredoc `xstr` node: Prism's
//! `XStringNode` and `InterpolatedXStringNode` whose opening is not `<<`.
//! The "contains a backtick" test looks at the literal's *source* between
//! `loc.begin` and `loc.end` (so an escaped `` \` `` or a nested command
//! inside `#{}` counts), and `single_line?`/`multiline?` compare the first
//! and last lines of the whole expression.
//!
//! The correction replaces `loc.begin` and `loc.end`; it is empty (the
//! offense is then not correctable) when the body contains a backtick. The
//! `%x` delimiters come from `Style/PercentLiteralDelimiters`'
//! `PreferredDelimiters` (`%x`, else `default`), `chars` of the string:
//! upstream joins the first two characters (a missing one is `''`).

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/CommandLiteral";

const MSG_USE_BACKTICKS: &str = "Use backticks around command string.";
const MSG_USE_PERCENT_X: &str = "Use `%x` around command string.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&CommandLiteral),
    notes: "verified 12-05, all 3 EnforcedStyles native, 0 diffs: spec corpus + default/* + src/* copdiff, 5-repo difftest, spec suite (79), autocorrect -a/-A on repos + mini corpus, stress of every EnforcedStyle x AllowInnerBackticks (true/false/nil/string) x PreferredDelimiters `%x`/default (brackets, 1/0/3 chars, nil/false `%x`) under Ruby 2.7/3.4 and both parser engines, edge files (CRLF, Shift_JIS backtick trail bytes, binary, heredocs, nested/escaped backticks, interpolation, line continuations, numbered/it blocks, `&.`); an EnforcedStyle outside SupportedStyles, or a Style/PercentLiteralDelimiters PreferredDelimiters that is not a hash with an ASCII string for `%x`/`default`, goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct CommandLiteral;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Backticks,
    Mixed,
    PercentX,
}

struct Settings {
    style: Style,
    allow_inner_backticks: bool,
    /// `['%x', ''].zip(preferred_delimiter).map(&:join)`.
    percent_open: Vec<u8>,
    percent_close: Vec<u8>,
}

impl super::NativeCop for CommandLiteral {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = match cop_config.get("EnforcedStyle").and_then(|v| v.as_str()) {
            Some(s) => s,
            None => return Err("unsupported EnforcedStyle".into()),
        };
        let style = match name {
            "backticks" => Style::Backticks,
            "mixed" => Style::Mixed,
            "percent_x" => Style::PercentX,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises for a style missing from
        // `SupportedStyles`; let the bridge reproduce that.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        let allow_inner_backticks = cop_config
            .get("AllowInnerBackticks")
            .is_some_and(Value::truthy);
        // `config.for_cop('Style/PercentLiteralDelimiters')['PreferredDelimiters']`,
        // read in the corrector block (which runs for every offense).
        let pld = config.for_cop_owned("Style/PercentLiteralDelimiters");
        let Some(Value::Hash(h)) = pld.get("PreferredDelimiters") else {
            return Err("PreferredDelimiters is not a hash".into());
        };
        let get = |k: &str| h.get(&Value::Str(k.to_string()));
        let delim = match get("%x") {
            Some(v) if v.truthy() => Some(v),
            _ => get("default"),
        };
        let Some(Value::Str(delim)) = delim else {
            return Err("PreferredDelimiters for %x is not a string".into());
        };
        if !delim.is_ascii() {
            return Err(format!("unsupported PreferredDelimiters {delim:?}"));
        }
        let d = delim.as_bytes();
        let mut percent_open = b"%x".to_vec();
        percent_open.extend(d.first());
        let percent_close = d.get(1).map(|c| vec![*c]).unwrap_or_default();
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Settings {
            style,
            allow_inner_backticks,
            percent_open,
            percent_close,
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            src: file.source,
            cfg: self,
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    src: &'a SourceFile,
    cfg: &'a Settings,
    offenses: Vec<Offense>,
    /// `Cop::Base#add_offense` drops a second offense at a reported range.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_> {
    fn on_xstr(&mut self, expr: &Location<'_>, open: &Location<'_>, close: &Location<'_>) {
        let raw = &self.src.raw;
        let (ob, oe) = ((open.start() as usize), (open.end() as usize));
        let (cb, ce) = ((close.start() as usize), (close.end() as usize));
        let (begin, end) = ((expr.start() as usize), (expr.end() as usize));
        // `node.heredoc?`
        if raw[ob..oe].starts_with(b"<<") {
            return;
        }
        let backtick_literal = &raw[ob..oe] == b"`";
        // `node_body(node).include?('`')`, on the UTF-8 source.
        let contains_backtick = self.src.text(oe, cb).contains('`');
        let disallowed = !self.cfg.allow_inner_backticks && contains_backtick;
        let multiline = raw[begin..end].contains(&b'\n');
        let (allowed, message) = if backtick_literal {
            let allowed = match self.cfg.style {
                Style::Backticks => !disallowed,
                Style::Mixed => !multiline && !disallowed,
                Style::PercentX => false,
            };
            (allowed, MSG_USE_PERCENT_X)
        } else {
            let allowed = match self.cfg.style {
                Style::Backticks => disallowed,
                Style::Mixed => multiline || disallowed,
                Style::PercentX => true,
            };
            (allowed, MSG_USE_BACKTICKS)
        };
        if allowed || !self.seen.insert((begin, end)) {
            return;
        }
        let edits = if contains_backtick {
            vec![]
        } else {
            let (o, c) = if backtick_literal {
                (
                    self.cfg.percent_open.clone(),
                    self.cfg.percent_close.clone(),
                )
            } else {
                (b"`".to_vec(), b"`".to_vec())
            };
            vec![
                Edit {
                    begin: ob,
                    end: oe,
                    replacement: o,
                    replacement_json: None,
                },
                Edit {
                    begin: cb,
                    end: ce,
                    replacement: c,
                    replacement_json: None,
                },
            ]
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.on_xstr(&node.location(), &node.opening_loc(), &node.closing_loc());
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.on_xstr(&node.location(), &node.opening_loc(), &node.closing_loc());
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}
