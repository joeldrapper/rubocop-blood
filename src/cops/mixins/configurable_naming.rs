//! Upstream's `ConfigurableNaming` (`lib/rubocop/cop/mixin/configurable_naming.rb`)
//! with the `EnforcedStyle` lookup of `ConfigurableEnforcedStyle#style`.
//!
//! `FORMATS` are two anchored regexps, matched here by hand:
//!
//! * `snake_case`: `/^@{0,2}[\d[[:lower:]]_]+[!?=]?$/`
//! * `camelCase`: `/^@{0,2}(?:_|_?[[[:lower:]]][\d[[:lower:]][[:upper:]]]*)[!?=]?$/`
//!
//! `\d` is ASCII only in Ruby; `[[:lower:]]`/`[[:upper:]]` are Unicode's
//! `Lowercase`/`Uppercase` properties on a UTF-8 name (`char::is_lowercase`
//! and `char::is_uppercase`), so `変数` (a `Lo` letter) is neither style.
//! `^`/`$` are line anchors, but an identifier never holds a newline.

use crate::config::CopConfig;
use crate::config::Value;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NamingStyle {
    SnakeCase,
    CamelCase,
}

impl NamingStyle {
    /// `ConfigurableEnforcedStyle#style`, restricted to the `FORMATS` keys:
    /// upstream raises `Unknown style` for a style missing from
    /// `SupportedStyles` and `KeyError` for one `FORMATS` lacks, so both are
    /// `Err` (the bridge reproduces the error).
    pub fn from_config(cop_config: &CopConfig) -> Result<NamingStyle, String> {
        let style = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) | Some(Value::Sym(s)) => s.as_str(),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a.iter().any(|v| match v {
                Value::Str(s) | Value::Sym(s) => s == style,
                _ => false,
            }),
            _ => false,
        };
        if !supported {
            return Err(format!("EnforcedStyle {style} is not a supported style"));
        }
        match style {
            "snake_case" => Ok(NamingStyle::SnakeCase),
            "camelCase" => Ok(NamingStyle::CamelCase),
            _ => Err(format!("no format for EnforcedStyle {style}")),
        }
    }

    /// The style's name, as `%<style>s` formats it.
    pub fn name(self) -> &'static str {
        match self {
            NamingStyle::SnakeCase => "snake_case",
            NamingStyle::CamelCase => "camelCase",
        }
    }

    /// `name.match?(FORMATS.fetch(style))`.
    pub fn matches(self, name: &str) -> bool {
        // `@{0,2}`: the classes after it never match `@`, so the only way
        // through is to take every leading `@`, and at most two of them.
        let body = name.trim_start_matches('@');
        if name.len() - body.len() > 2 {
            return false;
        }
        // `[!?=]?$`: the classes before it never match these either.
        let body = body.strip_suffix(['!', '?', '=']).unwrap_or(body);
        match self {
            NamingStyle::SnakeCase => {
                !body.is_empty()
                    && body
                        .chars()
                        .all(|c| c.is_ascii_digit() || c == '_' || c.is_lowercase())
            }
            NamingStyle::CamelCase => {
                if body == "_" {
                    return true;
                }
                let rest = body.strip_prefix('_').unwrap_or(body);
                let mut chars = rest.chars();
                chars.next().is_some_and(char::is_lowercase)
                    && chars.all(|c| c.is_ascii_digit() || c.is_lowercase() || c.is_uppercase())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::NamingStyle::*;

    #[test]
    fn formats() {
        for (name, snake, camel) in [
            ("foo_bar", true, false),
            ("fooBar", false, true),
            ("foo", true, true),
            ("_", true, true),
            ("_1", true, false),
            ("__x", true, false),
            ("_aB", false, true),
            ("@foo", true, true),
            ("@@foo_bar", true, false),
            ("@@@foo", false, false),
            ("foo?", true, true),
            ("foo?!", false, false),
            ("@", false, false),
            ("éa", true, true),
            ("aÉ", false, true),
            ("変数", false, false),
            ("a１", false, false),
            ("Foo", false, false),
        ] {
            assert_eq!(SnakeCase.matches(name), snake, "{name} snake_case");
            assert_eq!(CamelCase.matches(name), camel, "{name} camelCase");
        }
    }
}
