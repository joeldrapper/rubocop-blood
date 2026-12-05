//! `Lint/Syntax`: the parser's syntax errors as offenses.
//!
//! Upstream's cop only acts on a file its parser rejects, where no other
//! cop runs (`Commissioner#investigate` calls `on_other_file` instead of
//! walking the AST), so this is not a [`super::NativeCop`]: the runner
//! (`src/runner/inspect.rs`) asks [`prism_offenses`] for the offenses of a
//! file Prism rejects at the target version, and the file then skips the
//! bridge. That covers targets upstream parses with Prism (3.3 and later):
//! `Prism::Translation::Parser#error_diagnostic` (prism 2.1.0, the
//! `parser_prism` engine) or `RuboCop::AST::PrismParser#error_diagnostic`
//! (rubocop-ast 1.53.0, the `prism` engine; the same mapping) turns each
//! Prism error into a Parser diagnostic, and
//! `Lint::Syntax#add_offense_from_diagnostic` reports it. Everything else
//! stays in the bridge: Parser-gem targets (below 3.3), a file Prism
//! accepts but the AST builder rejects (an invalid regexp), an encoding
//! error (`parser_error`), and any error [`prism_offenses`] is not sure of.

use crate::config::value::ruby_float_to_s;
use ruby_prism_sys::{
    pm_arena_free, pm_arena_new, pm_diagnostic_location, pm_diagnostic_message, pm_diagnostic_next,
    pm_diagnostic_type, pm_options_encoding_locked_set, pm_options_encoding_set, pm_options_free,
    pm_options_new, pm_options_partial_script_set, pm_options_version_set, pm_parse,
    pm_parser_errors_first, pm_parser_free, pm_parser_new,
};
use std::ffi::CStr;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Bridge,
    native: None,
    notes: "Native in the runner for Prism targets (3.3+) without an encoding magic comment; \
            Parser-gem targets and doubtful files use the bridge.",
};

/// One `Lint/Syntax` offense: a byte range into the parsed buffer and the
/// whole message (before annotation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxOffense {
    pub begin: usize,
    pub end: usize,
    pub message: String,
}

/// One Prism error: its type (`pm_diagnostic_type`), byte range and
/// message.
struct PrismError {
    kind: String,
    start: usize,
    len: usize,
    message: Vec<u8>,
}

/// The `version:` option upstream passes to Prism for a target Ruby
/// version (`Prism::Translation::Parser#convert_for_prism`,
/// `PrismParser::PRISM_VERSIONS`), as `pm_options_version_set` reads it.
fn prism_version_name(version: ruby_prism::Version) -> Option<&'static str> {
    #[allow(deprecated)]
    Some(match version {
        ruby_prism::Version::CRuby3_3 => "3.3.1",
        ruby_prism::Version::CRuby3_4 => "3.4.0",
        ruby_prism::Version::CRuby3_5 | ruby_prism::Version::CRuby4_0 => "4.0.0",
        ruby_prism::Version::CRuby4_1 => "4.1.0",
        ruby_prism::Version::Latest => return None,
    })
}

/// Prism's errors for `buffer`, parsed with upstream's options
/// (`prism_options`: the version, `partial_script: true`, and
/// `encoding: false`, which keeps UTF-8 whatever a magic comment says).
fn prism_errors(buffer: &[u8], version: &str) -> Vec<PrismError> {
    let mut out = vec![];
    // SAFETY: the parser borrows `buffer` and `options` until it is freed
    // below; every diagnostic pointer is read before that.
    unsafe {
        let options = pm_options_new();
        pm_options_version_set(options, version.as_ptr().cast(), version.len());
        pm_options_partial_script_set(options, true);
        pm_options_encoding_set(options, c"UTF-8".as_ptr());
        pm_options_encoding_locked_set(options, true);
        let arena = pm_arena_new();
        let parser = pm_parser_new(arena, buffer.as_ptr(), buffer.len(), options);
        pm_parse(parser);
        let mut d = pm_parser_errors_first(parser);
        while !d.is_null() {
            let loc = pm_diagnostic_location(d);
            out.push(PrismError {
                kind: CStr::from_ptr(pm_diagnostic_type(d))
                    .to_string_lossy()
                    .into_owned(),
                start: loc.start as usize,
                len: loc.length as usize,
                message: CStr::from_ptr(pm_diagnostic_message(d)).to_bytes().to_vec(),
            });
            d = pm_diagnostic_next(d);
        }
        pm_parser_free(parser);
        pm_arena_free(arena);
        pm_options_free(options);
    }
    out
}

/// Whether `i` is where a character of the UTF-8 `buffer` starts (or its
/// end): Prism counts in bytes, Parser in characters, and an offset inside
/// a character has no exact counterpart.
fn boundary(buffer: &[u8], i: usize) -> bool {
    i == buffer.len() || (i < buffer.len() && (buffer[i] & 0xC0) != 0x80)
}

/// The offenses upstream's `Lint/Syntax` reports for `buffer` (Parser's
/// `Buffer#source`: valid UTF-8, LF line endings, no encoding magic
/// comment) when Prism parses it at `version` for the target Ruby
/// `ruby_version`, in the order it adds them. `Some(vec![])` when Prism
/// finds no error (the file may still be invalid for upstream: see the
/// module doc); `None` when an error might come out differently upstream.
pub fn prism_offenses(
    buffer: &[u8],
    version: ruby_prism::Version,
    ruby_version: f64,
) -> Option<Vec<SyntaxOffense>> {
    let errors = prism_errors(buffer, prism_version_name(version)?);
    let suffix = format!(
        "\n(Using Ruby {} parser; configure using `TargetRubyVersion` parameter, under `AllCops`)",
        ruby_float_to_s(ruby_version)
    );
    let mut out: Vec<SyntaxOffense> = vec![];
    for e in errors {
        let (begin, end, message) = diagnostic(buffer, &e)?;
        let (begin, end) = diagnostic_location(buffer, begin, end);
        // `add_offense` drops an offense at a range the cop already
        // reported, whatever its message.
        if out.iter().any(|o| o.begin == begin && o.end == end) {
            continue;
        }
        out.push(SyntaxOffense {
            begin,
            end,
            message: message + &suffix,
        });
    }
    Some(out)
}

/// `error_diagnostic`: the diagnostic's range and message. `None` for an
/// error whose range does not fall on characters or runs past the source,
/// or whose text is not UTF-8.
fn diagnostic(buffer: &[u8], e: &PrismError) -> Option<(usize, usize, String)> {
    let mut len = e.len;
    let fixed = |m: &str| Some(m.to_string());
    // The slice of the (possibly widened) location, `Location#slice`.
    let slice = |len: usize| -> Option<String> {
        std::str::from_utf8(buffer.get(e.start..e.start + len)?)
            .ok()
            .map(String::from)
    };
    let message = match e.kind.as_str() {
        "argument_block_multi" => fixed("both block argument and literal block are passed"),
        "argument_formal_constant" => fixed("formal argument cannot be a constant"),
        "argument_formal_class" => fixed("formal argument cannot be a class variable"),
        "argument_formal_global" => fixed("formal argument cannot be a global variable"),
        "argument_formal_ivar" => fixed("formal argument cannot be an instance variable"),
        "argument_no_forwarding_amp" => fixed("no anonymous block parameter"),
        "argument_no_forwarding_star" => fixed("no anonymous rest parameter"),
        "argument_no_forwarding_star_star" => fixed("no anonymous keyword rest parameter"),
        "begin_lonely_else" => {
            len = 4;
            fixed("else without rescue is useless")
        }
        "class_name" | "module_name" => fixed("class or module name must be a constant literal"),
        "class_in_method" => fixed("class definition in method body"),
        "def_endless_setter" => {
            fixed("setter method cannot be defined in an endless method definition")
        }
        "embdoc_term" => {
            fixed("embedded document meets end of file (and they embark on a romantic journey)")
        }
        "incomplete_variable_class" | "incomplete_variable_class_3_3" => {
            len += 1;
            slice(len).map(|s| format!("`{s}' is not allowed as a class variable name"))
        }
        "incomplete_variable_instance" | "incomplete_variable_instance_3_3" => {
            len += 1;
            slice(len).map(|s| format!("`{s}' is not allowed as an instance variable name"))
        }
        "invalid_variable_global" | "invalid_variable_global_3_3" => {
            slice(len).map(|s| format!("`{s}' is not allowed as a global variable name"))
        }
        "module_in_method" => fixed("module definition in method body"),
        "numbered_parameter_ordinary" => fixed("ordinary parameter is defined"),
        "numbered_parameter_outer_scope" => {
            fixed("numbered parameter is already used in an outer scope")
        }
        "parameter_circular" => slice(len).map(|s| format!("circular argument reference {s}")),
        "parameter_name_repeat" => fixed("duplicate argument name"),
        "parameter_numbered_reserved" => {
            slice(len).map(|s| format!("{s} is reserved for numbered parameter"))
        }
        // `location.slice[1..]`: nil (formatted as "") for an empty slice.
        "regexp_unknown_options" => slice(len).map(|s| {
            let rest = s.char_indices().nth(1).map_or("", |(i, _)| &s[i..]);
            format!("unknown regexp options: {rest}")
        }),
        "singleton_for_literals" => fixed("cannot define a singleton method for a literal"),
        "string_literal_eof" => fixed("unterminated string meets end of file"),
        "unexpected_token_ignore" => slice(len).map(|s| format!("unexpected token {s}")),
        "write_target_in_method" => fixed("dynamic constant assignment"),
        _ => String::from_utf8(e.message.clone()).ok(),
    }?;
    let end = e.start + len;
    if end > buffer.len() || !boundary(buffer, e.start) || !boundary(buffer, end) {
        return None;
    }
    Some((e.start, end, message))
}

/// `Lint::Syntax#diagnostic_location`: an empty range grows to the
/// character after it, or at the end of the source to the one before.
fn diagnostic_location(buffer: &[u8], begin: usize, end: usize) -> (usize, usize) {
    if begin != end {
        return (begin, end);
    }
    if end < buffer.len() {
        let mut next = end + 1;
        while !boundary(buffer, next) {
            next += 1;
        }
        (begin, next)
    } else if begin > 0 {
        let mut prev = begin - 1;
        while !boundary(buffer, prev) {
            prev -= 1;
        }
        (prev, end)
    } else {
        (begin, end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offenses(src: &str, version: ruby_prism::Version) -> Vec<(usize, usize, String)> {
        prism_offenses(src.as_bytes(), version, 3.4)
            .unwrap()
            .into_iter()
            .map(|o| {
                (
                    o.begin,
                    o.end,
                    o.message.lines().next().unwrap().to_string(),
                )
            })
            .collect()
    }

    #[test]
    fn maps_errors_to_parser_messages() {
        let v = ruby_prism::Version::CRuby3_4;
        assert_eq!(offenses("x = 1\n", v), vec![]);
        assert_eq!(
            offenses("def foo(A); end\n", v),
            vec![(8, 9, "formal argument cannot be a constant".to_string())]
        );
        assert_eq!(
            offenses("@@1\n", v),
            vec![
                (
                    0,
                    3,
                    "`@@1' is not allowed as a class variable name".to_string()
                ),
                (
                    2,
                    3,
                    "unexpected integer, expecting end-of-input".to_string()
                ),
            ]
        );
    }

    #[test]
    fn suffix_names_the_target() {
        let o = prism_offenses(b"def foo(A); end\n", ruby_prism::Version::CRuby4_0, 4.0).unwrap();
        assert!(o[0].message.ends_with(
            "\n(Using Ruby 4.0 parser; configure using `TargetRubyVersion` parameter, under `AllCops`)"
        ));
    }

    #[test]
    fn widens_empty_ranges() {
        assert_eq!(diagnostic_location(b"ab", 1, 1), (1, 2));
        assert_eq!(diagnostic_location("aé".as_bytes(), 1, 1), (1, 3));
        assert_eq!(diagnostic_location("aé".as_bytes(), 3, 3), (1, 3));
        assert_eq!(diagnostic_location(b"", 0, 0), (0, 0));
    }
}
