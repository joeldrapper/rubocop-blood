//! `Style/DisableCopsWithinSourceCodeDirective`: `# rubocop:` directives in
//! the source.
//!
//! There is no AST work: upstream walks `processed_source.comments` and
//! parses each with `DirectiveComment`, which `src/directives` ports (its
//! `DIRECTIVE_COMMENT_REGEXP` and Parser's comment list). Whether this cop's
//! own offenses are disabled (a directive naming it, `all` or `Style`, and
//! the `Enabled: true` exception) is the runner's business, as upstream's
//! `CommentConfig`.
//!
//! The corrections are upstream's string surgery, reproduced by hand since
//! the `regex` crate has no look-ahead:
//!
//! - `remove_signed_args`: `range.source.gsub(/\s+[+-]#{names}(?!\S)/, '')`;
//! - `remove_cops`: `comment.text.sub(/#{names},?\s*/, '').sub(/,\s*$/, '')`,
//!   whose first `sub` removes the first occurrence of a name anywhere in the
//!   comment (in prose before the directive, or inside a longer cop name),
//!   as upstream does.
//!
//! Configuration values are read the way upstream's `Array(...)`, `Set#any?`
//! and `include?` read them: only string entries can match a name or mode.

use crate::config::{Config, CopConfig, Value};
use crate::cops::{ConfiguredCop, FileContext, NativeCop, util};
use crate::directives::{self, Comment, DirectiveComment};
use crate::offense::{Edit, Offense, Severity};
use std::collections::HashMap;

pub const COP_NAME: &str = "Style/DisableCopsWithinSourceCodeDirective";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DisableCopsWithinSourceCodeDirective),
    notes: "0 diffs: spec corpus (12 configs), 13 scratch configs (AllowedCops incl. departments/non-strings/scalar, DisallowedCops, AllowedDirectives, AllowWithReason, AllowTrailingComment false/nil), default+src corpora, repos, full spec suite; -a/-A 0 diffs on repos, mini spec corpus and scratch; upstream's `sub` quirk (first occurrence anywhere in the comment) reproduced",
};

const MSG: &str = "RuboCop disable/enable directives are not permitted.";
const MSG_MISSING_REASON: &str =
    "RuboCop disable directives without a `--` justification comment are not permitted.";

pub struct DisableCopsWithinSourceCodeDirective;

struct Cfg {
    /// `AllowedCops`: its string entries, and whether any entry is truthy
    /// (`any_cops_allowed?`).
    allowed: Vec<String>,
    any_allowed: bool,
    /// `DisallowedCops`, likewise (`disallowed_cops_config.any?`).
    disallowed: Vec<String>,
    any_disallowed: bool,
    /// `AllowedDirectives`: the string entries (modes are strings).
    allowed_directives: Vec<String>,
    /// `allow_with_reason?` (`AllowTrailingComment` when not nil, else
    /// `AllowWithReason`), as a truth value.
    allow_with_reason: bool,
}

fn string_entries(v: Option<&Value>) -> (Vec<String>, bool) {
    let items = v.map(Value::to_array).unwrap_or_default();
    let any = items.iter().any(Value::truthy);
    let strings = items
        .iter()
        .filter_map(|i| i.as_str().map(str::to_string))
        .collect();
    (strings, any)
}

impl NativeCop for DisableCopsWithinSourceCodeDirective {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String> {
        let (allowed, any_allowed) = string_entries(cop_config.get("AllowedCops"));
        let (disallowed, any_disallowed) = string_entries(cop_config.get("DisallowedCops"));
        let (allowed_directives, _) = string_entries(cop_config.get("AllowedDirectives"));
        let allow_with_reason = match cop_config.get("AllowTrailingComment") {
            Some(v) if !v.is_nil() => v.truthy(),
            _ => cop_config.get("AllowWithReason").is_some_and(Value::truthy),
        };
        Ok(Box::new(Cfg {
            allowed,
            any_allowed,
            disallowed,
            any_disallowed,
            allowed_directives,
            allow_with_reason,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `listed?`: the name itself or its department is listed.
fn listed(names: &[String], cop: &str) -> bool {
    // `''.split('/').first` is nil, which no string entry equals.
    let dept = cop.split('/').next().filter(|d| !d.is_empty());
    names.iter().any(|n| n == cop || Some(n.as_str()) == dept)
}

impl ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw;
        let comments = directives::comments(file.parse);
        let parsed: Vec<DirectiveComment> = comments
            .iter()
            .map(|c| DirectiveComment::new(Some(*c), c.text(src).to_vec(), 0))
            .collect();
        let mut pops: Option<HashMap<usize, Comment>> = None;
        let mut out = vec![];
        for (i, d) in parsed.iter().enumerate() {
            if self.ignored(d) {
                continue;
            }
            let directive_cops = directive_cops(d);
            let disallowed = self.compute_disallowed_cops(&directive_cops);
            if disallowed.is_empty() {
                continue;
            }
            let c = comments[i];
            let edits = (!self.allow_with_reason).then(|| {
                if directive_cops.len() == disallowed.len() {
                    let mut edits = vec![edit(c.begin, c.end, vec![])];
                    if d.push() {
                        let pops = pops.get_or_insert_with(|| pair_pushes_with_pops(&parsed));
                        if let Some(pop) = pops.get(&i) {
                            edits.push(edit(pop.begin, pop.end, vec![]));
                        }
                    }
                    edits
                } else if signed_args(d) {
                    let (b, e) = d.range().unwrap_or((c.begin, c.begin));
                    vec![edit(b, e, remove_signed_args(&src[b..e], &disallowed))]
                } else {
                    vec![edit(c.begin, c.end, remove_cops(&d.text, &disallowed))]
                }
            });
            out.push(util::offense(
                COP_NAME,
                Severity::Convention,
                self.offense_message(&disallowed),
                c.begin,
                c.end,
                edits,
            ));
        }
        out
    }
}

impl Cfg {
    /// `ignored?`
    fn ignored(&self, d: &DirectiveComment) -> bool {
        if self.exempt_mode(d) {
            return true;
        }
        self.allow_with_reason && (d.reason().is_some() || d.enabled())
    }

    /// `exempt_mode?`: `allowed_directives.include?(directive.mode)`. A
    /// comment without a mode never has cops, so a nil entry is moot.
    fn exempt_mode(&self, d: &DirectiveComment) -> bool {
        let Some(mode) = d.mode_str() else {
            return false;
        };
        self.allowed_directives.iter().any(|m| m == mode)
    }

    /// `compute_disallowed_cops`
    fn compute_disallowed_cops(&self, directive_cops: &[String]) -> Vec<String> {
        if self.any_disallowed {
            if directive_cops.iter().any(|c| c == "all") {
                return directive_cops.to_vec();
            }
            let mut uniq: Vec<String> = vec![];
            for c in directive_cops {
                if !uniq.contains(c) {
                    uniq.push(c.clone());
                }
            }
            uniq.retain(|c| listed(&self.disallowed, c));
            uniq
        } else {
            directive_cops
                .iter()
                .filter(|c| !(*c != "all" && listed(&self.allowed, c)))
                .cloned()
                .collect()
        }
    }

    /// `offense_message`
    fn offense_message(&self, disallowed: &[String]) -> String {
        if self.allow_with_reason {
            MSG_MISSING_REASON.to_string()
        } else if self.any_allowed || self.any_disallowed {
            format!(
                "RuboCop disable/enable directives for `{}` are not permitted.",
                disallowed.join("`, `")
            )
        } else {
            MSG.to_string()
        }
    }
}

trait ModeStr {
    fn mode_str(&self) -> Option<&'static str>;
}

impl ModeStr for DirectiveComment {
    /// `directive.mode`, the mode as upstream's string.
    fn mode_str(&self) -> Option<&'static str> {
        use directives::Mode::*;
        Some(match self.mode? {
            Disable => "disable",
            Enable => "enable",
            Todo => "todo",
            Push => "push",
            Pop => "pop",
            DisableNext => "disable-next",
            TodoNext => "todo-next",
            EnableNext => "enable-next",
            Next => "next",
        })
    }
}

fn edit(begin: usize, end: usize, replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

/// `signed_args?`
fn signed_args(d: &DirectiveComment) -> bool {
    d.push() || d.next()
}

/// `directive_cops`
fn directive_cops(d: &DirectiveComment) -> Vec<String> {
    if signed_args(d) {
        return d.signed_args().into_iter().flat_map(|(_, v)| v).collect();
    }
    let Some(cops) = &d.cops else {
        return vec![];
    };
    // `split(',')` drops trailing empty fields; `strip` also removes NUL.
    let mut parts: Vec<String> = cops
        .split(',')
        .map(|p| p.trim_matches(|c: char| c.is_ascii() && is_strippable(c as u8)))
        .map(str::to_string)
        .collect();
    while parts.last().is_some_and(String::is_empty) {
        parts.pop();
    }
    parts
}

/// `pair_pushes_with_pops`: each `push` (by comment index) with the `pop`
/// that closes it.
fn pair_pushes_with_pops(parsed: &[DirectiveComment]) -> HashMap<usize, Comment> {
    let mut pushes = vec![];
    let mut pairs = HashMap::new();
    for (i, d) in parsed.iter().enumerate() {
        if d.push() {
            pushes.push(i);
        } else if d.pop()
            && let (Some(push), Some(c)) = (pushes.pop(), d.comment)
        {
            pairs.insert(push, c);
        }
    }
    pairs
}

/// Ruby's `\s` (ASCII).
fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

fn is_strippable(b: u8) -> bool {
    is_space(b) || b == 0
}

/// `source.gsub(/\s+[+-]#{Regexp.union(names)}(?!\S)/, '')`.
pub fn remove_signed_args(source: &[u8], names: &[String]) -> Vec<u8> {
    let mut out = Vec::with_capacity(source.len());
    let mut i = 0;
    while i < source.len() {
        if is_space(source[i]) {
            // The leftmost match starts at the start of a whitespace run, and
            // `\s+` must take all of it to reach the sign.
            let mut j = i;
            while j < source.len() && is_space(source[j]) {
                j += 1;
            }
            if j < source.len() && matches!(source[j], b'+' | b'-') {
                let rest = &source[j + 1..];
                let matched = names.iter().any(|n| {
                    rest.starts_with(n.as_bytes()) && rest.get(n.len()).is_none_or(|b| is_space(*b))
                });
                if matched {
                    let tok = rest.iter().take_while(|b| !is_space(**b)).count();
                    i = j + 1 + tok;
                    continue;
                }
            }
            out.extend_from_slice(&source[i..j]);
            i = j;
        } else {
            out.push(source[i]);
            i += 1;
        }
    }
    out
}

/// `text.sub(/#{Regexp.union(names)},?\s*/, '').sub(/,\s*$/, '')`.
pub fn remove_cops(text: &[u8], names: &[String]) -> Vec<u8> {
    let mut t = text.to_vec();
    let first = (0..t.len()).find_map(|s| {
        names
            .iter()
            .find(|n| t[s..].starts_with(n.as_bytes()))
            .map(|n| (s, s + n.len()))
    });
    if let Some((s, mut e)) = first {
        if t.get(e) == Some(&b',') {
            e += 1;
        }
        while e < t.len() && is_space(t[e]) {
            e += 1;
        }
        t.drain(s..e);
    }
    // `/,\s*$/`: the leftmost comma followed by whitespace up to an end of
    // line; `\s*` is greedy, so it backtracks to the last such position.
    for p in 0..t.len() {
        if t[p] != b',' {
            continue;
        }
        let mut run_end = p + 1;
        while run_end < t.len() && is_space(t[run_end]) {
            run_end += 1;
        }
        let end = if run_end == t.len() {
            Some(run_end)
        } else {
            (p + 1..run_end).rev().find(|q| t[*q] == b'\n')
        };
        if let Some(end) = end {
            t.drain(p..end);
            break;
        }
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(n: &[&str]) -> Vec<String> {
        n.iter().map(|s| s.to_string()).collect()
    }

    fn s(v: Vec<u8>) -> String {
        String::from_utf8(v).unwrap()
    }

    #[test]
    fn remove_cops_like_upstream() {
        let r = remove_cops(
            b"# rubocop:disable Metrics/AbcSize, Layout/LineLength, Style/AndOr",
            &names(&["Layout/LineLength", "Style/AndOr"]),
        );
        assert_eq!(s(r), "# rubocop:disable Metrics/AbcSize, Style/AndOr");
        let r = remove_cops(b"# rubocop:disable A, B", &names(&["B"]));
        assert_eq!(s(r), "# rubocop:disable A");
        let r = remove_cops(
            b"# rubocop:disable Style/FooBar, Style/Foo",
            &names(&["Style/Foo"]),
        );
        assert_eq!(s(r), "# rubocop:disable Bar, Style/Foo");
        let r = remove_cops(
            b"=begin\nx,  \ny # rubocop:disable A\n=end\n",
            &names(&["Q"]),
        );
        assert_eq!(s(r), "=begin\nx\ny # rubocop:disable A\n=end\n");
    }

    #[test]
    fn remove_signed_args_like_upstream() {
        let r = remove_signed_args(
            b"# rubocop:push -Metrics/AbcSize -Layout/LineLength +Style/For",
            &names(&["Layout/LineLength", "Style/For"]),
        );
        assert_eq!(s(r), "# rubocop:push -Metrics/AbcSize");
        let r = remove_signed_args(b"# rubocop:push +A  -A +AB", &names(&["A"]));
        assert_eq!(s(r), "# rubocop:push +AB");
    }

    #[test]
    fn directive_cops_split() {
        let d = DirectiveComment::new(
            Some(Comment { begin: 0, end: 31 }),
            b"# rubocop:disable Ab/Cd , Ef/Gh".to_vec(),
            1,
        );
        assert_eq!(directive_cops(&d), names(&["Ab/Cd", "Ef/Gh"]));
        // Single-letter names do not match the directive regexp.
        let d = DirectiveComment::new(
            Some(Comment { begin: 0, end: 27 }),
            b"# rubocop:disable A/B , C/D".to_vec(),
            1,
        );
        assert!(directive_cops(&d).is_empty());
    }
}
