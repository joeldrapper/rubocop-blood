//! `Style/RedundantRegexpConstructor`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `on_csend`),
//! `(send (const {nil? cbase} :Regexp) {:new :compile} $(regexp _* (regopt _*)))`:
//! a plain (not `&.`) `Regexp.new`/`Regexp.compile` call on `Regexp` or
//! `::Regexp` whose only Parser argument is a regexp literal (a `&blk`
//! counts as a second argument; a literal block does not, it wraps the
//! send). The offense covers the Parser `send` node (without a literal
//! block) with ``Remove the redundant `Regexp.<method>`.``, and the
//! correction replaces it with the regexp literal's source.
//!
//! The correction is skipped (an empty corrector, so the offense is not
//! correctable) when `ambiguous_slash_regexp?` holds: the literal is
//! `/.../`, its `content` (Parser's `str` children's values joined) starts
//! with ASCII whitespace or `=`, and some `send`/`csend` ancestor is a
//! command (arguments, no `)` end, not an operator method, not a setter)
//! whose first argument begins where the `Regexp.new` call begins.
//!
//! Parser's regexp `str` values are the source text (escapes kept, even
//! the ones that are whitespace), except that a backslash-newline is
//! dropped, so `/\<newline> a/` has content starting with a space;
//! [`content_starts_ambiguous`] reproduces that for the first character.
//! Interpolations are not `str` children, so `/#{x} a/` counts too.

use super::util::{is_global_const, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/RedundantRegexpConstructor";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantRegexpConstructor),
    notes: "Verified 0 diffs: copdiff spec dir, 5 default repos, src/ variant, edge files (CRLF, BOM, binary/Shift_JIS/EUC-JP/Latin-1, \
            heredocs, comments, &., blocks, ambiguous `/ a/`, Ruby 2.7/3.4); -a/-A on spec dir, rails/mastodon/sinatra, discourse variant, edge",
};

pub struct RedundantRegexpConstructor;

struct Cfg;

impl super::NativeCop for RedundantRegexpConstructor {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            source: file.source,
            command_first_args: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'s> {
    source: &'s crate::source::SourceFile,
    /// Start offsets of the first Parser argument of each enclosing call
    /// that is a command (`command?` upstream).
    command_first_args: Vec<usize>,
    offenses: Vec<Offense>,
}

const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// `command?(call)` upstream: the start of the call's first Parser
/// argument when it is a command, else `None`.
fn command_first_arg(call: &CallNode<'_>) -> Option<usize> {
    let first = match call.arguments() {
        Some(a) => a
            .arguments()
            .iter()
            .next()
            .map(|n| n.location().start() as usize),
        None => call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
            .map(|b| b.location().start() as usize),
    }?;
    let parenthesized = call.closing_loc().is_some_and(|c| c.as_slice() == b")");
    if parenthesized
        || OPERATOR_METHODS.contains(&call.name().as_slice())
        || call.is_attribute_write()
    {
        return None;
    }
    Some(first)
}

/// The regexp literal argument of a matching `Regexp.new(/.../)` call:
/// (its node, whether its content may make `/` ambiguous).
fn matched_regexp<'pr>(call: &CallNode<'pr>) -> Option<(Node<'pr>, bool)> {
    if call.is_safe_navigation() {
        return None;
    }
    let name = call.name();
    if !matches!(name.as_slice(), b"new" | b"compile") {
        return None;
    }
    if !call
        .receiver()
        .is_some_and(|r| is_global_const(&r, &[b"Regexp"]))
    {
        return None;
    }
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        return None;
    }
    let args = call.arguments()?;
    let mut it = args.arguments().iter();
    let arg = it.next()?;
    if it.next().is_some() {
        return None;
    }
    if let Some(r) = arg.as_regular_expression_node() {
        let slash = r.opening_loc().as_slice() == b"/";
        let parts = [r.content_loc().as_slice()];
        return Some((arg, slash && content_starts_ambiguous(&parts)));
    }
    if let Some(r) = arg.as_interpolated_regular_expression_node() {
        let slash = r.opening_loc().as_slice() == b"/";
        let parts: Vec<&[u8]> = r
            .parts()
            .iter()
            .filter_map(|p| p.as_string_node().map(|s| s.content_loc().as_slice()))
            .collect();
        return Some((arg, slash && content_starts_ambiguous(&parts)));
    }
    None
}

/// `regexp.content.match?(/\A[\s=]/)` on Parser's `str` values, given the
/// raw source of the regexp's string parts.
pub fn content_starts_ambiguous(parts: &[&[u8]]) -> bool {
    for part in parts {
        let mut i = 0;
        while i < part.len() {
            if part[i] == b'\\' {
                let rest = &part[i + 1..];
                if rest.starts_with(b"\n") {
                    i += 2;
                    continue;
                }
                if rest.starts_with(b"\r\n") {
                    i += 3;
                    continue;
                }
                return false;
            }
            return is_ambiguous_char(part[i]);
        }
    }
    false
}

/// `[\s=]` in Ruby (`\s` is ASCII whitespace).
fn is_ambiguous_char(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b'=')
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if let Some((regexp, may_be_ambiguous)) = matched_regexp(node) {
            let (begin, end) = send_range(node);
            let message = format!(
                "Remove the redundant `Regexp.{}`.",
                String::from_utf8_lossy(node.name().as_slice())
            );
            let ambiguous = may_be_ambiguous && self.command_first_args.contains(&begin);
            let edits = (!ambiguous).then(|| {
                let loc = regexp.location();
                // `regexp.source`: Parser-buffer bytes (re-encoded to UTF-8,
                // binary kept as is, CRLF as LF), like the unchanged parts
                // of the corrected source.
                let mut replacement = Vec::new();
                self.source.buffer_bytes(
                    loc.start() as usize,
                    loc.end() as usize,
                    &mut replacement,
                );
                vec![Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }]
            });
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                message,
                begin,
                end,
                edits,
            ));
        }
        let first_arg = command_first_arg(node);
        if let Some(p) = first_arg {
            self.command_first_args.push(p);
        }
        ruby_prism::visit_call_node(self, node);
        if first_arg.is_some() {
            self.command_first_args.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::content_starts_ambiguous as amb;

    #[test]
    fn content_first_char() {
        assert!(amb(&[b" a"]));
        assert!(amb(&[b"=a"]));
        assert!(!amb(&[b"\\u0020a"]));
        assert!(amb(&[b"\\\n\\\n a"]));
        assert!(amb(&[b"\\\n", b" a"]));
        assert!(amb(&[b"\n a"]));
        assert!(!amb(&[b"\\ a"]));
        assert!(!amb(&[b"\\u{20}a"]));
        assert!(!amb(&[b"\\x20"]));
        assert!(!amb(&[b"a "]));
        assert!(!amb(&[]));
    }
}
