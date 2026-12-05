//! `Style/RedundantCurrentDirectoryInPath`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` for `require_relative` (any
//! receiver, but not `&.`: there is no `on_csend`). With a first argument,
//! it looks for the first `%r{\./+}` anywhere in that argument's source
//! (`index`); then for the argument's leading literal content (the `str`
//! value, or the first child of a `dstr` when that is a `str`) it matches
//! `\A\./+`. The offense starts at the source match and is as many
//! characters long as the content match, so the two can disagree (an
//! escape like `"\x2e/./x"`); that is reproduced. The correction removes
//! the range. No options.
//!
//! Upstream errors reproduced (`cop_error`, at the call):
//!
//! * `ArgumentError` (`invalid byte sequence in UTF-8`) when the leading
//!   `str` is broken in its encoding (`"./\xff"`), which `match` raises on.
//!   It is raised whether or not the content matches, once the source has
//!   a `./`.
//! * `IndexError` (`The range B...E is outside the bounds of the source`)
//!   when the content match runs past the end of the buffer
//!   (`require_relative "\x2e////./"` at the end of the file): the
//!   corrector block raises in `add_offense`, which then adds nothing. The
//!   block runs only when the range's lines are enabled.
//!
//! Parser shapes this relies on (Prism's translator builds the same ones):
//!
//! * `first_argument` is Prism's first `arguments()` element (a block-pass
//!   is Prism's `block`, never a `str`).
//! * The argument's source is its Parser expression range: Prism's location,
//!   which for a heredoc is the opener, as in Parser.
//! * Parser splits a multi-line literal into a `dstr` of lines (line
//!   continuations don't split), so its first child is the first line: that
//!   line alone decides the `ArgumentError`. A newline ends `\A\./+`, so the
//!   leading match on Prism's whole `unescaped()` is the same. Adjacent
//!   literals (`'./a' 'b'`) are a `dstr` in both; Prism's `parts()[0]` is
//!   Parser's first child, except that Parser nests a multi-line first
//!   literal (`"./\nb" 'c'`, `<<X './c'`) as a `dstr` of its lines, so it
//!   has no leading content and no offense.

use super::style_string_literals::line_chunks;
use super::util::{column, line0, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, StringNode, Visit};
use std::ops::Range;

pub const COP_NAME: &str = "Style/RedundantCurrentDirectoryInPath";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantCurrentDirectoryInPath),
    notes: "Reproduces upstream's `ArgumentError` on a leading string broken in UTF-8 and `IndexError` when the removal range runs past the end of the source.",
};

const MSG: &str = "Remove the redundant current directory path.";

pub struct RedundantCurrentDirectoryInPath;

struct Cfg;

impl super::NativeCop for RedundantCurrentDirectoryInPath {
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
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    offenses: Vec<Offense>,
}

/// Byte index of the first `%r{\./+}` in `src`.
fn current_directory_index(src: &[u8]) -> Option<usize> {
    src.windows(2).position(|w| w == b"./")
}

/// Length of `\A\./+` in `content`.
fn redundant_path_length(content: &[u8]) -> Option<usize> {
    if content.first() != Some(&b'.') {
        return None;
    }
    let slashes = content[1..].iter().take_while(|&&b| b == b'/').count();
    (slashes > 0).then_some(1 + slashes)
}

/// The Parser `str` upstream reads the leading content from
/// (`leading_path_content`): the argument itself, or the first part of a
/// `dstr`. Returns the Prism literal holding it, the byte range of the
/// `str`'s own source content (Parser splits a literal into a `dstr` of
/// its lines, so a multi-line argument's first child is its first line),
/// and whether that content unescapes.
fn leading_str<'pr>(node: &Node<'pr>) -> Option<(StringNode<'pr>, Range<usize>, bool)> {
    let (s, parent_open) = if let Some(s) = node.as_string_node() {
        (s, None)
    } else {
        let dstr = node.as_interpolated_string_node()?;
        let s = dstr.parts().iter().next()?.as_string_node()?;
        (s, Some(dstr.opening_loc()))
    };
    // A part with no opener is a piece of its parent's content (a
    // `"...#{}"` or a heredoc Prism splits at interpolation or dedent).
    let part = parent_open.is_some();
    let open = s.opening_loc().or(parent_open.flatten());
    let interpolating = open.is_none_or(|o| interpolating(o.as_slice()));
    let content = s.content_loc();
    let base = content.start() as usize;
    let len = content.as_slice().len();
    let chunks = line_chunks(content.as_slice(), 0, len, interpolating);
    // A part with its own opener (`"./\nb" 'c'`, `<<X 'c'`) that spans
    // lines is a nested `dstr`, not a `str`. The lines of a part with no
    // opener are the parent's children.
    if part && s.opening_loc().is_some() && chunks.len() > 1 {
        return None;
    }
    let (b, e) = chunks[0];
    Some((s, base + b..base + e, interpolating))
}

/// Whether a literal with this opening unescapes (`\x..` and the like).
fn interpolating(open: &[u8]) -> bool {
    if let Some(id) = open.strip_prefix(b"<<") {
        let id = id
            .strip_prefix(b"~")
            .or(id.strip_prefix(b"-"))
            .unwrap_or(id);
        return id.first() != Some(&b'\'');
    }
    !(open.starts_with(b"'") || open.starts_with(b"%q"))
}

/// Whether Parser's value of the `str` whose source content is `chunk` is
/// broken in its encoding, which `match` raises on (`ArgumentError`):
/// `gem_declaration::broken` for one line of a literal. A binary source's
/// strings are `ASCII-8BIT`; any other source is transcoded to UTF-8
/// before lexing, so only the bytes an escape spells can be invalid: the
/// line is unescaped again as a double-quoted literal of its UTF-8 text.
fn broken(source: &SourceFile, interpolating: bool, chunk: &[u8]) -> bool {
    if source.encoding().is_binary() || !interpolating {
        return false;
    }
    let text = source.decode_bytes(chunk);
    if !text.contains('\\') {
        return false;
    }
    let mut lit = b"\"".to_vec();
    let mut bytes = text.as_bytes().iter();
    while let Some(&b) = bytes.next() {
        match b {
            b'\\' => {
                lit.push(b);
                if let Some(&n) = bytes.next() {
                    lit.push(n);
                }
            }
            b'"' => lit.extend_from_slice(b"\\\""),
            _ => lit.push(b),
        }
    }
    lit.push(b'"');
    let parsed = ruby_prism::parse(&lit);
    let stmts = parsed.node().as_program_node().map(|p| p.statements());
    stmts
        .and_then(|st| st.body().iter().next())
        .and_then(|n| n.as_string_node().map(|s| s.unescaped().to_vec()))
        .is_some_and(|v| std::str::from_utf8(&v).is_err())
}

impl Walker<'_, '_> {
    fn check(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"require_relative" || call.is_safe_navigation() {
            return;
        }
        let Some(first) = call.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        let loc = first.location();
        let Some(index) = current_directory_index(loc.as_slice()) else {
            return;
        };
        let Some((s, chunk, interpolating)) = leading_str(&first) else {
            return;
        };
        let source = self.file.source;
        if broken(source, interpolating, &source.raw[chunk]) {
            self.error(
                call,
                "ArgumentError",
                "invalid byte sequence in UTF-8".into(),
            );
            return;
        }
        // The `str` value's leading match is the same for its first line.
        let Some(len) = redundant_path_length(s.unescaped()) else {
            return;
        };
        let begin = loc.start() as usize + index;
        // `begin_pos + redundant_length` counts characters.
        let lines = source.line_index();
        let target = lines.char_offset(begin) + len;
        let size = lines.char_offset(source.raw.len());
        if target > size {
            // `corrector.remove` raises; `add_offense` runs the block only
            // when the range's lines are enabled, and adds nothing.
            if self.file.enabled_lines(COP_NAME, begin, source.raw.len()) {
                let message = format!(
                    "The range {}...{target} is outside the bounds of the source",
                    lines.char_offset(begin)
                );
                self.error(call, "IndexError", message);
            }
            return;
        }
        let mut end = begin + len;
        while lines.char_offset(end) > target {
            end -= 1;
        }
        while lines.char_offset(end) < target {
            end += 1;
        }
        let edit = Edit {
            begin,
            end,
            replacement: vec![],
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    /// An exception `on_send` raises, reported at the call.
    fn error(&self, call: &CallNode<'_>, class: &str, message: String) {
        let start = call.location().start() as usize;
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line0(self.file.source, start) as u64 + 1),
            column: Some(column(self.file.source, start) as u64),
            class: class.to_string(),
            message,
        });
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn style_redundant_current_directory_in_path_lengths() {
        assert_eq!(redundant_path_length(b"./a"), Some(2));
        assert_eq!(redundant_path_length(b".//./a"), Some(3));
        assert_eq!(redundant_path_length(b"../a"), None);
        assert_eq!(redundant_path_length(b".path"), None);
        assert_eq!(redundant_path_length(b""), None);
        assert_eq!(current_directory_index(b"'a/./b'"), Some(3));
        assert_eq!(current_directory_index(b"'../b'"), Some(2));
    }
}
