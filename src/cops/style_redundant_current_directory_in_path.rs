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
//! Parser shapes this relies on:
//!
//! * `first_argument` is Prism's first `arguments()` element (a block-pass
//!   is Prism's `block`, never a `str`).
//! * The argument's source is its Parser expression range: Prism's location,
//!   which for a heredoc is the opener, as in Parser.
//! * A `str` value is Prism's `unescaped()`. Parser splits a multi-line
//!   literal into a `dstr` of lines (line continuations don't split), but a
//!   newline ends `\A\./+` anyway, so the leading match on Prism's whole
//!   value is the same. Adjacent literals (`'./a' 'b'`) are a `dstr` in
//!   both; Prism's `parts()[0]` is Parser's first child, except that Parser
//!   nests a multi-line first literal (`"./\nb" 'c'`, `<<X './c'`) as a
//!   `dstr` of its lines, so it has no leading content and no offense.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, StringNode, Visit};

pub const COP_NAME: &str = "Style/RedundantCurrentDirectoryInPath";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&RedundantCurrentDirectoryInPath),
    notes: "",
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

/// The leading literal content of the path (`leading_path_content`).
fn leading_path_content(node: &Node<'_>) -> Option<Vec<u8>> {
    if let Some(s) = node.as_string_node() {
        return Some(s.unescaped().to_vec());
    }
    let parts = node.as_interpolated_string_node()?.parts();
    let first = parts.iter().next()?;
    let s = first.as_string_node()?;
    if splits_into_lines(&s) {
        // Parser's first child is then a `dstr`, not a `str`.
        return None;
    }
    Some(s.unescaped().to_vec())
}

/// Whether Parser turns this literal, standing on its own as a part of a
/// concatenation (`"./a\nb" 'c'`, `<<X 'c'`), into a `dstr` of its lines:
/// when a source newline that is not a line continuation (a backslash
/// before it in an interpolating literal) is followed by more content.
/// A part with no opener is a piece of its parent's content, whose lines
/// Parser puts in the parent `dstr` itself.
fn splits_into_lines(s: &StringNode<'_>) -> bool {
    let Some(open) = s.opening_loc() else {
        return false;
    };
    let open = open.as_slice();
    let interpolating = if let Some(id) = open.strip_prefix(b"<<") {
        let id = id
            .strip_prefix(b"~")
            .or(id.strip_prefix(b"-"))
            .unwrap_or(id);
        id.first() != Some(&b'\'')
    } else {
        !(open.starts_with(b"'") || open.starts_with(b"%q"))
    };
    let content = s.content_loc().as_slice();
    content.iter().enumerate().any(|(i, &b)| {
        if b != b'\n' || i + 1 == content.len() {
            return false;
        }
        let line = &content[..i];
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        let backslashes = line.iter().rev().take_while(|&&c| c == b'\\').count();
        !(interpolating && backslashes % 2 == 1)
    })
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
        let Some(len) = leading_path_content(&first).and_then(|c| redundant_path_length(&c)) else {
            return;
        };
        let begin = loc.start() as usize + index;
        // `begin_pos + redundant_length` counts characters.
        let lines = self.file.source.line_index();
        let target = lines.char_offset(begin) + len;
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
