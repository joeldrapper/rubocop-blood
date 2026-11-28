//! `Lint/RequireRelativeSelfPath`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send` (no `on_csend`): a `require_relative`
//! send, with any receiver, whose Parser `first_argument` responds to
//! `value` and whose value equals the file's basename without `.rb`, or
//! with it, provided `File.extname(file_path) == '.rb'`. The offense is the
//! Parser `send` (`util::send_range`: no literal block); the correction
//! removes `range_by_whole_lines(node, include_final_newline: true)`.
//!
//! Only string values can equal the basename:
//!
//! * a Prism `StringNode` is a Parser `str` (or a `dstr` of one `str` per
//!   line / line continuation, whose joined value is the same): its
//!   unescaped bytes;
//! * an `InterpolatedStringNode` is a `dstr`, whose `DstrNode#value` joins
//!   each child's `value` when it has one (`str`, nested `dstr`) and its
//!   `source` otherwise (`#{...}` is a `begin`; `#@x` an `ivar` whose source
//!   lacks the `#`);
//! * in a file whose magic comment names another encoding, Parser's
//!   buffer is UTF-8, so a value's literal characters are re-encoded (its
//!   escapes are not);
//! * `String#==` of a non-ASCII value is false unless the path has the
//!   value's encoding: UTF-8 under a UTF-8 locale, else ASCII-8BIT (a
//!   target found from the working directory or named as a file; a
//!   directory argument gives UTF-8 there, which is not modelled), and the
//!   value is ASCII-8BIT in a binary source, UTF-8 otherwise;
//! * symbols, numbers and `xstr` (whose value is a node) never match, nor
//!   does `__FILE__` (a `str` of the absolute path, which has a `/`).

use super::util::{offense, send_range, whole_lines_removal};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};
use std::os::unix::ffi::OsStrExt;

pub const COP_NAME: &str = "Lint/RequireRelativeSelfPath";
const MSG: &str = "Remove the `require_relative` that requires itself.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RequireRelativeSelfPath),
    notes: "0 diffs: spec corpus, corpus (default config, AutoCorrect/Severity overrides), edge cases; native autocorrect (difftest -a/-A 0 diffs)",
};

pub struct RequireRelativeSelfPath;

struct Cfg;

impl super::NativeCop for RequireRelativeSelfPath {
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
        let name = file
            .path
            .file_name()
            .map(|n| n.as_bytes())
            .unwrap_or_default();
        // `File.extname(file_path) == '.rb'`: leading dots of the basename
        // never start an extension (`.rb` has none).
        let Some(stem) = name.strip_suffix(b".rb") else {
            return vec![];
        };
        if stem.iter().all(|&b| b == b'.') {
            return vec![];
        }
        let enc = file.source.encoding();
        let mut v = Visitor {
            source: file.source,
            binary: enc.is_binary(),
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            stem,
            name,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Whether the file path upstream compares with is UTF-8 (a UTF-8 locale)
/// rather than ASCII-8BIT (what `Dir.glob` and `File.expand_path` give a
/// target found from the working directory or named on the command line
/// under any other locale).
fn utf8_path() -> bool {
    static UTF8: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *UTF8.get_or_init(|| {
        matches!(
            crate::source::encodings::Encoding::find("filesystem"),
            Ok(Some(e)) if e.name == "UTF-8"
        )
    })
}

struct Visitor<'a> {
    source: &'a SourceFile,
    /// The source is ASCII-8BIT, and so are its string values.
    binary: bool,
    /// Parser's buffer re-encodes the source to UTF-8 from its magic
    /// comment's encoding, so literal characters (not escapes) of a value
    /// are re-encoded too.
    transcoded: bool,
    /// `File.basename(file_path, '.rb')`.
    stem: &'a [u8],
    /// The basename with `.rb`.
    name: &'a [u8],
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    /// Appends Parser's `value` of a string node (`StrNode`/`DstrNode`) to
    /// `out`; false for a node whose value is not a string, or (unhandled)
    /// a re-encoded literal mixing non-ASCII characters and escapes.
    fn str_value(&self, node: &Node<'_>, out: &mut Vec<u8>) -> bool {
        if let Some(s) = node.as_string_node() {
            let value = s.unescaped();
            if !self.transcoded || value.is_ascii() {
                out.extend_from_slice(value);
                return true;
            }
            let content = s.content_loc();
            let raw = &self.source.raw[content.start() as usize..content.end() as usize];
            if !raw.contains(&b'\\') {
                out.extend_from_slice(self.source.decode_bytes(value).as_bytes());
            } else if raw.is_ascii() {
                out.extend_from_slice(value);
            } else {
                return false;
            }
            return true;
        }
        let Some(d) = node.as_interpolated_string_node() else {
            return false;
        };
        for part in d.parts().iter() {
            if part.as_string_node().is_some() || part.as_interpolated_string_node().is_some() {
                if !self.str_value(&part, out) {
                    return false;
                }
            } else {
                // `child.source`: `#{...}` for a `begin`, the variable alone
                // for `#@x`/`#$x`/`#@@x`.
                let loc = match part.as_embedded_variable_node() {
                    Some(e) => e.variable().location(),
                    None => part.location(),
                };
                self.source
                    .buffer_bytes(loc.start() as usize, loc.end() as usize, out);
            }
        }
        true
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"require_relative" || call.is_safe_navigation() {
            return;
        }
        let Some(first) = call.arguments().and_then(|a| a.arguments().iter().next()) else {
            return;
        };
        let mut value = Vec::new();
        if !self.str_value(&first, &mut value) {
            return;
        }
        if value != self.stem && value != self.name {
            return;
        }
        // `String#==` with a non-ASCII value: false unless the path and the
        // value have the same encoding.
        if !value.is_ascii() && utf8_path() == self.binary {
            return;
        }
        let src = &self.source.raw;
        let (begin, end) = send_range(call);
        let edit = whole_lines_removal(src, begin, end);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            MSG.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
