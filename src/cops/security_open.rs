//! `Security/Open`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (no `csend` alias),
//! `(send ${nil? (const {nil? cbase} :URI)} :open $_ ...)` and flags the
//! selector with ``The use of `Kernel#open` `` (no receiver) or
//! ``The use of `URI.open` `` / `` `::URI.open` `` (the receiver's source),
//! unless the first argument is `safe?`:
//!
//! * a `str` whose value is non-empty and does not start with `|`;
//! * a `dstr` whose first child is `safe?`;
//! * a `send` of `+` whose receiver is a `str` that is `safe?`.
//!
//! There is no configuration and no autocorrect. Parser-vs-Prism mapping:
//!
//! * `send` = a non-safe-navigation Prism CallNode named `open`, with or
//!   without a literal block (Parser's `block` wraps the `send`). The first
//!   Parser argument is Prism's first argument, or a `&blk` when there is
//!   none (a `block_pass`, never safe).
//! * A Prism `StringNode` is a Parser `str` unless it is a delimited
//!   literal or heredoc spanning several physical lines (a `dstr` of one
//!   `str` per line; a `\`-newline continuation in an interpolating literal
//!   does not split), or an empty `%`-literal or heredoc (a childless
//!   `dstr`). `__FILE__` is a `str` (Parser emits it as a literal) whose
//!   value, the file path, is always safe.
//! * For `safe?` directly on a string, splitting into lines does not
//!   matter: the first line's `str` is a non-empty prefix of the whole
//!   value, so it is safe exactly when the whole value is.
//! * A childless `dstr` makes upstream call `str_type?` on `nil`: a
//!   `NoMethodError` reported at the `send`, with no offense. This is
//!   reproduced, also when the empty literal is the first part of an
//!   adjacent-literal `dstr` (`%q() "a"`).
//! * An `InterpolatedStringNode` is a `dstr`: its first part is a nested
//!   literal (adjacent literals), a content `str` (no opening; empty after
//!   squiggly-heredoc dedent means unsafe, as Parser's dropped empty `str`
//!   leaves a `begin` first, which is unsafe too) or an interpolation
//!   (`begin`/`evstr`, unsafe).
//! * A squiggly heredoc with `\`-newline continuations is an
//!   `InterpolatedStringNode` of one `StringNode` per physical line in
//!   Prism, while Parser joins each logical line into one `str` (and builds
//!   a `str`, not a `dstr`, for a single logical line without
//!   interpolation). For any heredoc `dstr`, `safe?` therefore looks at the
//!   leading string parts joined, and a split heredoc of one logical line
//!   counts as a `str` receiver of `+`.
//! * The `+` receiver must be a Parser `str` (so a multi-line or empty
//!   `%`/heredoc literal, or adjacent literals, are unsafe); the `+` call is
//!   a non-safe-navigation CallNode without a literal block.

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, InterpolatedStringNode, Node, StringNode, Visit};

pub const COP_NAME: &str = "Security/Open";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&Open),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest --only; no config options, no autocorrect; fixtures for str/dstr/xstr/%-literals/heredocs (squiggly, dedent, `\\`-continuation, empty), `+` receivers, adjacent literals, escapes (\\x7C, \\174, \\u), __FILE__, block-pass, csend, ::URI/Foo::URI, numblock/itblock at Ruby 2.6/3.4, CRLF, directives, Enabled false/Exclude, ISO-8859-1/Shift_JIS/Windows-1252 literals with non-ASCII bytes and escapes, childless-dstr NoMethodError",
};

pub struct Open;

struct Cfg;

impl super::NativeCop for Open {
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
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            src: &file.source.raw,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    offenses: Vec<Offense>,
}

/// `safe?`'s verdict; `Raise` is upstream's `NoMethodError` on a childless
/// `dstr`.
enum Safety {
    Safe,
    Unsafe,
    Raise,
}

/// The call's first argument in Parser's sense.
fn first_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    if let Some(a) = call.arguments().and_then(|a| a.arguments().iter().next()) {
        return Some(a);
    }
    call.block()
        .filter(|b| b.as_block_argument_node().is_some())
}

/// `safe_argument?` on a string value.
fn safe_value(value: &[u8]) -> Safety {
    if !value.is_empty() && value[0] != b'|' {
        Safety::Safe
    } else {
        Safety::Unsafe
    }
}

/// The Parser node a Prism `StringNode` becomes.
enum StrShape {
    Str,
    /// A `dstr` of one `str` per physical line.
    Lines,
    /// A childless `dstr` (empty `%`-literal or heredoc).
    Empty,
}

fn str_shape(src: &[u8], s: &StringNode<'_>) -> StrShape {
    let Some(open) = s.opening_loc() else {
        // A content part inside a `dstr`: treated as one `str` (its first
        // Parser line is a prefix of it).
        return StrShape::Str;
    };
    let open = open.as_slice();
    let percent = open.starts_with(b"%");
    let heredoc = open.starts_with(b"<<");
    if (percent || heredoc) && s.unescaped().is_empty() {
        return StrShape::Empty;
    }
    if open.starts_with(b"?") {
        return StrShape::Str;
    }
    let interpolating = if heredoc {
        !open.contains(&b'\'')
    } else {
        !(open == b"'" || open.starts_with(b"%q"))
    };
    let c = s.content_loc();
    let chunks = super::style_string_literals::line_chunks(
        src,
        c.start() as usize,
        c.end() as usize,
        interpolating,
    );
    if chunks.len() > 1 {
        StrShape::Lines
    } else {
        StrShape::Str
    }
}

/// Whether an `InterpolatedStringNode` is a heredoc.
fn is_heredoc(i: &InterpolatedStringNode<'_>) -> bool {
    i.opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b"<<"))
}

/// The value of a heredoc Prism splits into string parts (squiggly with
/// `\`-newline continuations) when Parser builds it as one `str`: no
/// interpolation and a single logical line.
fn heredoc_str_value(src: &[u8], i: &InterpolatedStringNode<'_>) -> Option<Vec<u8>> {
    let open = i.opening_loc()?;
    let open = open.as_slice();
    if !open.starts_with(b"<<") {
        return None;
    }
    let parts: Vec<StringNode<'_>> = i
        .parts()
        .iter()
        .map(|p| p.as_string_node())
        .collect::<Option<_>>()?;
    let (first, last) = (parts.first()?, parts.last()?);
    let chunks = super::style_string_literals::line_chunks(
        src,
        first.location().start() as usize,
        last.location().end() as usize,
        !open.contains(&b'\''),
    );
    if chunks.len() > 1 {
        return None;
    }
    Some(parts.iter().flat_map(|s| s.unescaped().to_vec()).collect())
}

impl Walker<'_, '_> {
    /// `safe?(node)`.
    fn safe(&self, node: &Node<'_>) -> Safety {
        if let Some(s) = node.as_string_node() {
            return match str_shape(self.src, &s) {
                StrShape::Empty => Safety::Raise,
                StrShape::Str | StrShape::Lines => safe_value(s.unescaped()),
            };
        }
        if node.as_source_file_node().is_some() {
            return Safety::Safe;
        }
        if let Some(i) = node.as_interpolated_string_node() {
            if is_heredoc(&i) {
                // Prism splits a squiggly heredoc with `\`-newline
                // continuations into one part per physical line; Parser's
                // first child is the first logical line up to the first
                // interpolation, whose emptiness and first byte are those
                // of the leading string parts joined.
                let mut value = vec![];
                let mut any = false;
                for part in i.parts().iter() {
                    let Some(s) = part.as_string_node() else {
                        break;
                    };
                    any = true;
                    value.extend_from_slice(s.unescaped());
                }
                return if any {
                    safe_value(&value)
                } else {
                    Safety::Unsafe
                };
            }
            return match i.parts().iter().next() {
                Some(first) => self.safe(&first),
                None => Safety::Raise,
            };
        }
        if let Some(c) = node.as_call_node()
            && c.name().as_slice() == b"+"
            && !c.is_safe_navigation()
            && !c.block().is_some_and(|b| b.as_block_node().is_some())
            && let Some(r) = c.receiver()
        {
            if let Some(s) = r.as_string_node() {
                if matches!(str_shape(self.src, &s), StrShape::Str) {
                    return safe_value(s.unescaped());
                }
            } else if r.as_source_file_node().is_some() {
                return Safety::Safe;
            } else if let Some(i) = r.as_interpolated_string_node()
                && let Some(value) = heredoc_str_value(self.src, &i)
            {
                return safe_value(&value);
            }
        }
        Safety::Unsafe
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"open"
            && !node.is_safe_navigation()
            && node
                .receiver()
                .is_none_or(|r| is_global_const(&r, &[b"URI"]))
            && let Some(arg) = first_arg(node)
            && let Some(sel) = node.message_loc()
        {
            match self.safe(&arg) {
                Safety::Safe => {}
                Safety::Raise => {
                    let start = node.location().start() as usize;
                    let (line, column) = self.file.source.line_index().line_col(start);
                    self.file.cop_error(super::CopError {
                        cop: COP_NAME,
                        line: Some(line as u64),
                        column: Some(column as u64),
                        class: "NoMethodError".into(),
                        message: "undefined method `str_type?' for nil".into(),
                    });
                }
                Safety::Unsafe => {
                    let receiver = match node.receiver() {
                        Some(r) => {
                            format!(
                                "{}.",
                                self.file.source.text(
                                    r.location().start() as usize,
                                    r.location().end() as usize
                                )
                            )
                        }
                        None => "Kernel#".to_string(),
                    };
                    self.offenses.push(offense(
                        COP_NAME,
                        Severity::Warning,
                        format!("The use of `{receiver}open` is a serious security risk."),
                        sel.start() as usize,
                        sel.end() as usize,
                        None,
                    ));
                }
            }
        }
        ruby_prism::visit_call_node(self, node);
    }
}
