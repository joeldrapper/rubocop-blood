//! `Lint/RedundantCopEnableDirective`: `# rubocop:enable` comments that
//! enable nothing, and `# rubocop:pop` comments without a matching `push`.
//!
//! There is no AST work, so no Parser-to-Prism node mapping: upstream reads
//! `processed_source.comment_config.extra_enabled_comments` and
//! `processed_source.comments`, both of which `src/directives` ports.
//!
//! - `processed_source.blank?` (Parser has no AST) = Prism's program has no
//!   statements (a file of comments, blank lines or `__END__` only).
//! - `extra_enabled_comments` comes from the runner's `CommentConfig` for
//!   the file (`FileContext::comment_config`), which is built with the run's
//!   `registry.disabled_names(config)`, as upstream's is.
//! - The orphan-pop check parses every comment of `directives::comments`
//!   with `DirectiveComment`, as upstream walks `processed_source.comments`.
//! - `DirectiveComment#department?`/`#match?` use `Cop::Registry.global`:
//!   `Config#registry_names` at configuration time.
//! - Positions: upstream mixes character offsets into the comment
//!   (`String#index`, `String#[]`) with the comment's buffer offset; here
//!   all of them are byte offsets into the raw source, which is the same
//!   arithmetic (every character the cop compares against is ASCII).
//! - `range_with_surrounding_space(side: :right)` reads Parser's buffer, in
//!   which a CRLF is one `\n`: it is stepped over as one newline.
//!
//! Upstream quirks reproduced: a cop name is located by its first whole-word
//! occurrence anywhere in the comment's text (so text before the directive
//! can hold it), and a department whose name also prefixes a later cop
//! (`Style/Foo, Style`) is located at the first one. A name that does not
//! occur at all would make upstream raise (`nil` offset); the cop then stops,
//! keeping the offenses it added, and the error is recorded.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::cops::{ConfiguredCop, CopError, FileContext, NativeCop};
use crate::directives::{self, Comment, CopIndex, DirectiveComment};
use crate::offense::{Edit, Offense, Severity};
use regex::bytes::Regex;
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/RedundantCopEnableDirective";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantCopEnableDirective),
    notes: "0 diffs: spec corpus, 5 repos (own/default config), -a/-A on \
            rails/mastodon/discourse and the rubocop spec corpus, plus hand cases \
            (departments, `all`, comma/space layouts, CRLF, `--` reasons, orphan \
            pops, blank files) with byte-identical -A output. No options",
};

const MSG_ORPHAN_POP: &str = "Unnecessary `rubocop:pop` without a matching `rubocop:push`.";

pub struct RedundantCopEnableDirective;

pub struct Cfg {
    index: CopIndex,
}

impl NativeCop for RedundantCopEnableDirective {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            index: CopIndex::new(config.registry_names()),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// Upstream raised (`TypeError` from a `nil` offset).
struct Raised;

struct Run<'a, 'f> {
    cfg: &'a Cfg,
    file: &'a FileContext<'f>,
    src: &'a [u8],
    seen: HashSet<(usize, usize)>,
    out: Vec<Offense>,
}

impl ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        if blank(&file.parse.node()) {
            return vec![];
        }
        let src = &file.source.raw[..];
        let mut run = Run {
            cfg: self,
            file,
            src,
            seen: HashSet::new(),
            out: vec![],
        };
        if contains(src, b"enable") && run.check_extra_enables().is_err() {
            return run.out;
        }
        if contains(src, b"pop") {
            run.check_orphan_pops();
        }
        run.out
    }
}

/// `processed_source.blank?`: Parser has no AST (no statements).
fn blank(root: &ruby_prism::Node<'_>) -> bool {
    root.as_program_node()
        .is_some_and(|p| p.statements().body().iter().next().is_none())
}

impl Run<'_, '_> {
    /// `add_offense`, dropping a second offense at the same range.
    fn add(&mut self, begin: usize, end: usize, message: String, edit: Edit) {
        if !self.seen.insert((begin, end)) {
            return;
        }
        self.out.push(offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    fn check_extra_enables(&mut self) -> Result<(), Raised> {
        let Some(cc) = self.file.comment_config else {
            return Ok(());
        };
        for (comment, names) in cc.extra_enabled_comments() {
            self.register_offense(*comment, names)?;
        }
        Ok(())
    }

    fn check_orphan_pops(&mut self) {
        let mut push_depth = 0usize;
        for c in directives::comments(self.file.parse) {
            let d = directive(self.src, c);
            if d.push() {
                push_depth += 1;
            } else if d.pop() {
                if push_depth == 0 {
                    self.register_orphan_pop(&d);
                } else {
                    push_depth -= 1;
                }
            }
        }
    }

    fn register_orphan_pop(&mut self, d: &DirectiveComment) {
        let (Some((b, e)), Some(range), Some(comment)) =
            (d.range(), d.range_with_reason(), d.comment)
        else {
            return;
        };
        let edit = self.remove_directive(range, comment);
        self.add(b, e, MSG_ORPHAN_POP.to_string(), edit);
    }

    /// `remove_directive`: the directive (and the spaces and newlines after
    /// it) when only spaces or another comment follow it, else `#`.
    fn remove_directive(&self, (b, e): (usize, usize), comment: Comment) -> Edit {
        let rest = &self.src[e..comment.end.max(e)];
        let n = rest.iter().take_while(|&&c| directives_is_space(c)).count();
        if n == rest.len() || rest[n] == b'#' {
            let end = surrounding_space_right(self.src, e);
            edit(b, end, b"")
        } else {
            edit(b, e, b"#")
        }
    }

    fn register_offense(&mut self, comment: Comment, names: &[String]) -> Result<(), Raised> {
        let d = directive(self.src, comment);
        let reg = &self.cfg.index;
        for name in names {
            let name =
                if d.in_directive_department(reg, name) && !d.overridden_by_department(reg, name) {
                    name.split('/').next().unwrap_or(name)
                } else {
                    name.as_str()
                };
            let text = comment.text(self.src);
            let Some(indent) = cop_name_indention(text, name) else {
                self.file.cop_error(CopError {
                    cop: COP_NAME,
                    line: None,
                    column: None,
                    class: "TypeError".to_string(),
                    message: "nil can't be coerced into Integer".to_string(),
                });
                return Err(Raised);
            };
            let begin = comment.begin + indent;
            let end = begin + name.len();
            let shown = if name == "all" { "all cops" } else { name };
            let message = format!("Unnecessary enabling of {shown}.");
            let edit = self.correct_directive(&d, comment, names, name, indent);
            self.add(begin, end, message, edit);
        }
        Ok(())
    }

    /// `correct_directive`: the whole directive when every cop on it is
    /// redundant, else just this one cop, with its comma.
    fn correct_directive(
        &self,
        d: &DirectiveComment,
        comment: Comment,
        names: &[String],
        name: &str,
        indent: usize,
    ) -> Edit {
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        if d.match_names(&self.cfg.index, &names)
            && let Some(range) = d.range_with_reason()
        {
            return self.remove_directive(range, comment);
        }
        let (b, e) = range_with_comma(comment.text(self.src), indent, name.len());
        edit(comment.begin + b, comment.begin + e, b"")
    }
}

fn directive(src: &[u8], c: Comment) -> DirectiveComment {
    DirectiveComment::new(Some(c), c.text(src).to_vec(), 0)
}

fn edit(begin: usize, end: usize, replacement: &[u8]) -> Edit {
    Edit {
        begin,
        end,
        replacement: replacement.to_vec(),
        replacement_json: None,
    }
}

/// `cop_name_indention`: `text.index(/#{Regexp.escape(name)}(?!\w)/)`.
fn cop_name_indention(text: &[u8], name: &str) -> Option<usize> {
    // `(?!\w)` (ASCII `\w`), which the regex crate lacks: the first match
    // not followed by a word byte.
    let re = Regex::new(&format!("(?-u){}", regex::escape(name))).ok()?;
    let mut at = 0;
    while at <= text.len() {
        let m = re.find_at(text, at)?;
        let next = text.get(m.end());
        if !next.is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_') {
            return Some(m.start());
        }
        at = m.start() + 1;
    }
    None
}

/// `range_with_comma`, relative to the comment's start.
fn range_with_comma(source: &[u8], indent: usize, len: usize) -> (usize, usize) {
    let begin = reposition_left(source, indent);
    let end = reposition_right(source, indent + len);
    // `range_to_remove`
    // `source[begin_pos - 1]`: Ruby's `[-1]` is the last character.
    let before = match begin {
        0 => source.last(),
        _ => source.get(begin - 1),
    };
    if before == Some(&b',') {
        (begin - 1, end)
    } else if source.get(end) == Some(&b',') {
        // `range_with_comma_after`
        let begin = if source.get(end + 1) != Some(&b' ') {
            begin + 1
        } else {
            begin
        };
        (begin, end + 1)
    } else {
        (0, source.len())
    }
}

/// `reposition(src, pos, -1)`: back over spaces and tabs.
fn reposition_left(s: &[u8], mut pos: usize) -> usize {
    while pos > 0 && matches!(s[pos - 1], b' ' | b'\t') {
        pos -= 1;
    }
    pos
}

/// `reposition(src, pos, 1)`: forward over spaces and tabs.
fn reposition_right(s: &[u8], mut pos: usize) -> usize {
    while matches!(s.get(pos), Some(b' ' | b'\t')) {
        pos += 1;
    }
    pos
}

/// `range_with_surrounding_space(range, side: :right)`'s end: spaces and
/// tabs, then newlines (a CRLF is one newline of the buffer).
fn surrounding_space_right(s: &[u8], mut e: usize) -> usize {
    while matches!(s.get(e), Some(b' ' | b'\t')) {
        e += 1;
    }
    loop {
        if s.get(e) == Some(&b'\n') {
            e += 1;
        } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
            e += 2;
        } else {
            break;
        }
    }
    e
}

/// Ruby's `\s`.
fn directives_is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}
