//! `Layout/EmptyLinesAroundBeginBody` (rubocop 1.92.3), through the
//! [`EmptyLinesAroundBody`](super::mixins::empty_lines_around_body) mixin.
//!
//! Upstream's `on_kwbegin` calls `check(node, nil)` and overrides `style`
//! with `:no_empty_lines`, so the cop has no options. Parser's `kwbegin` is
//! Prism's explicit `BeginNode` (one with a `begin` keyword), whatever it
//! holds (`rescue`/`else`/`ensure`, nothing) and wherever it is (the body of
//! a `begin ... end while`, an endless `def`, another `begin`). Its source
//! range runs from `begin` to `end`, so `single_line?` compares their lines.
//! A `nil` body is never a valid body under `no_empty_lines`, and the body
//! is never read otherwise, so the begin's contents do not matter: the
//! line after `begin` and the line before `end` are checked for emptiness.
//!
//! Upstream's `check_line` reads `processed_source.lines[line]`, which
//! stops at the first `__END__` line at or after the last token's line. The
//! last token is in Parser's order, where a heredoc's body comes before the
//! rest of its opening line, so a heredoc opened on the last line of code
//! whose body holds a line `__END__` cuts `lines` there. A `begin` in an
//! interpolation further down the body then reads `nil` and raises
//! `NoMethodError` (`nil.empty?`): at the beginning check (no offense), or
//! at the end check after the beginning one, when only the `end` is past the
//! cut (a nested heredoc holds the `__END__`). The cop reproduces the error
//! ([`super::FileContext::cop_error`]) at the `begin`, keeping the offense
//! it added before.

use super::mixins::empty_lines_around_body::{
    Checker, MSG_EXTRA, Style, Target, first_line, last_line,
};
use super::nodes::Kind;
use super::util::column;
use crate::offense::Offense;
use crate::source::SourceFile;
use ruby_prism::BeginNode;

pub const COP_NAME: &str = "Layout/EmptyLinesAroundBeginBody";
/// `KIND`.
const KIND: &str = "`begin`";

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&EmptyLinesAroundBeginBody),
    status: super::Status::Verified,
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos src/default, rubocop spec suite (--only) and its mini corpus; no options (style fixed to no_empty_lines, EnforcedStyle ignored, checked); adversarial inputs at 2.7 and 3.4 (CRLF incl. \\r\\r\\n, BOM, Latin-1, Shift_JIS, binary, whitespace-only and form-feed lines, no final newline, `__END__`, heredocs, `begin...end while/until`, endless def, nested begin, rescue/else/ensure, interpolation, `&.`/leading-dot chains, numblock/`it` blocks, `in` patterns, =begin comments, directives); reproduces upstream's `check_line` NoMethodError on a `begin` past a heredoc `__END__` line (also CRLF). Through the shared `EmptyLinesAroundBody` mixin (`src/cops/mixins/empty_lines_around_body.rs`), unchanged",
    ..super::Cop::BRIDGE
};

pub struct EmptyLinesAroundBeginBody;

struct Settings;

impl super::NativeCop for EmptyLinesAroundBeginBody {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `def style; :no_empty_lines; end`: `EnforcedStyle` is not read.
        Ok(Box::new(Settings))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            file,
            src: file.source,
            lines_len: lines_len(file),
            checker: Checker::new(file, COP_NAME, KIND, Style::NoEmptyLines),
        };
        for (_, node) in file.nodes().of(Kind::BeginNode) {
            v.on_kwbegin(&node.as_begin_node().unwrap());
        }
        v.checker.into_offenses()
    }
}

/// `processed_source.lines.size`: all of `Buffer#source_lines` unless one
/// is `__END__` (`trim_lines_after_data_marker`), then up to the first such
/// line at an index at or after the last token's (1-based) line. (As in
/// `Layout/IndentationConsistency`.)
fn lines_len(file: &super::FileContext<'_>) -> usize {
    let src = file.source;
    let all = src.line_count();
    let data_marker = |ix: usize| src.line_bytes(ix).as_ref() == b"__END__";
    if !src.raw.windows(7).any(|w| w == b"__END__") || !(0..all).any(data_marker) {
        return all;
    }
    let tokens = file.tokens();
    let last_token_line = tokens.as_slice().last().map_or(all, |t| tokens.line(t));
    (last_token_line..all)
        .find(|&ix| data_marker(ix))
        .unwrap_or(all)
}

struct Visitor<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    /// `processed_source.lines.size` (see [`lines_len`]).
    lines_len: usize,
    checker: Checker<'a, 'f>,
}

impl Visitor<'_, '_> {
    /// `check(node, nil)` for the `kwbegin` starting at byte `at`. Under
    /// `no_empty_lines` with a `nil` body it reads `lines[first_line]` and
    /// then `lines[last_line - 2]`; a read past [`lines_len`] raises.
    fn check(&mut self, target: Target, at: usize) {
        if target.single_line || target.first_line >= target.last_line {
            return;
        }
        if target.first_line >= self.lines_len {
            return self.raise(at);
        }
        if target.last_line - 2 < self.lines_len {
            return self.checker.check(target, None, None);
        }
        // `check_beginning` runs; `check_ending` raises.
        let msg = self.checker.message(MSG_EXTRA, "beginning");
        self.checker
            .check_line(Style::NoEmptyLines, target.first_line, &msg, |l| {
                l.is_empty()
            });
        self.raise(at);
    }

    /// Records upstream's `NoMethodError` for the `kwbegin` at byte `at`.
    fn raise(&self, at: usize) {
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(self.src.line_index().line_of(at) as u64 + 1),
            column: Some(column(self.src, at) as u64),
            class: "NoMethodError".into(),
            message: "undefined method `empty?' for nil".into(),
        });
    }
}

impl Visitor<'_, '_> {
    /// `on_kwbegin(node)`: `check(node, nil)`.
    fn on_kwbegin<'pr>(&mut self, node: &BeginNode<'pr>) {
        if node.begin_keyword_loc().is_some() {
            let loc = node.location();
            let first = first_line(self.src, &loc);
            let last = last_line(self.src, &loc);
            let target = Target {
                first_line: first,
                last_line: last,
                single_line: first == last,
            };
            self.check(target, loc.start() as usize);
        }
    }
}

#[cfg(test)]
mod tests;
