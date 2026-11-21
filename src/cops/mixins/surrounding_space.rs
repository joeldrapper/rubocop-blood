//! `RuboCop::Cop::SurroundingSpace` (`lib/rubocop/cop/mixin/surrounding_space.rb`)
//! and `RuboCop::Cop::SpaceCorrector` (`lib/rubocop/cop/correctors/space_corrector.rb`),
//! rubocop 1.92.3, over [`crate::tokens`].
//!
//! The mixin is two halves:
//!
//! - pure helpers over the source and the tokens ([`side_space_range`],
//!   [`reposition`], [`extra_space`], [`empty_brackets`],
//!   [`offending_empty_space`], ...), free functions taking the source
//!   bytes (`SourceFile::raw`) and tokens;
//! - the offense-adding methods (`space_offense`, `no_space_offenses`,
//!   `space_offenses`, `empty_offenses`, `empty_offense`), which call
//!   `add_offense` and the cop's `autocorrect(corrector, node)`, and keep the
//!   cop's `ignore_node` state. Those are methods of [`SurroundingSpace`],
//!   which also does what `Cop::Base#add_offense` does for them: drop a
//!   second offense at a range already reported (`current_offense_locations`)
//!   and run the corrector block only when no directive disables the range
//!   (`enabled_lines?`). The cop's `autocorrect` is passed in as a closure
//!   (`&dyn Fn(&mut Corrector) -> Result<..>`), so the cop keeps its own
//!   state; a node is identified by any key `K` that is unique per node
//!   (upstream compares nodes by identity in `ignored_node?`), usually its
//!   `(begin, end)`.
//!
//! The `SpaceCorrector` functions ([`empty_corrections`], [`remove_space`],
//! [`add_space`]) make the same `Corrector` calls upstream's do.
//!
//! # Positions
//!
//! Upstream works on `processed_source.buffer.source` (CRLF turned into LF)
//! in character offsets; everything here takes byte offsets into the raw
//! source. Every character these helpers look at is ASCII, so the two agree,
//! except that a CRLF is one `"\n"` upstream: [`reposition`] with
//! `include_newlines` steps over a whole CRLF, and never stops between its
//! two bytes.
//!
//! # `autocorrect_with_disable_uncorrectable?`
//!
//! `no_space_offenses` and `space_offenses` skip the right-hand offense
//! under `--disable-uncorrectable` when the left side is not ok. The runner
//! sends every cop to the bridge for such runs, so it is always false here.

use crate::cops::FileContext;
use crate::cops::util::is_space;
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use crate::tokens::Token;
use std::borrow::Borrow;
use std::collections::HashSet;
use std::hash::Hash;

/// `SurroundingSpace::NO_SPACE_COMMAND`.
pub const NO_SPACE_COMMAND: &str = "Do not use";
/// `SurroundingSpace::SPACE_COMMAND`.
pub const SPACE_COMMAND: &str = "Use";

/// `SINGLE_SPACE_REGEXP` (`/[ \t]/`) on one character.
pub fn single_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t')
}

/// The `side:` of `side_space_range` and `space_offense`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    /// `:left`: the space before the range.
    Left,
    /// `:right`: the space after the range.
    Right,
    /// `:none` (any other value upstream): the range itself.
    None,
}

/// `reposition(src, pos, step, include_newlines:)`: from `pos`, steps over
/// spaces and tabs (and newlines with `include_newlines`) backwards
/// (`forward == false`, upstream's `step == -1`, looking at the character
/// before `pos`) or forwards (looking at the character at `pos`). Upstream's
/// wrap-around on `src[-1]` at position 0 always ends at 0, as here.
pub fn reposition(src: &[u8], mut pos: usize, forward: bool, include_newlines: bool) -> usize {
    if forward {
        loop {
            match src.get(pos) {
                Some(&b) if single_space(b) || (include_newlines && b == b'\n') => pos += 1,
                // CRLF: one "\n" in the buffer's source.
                Some(b'\r') if include_newlines && src.get(pos + 1) == Some(&b'\n') => pos += 2,
                _ => return pos,
            }
        }
    } else {
        while pos > 0 {
            let b = src[pos - 1];
            if single_space(b) {
                pos -= 1;
            } else if include_newlines && b == b'\n' {
                pos -= 1;
                if pos > 0 && src[pos - 1] == b'\r' {
                    pos -= 1;
                }
            } else {
                break;
            }
        }
        pos
    }
}

/// `side_space_range(range:, side:, include_newlines:)`: the space to the
/// `side` of `begin..end` (from [`reposition`]), or the range itself for
/// [`Side::None`].
pub fn side_space_range(
    src: &[u8],
    begin: usize,
    end: usize,
    side: Side,
    include_newlines: bool,
) -> (usize, usize) {
    match side {
        Side::Left => (reposition(src, begin, false, include_newlines), begin),
        Side::Right => (end, reposition(src, end, true, include_newlines)),
        Side::None => (begin, end),
    }
}

/// `token.space_after?` (`/\G\s/` at `end_pos`).
pub fn space_after(src: &[u8], token: &Token) -> bool {
    src.get(token.end).is_some_and(|&b| is_space(b))
}

/// `token.space_before?` (`/\G\s/` at `begin_pos - 1`, or at 0 for a token
/// at 0).
pub fn space_before(src: &[u8], token: &Token) -> bool {
    src.get(token.begin.saturating_sub(1))
        .is_some_and(|&b| is_space(b))
}

/// `extra_space?(token, side)`: for [`Side::Left`] (a left token), whether a
/// space or tab follows it; otherwise (a right token), whether one precedes
/// it. A newline does not count (`String(token.space_after?)` is `"\n"`,
/// which `SINGLE_SPACE_REGEXP` rejects). `false` without a token.
pub fn extra_space(src: &[u8], token: Option<&Token>, side: Side) -> bool {
    let Some(token) = token else {
        return false;
    };
    let pos = if side == Side::Left {
        token.end
    } else {
        token.begin.saturating_sub(1)
    };
    src.get(pos).is_some_and(|&b| single_space(b))
}

/// `tokens.index(token)`: the position of `token` (by identity, as upstream's
/// `Token` has no `==`) in `tokens`.
pub fn index_of<T: Borrow<Token>>(tokens: &[T], token: &Token) -> Option<usize> {
    tokens.iter().position(|t| std::ptr::eq(t.borrow(), token))
}

/// `empty_brackets?(left, right, tokens:)`: `right` directly follows `left`
/// in `tokens` (upstream's default is `processed_source.tokens`, i.e.
/// `Tokens::as_slice`).
pub fn empty_brackets<T: Borrow<Token>>(tokens: &[T], left: &Token, right: &Token) -> bool {
    match (index_of(tokens, left), index_of(tokens, right)) {
        (Some(l), Some(r)) => l + 1 == r,
        // `left_index == right_index - 1` with a nil left index.
        _ => false,
    }
}

/// `offending_empty_space?(config, left, right)`.
pub fn offending_empty_space(
    src: &[u8],
    config: Option<&str>,
    left: &Token,
    right: &Token,
) -> bool {
    config == Some("space") && !space_between(src, left, right)
}

/// `offending_empty_no_space?(config, left, right)`.
pub fn offending_empty_no_space(config: Option<&str>, left: &Token, right: &Token) -> bool {
    config == Some("no_space") && !no_character_between(left, right)
}

/// `space_between?(left, right)`: exactly one space between them.
pub fn space_between(src: &[u8], left: &Token, right: &Token) -> bool {
    left.end + 1 == right.begin && src.get(left.end) == Some(&b' ')
}

/// `no_character_between?(left, right)`.
pub fn no_character_between(left: &Token, right: &Token) -> bool {
    left.end == right.begin
}

/// `format(message, command: command)` for a message with `%<command>s`.
pub fn format_command(message: &str, command: &str) -> String {
    message.replace("%<command>s", command)
}

/// A cop's `autocorrect(corrector, node)`, called with the node bound.
pub type Autocorrect<'f> = &'f dyn Fn(&mut Corrector) -> Result<(), CorrectorError>;

/// The offense-adding half of the mixin, with the state upstream keeps on
/// the cop (`current_offense_locations`, `ignored_nodes`). An `Err` from a
/// method is the exception upstream's corrector block would raise out of
/// `add_offense` (the offense is then not added, its location is).
pub struct SurroundingSpace<'a, 'c, K> {
    pub file: &'a FileContext<'c>,
    pub cop_name: &'static str,
    /// What `add_offense` gets (the department's).
    pub severity: Severity,
    pub offenses: Vec<Offense>,
    locations: HashSet<(usize, usize)>,
    ignored: HashSet<K>,
}

impl<'a, 'c, K: Eq + Hash + Copy> SurroundingSpace<'a, 'c, K> {
    pub fn new(file: &'a FileContext<'c>, cop_name: &'static str, severity: Severity) -> Self {
        SurroundingSpace {
            file,
            cop_name,
            severity,
            offenses: vec![],
            locations: HashSet::new(),
            ignored: HashSet::new(),
        }
    }

    /// The source the positions index.
    pub fn src(&self) -> &'a [u8] {
        &self.file.source.raw
    }

    /// `ignored_node?(node)`.
    pub fn ignored_node(&self, node: K) -> bool {
        self.ignored.contains(&node)
    }

    /// `ignore_node(node)`.
    pub fn ignore_node(&mut self, node: K) {
        self.ignored.insert(node);
    }

    /// `Cop::Base#add_offense(range, message:) { |corrector| block }`:
    /// `false` when the range was already reported. `block` runs only when
    /// no directive disables the range; an empty corrector leaves the
    /// offense uncorrectable.
    pub fn add_offense(
        &mut self,
        begin: usize,
        end: usize,
        message: String,
        block: impl FnOnce(&mut Self, &mut Corrector) -> Result<(), CorrectorError>,
    ) -> Result<bool, CorrectorError> {
        if !self.locations.insert((begin, end)) {
            return Ok(false);
        }
        let mut corrector = None;
        if self.file.offense_enabled(self.cop_name, begin, end) {
            let mut c = Corrector::new(self.file.source.raw.len());
            block(self, &mut c)?;
            if !c.is_empty() {
                corrector = Some(c);
            }
        }
        self.offenses.push(Offense {
            cop_name: self.cop_name.to_string(),
            severity: self.severity,
            message,
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
        Ok(true)
    }

    /// `space_offense(node, token, side, message, command)`: an offense at
    /// the space to the `side` of `token`, corrected by the node's whole
    /// `autocorrect` the first time the node is reported (later offenses of
    /// the node get an empty corrector, so are uncorrectable).
    pub fn space_offense(
        &mut self,
        node: K,
        token: &Token,
        side: Side,
        message: &str,
        command: &str,
        autocorrect: Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        let (begin, end) = side_space_range(self.src(), token.begin, token.end, side, false);
        self.add_offense(begin, end, format_command(message, command), |ss, c| {
            if !ss.ignored_node(node) {
                autocorrect(c)?;
            }
            ss.ignore_node(node);
            Ok(())
        })?;
        Ok(())
    }

    /// `no_space_offenses(node, left, right, message, start_ok:, end_ok:)`.
    #[allow(clippy::too_many_arguments)]
    pub fn no_space_offenses(
        &mut self,
        node: K,
        left: Option<&Token>,
        right: Option<&Token>,
        message: &str,
        start_ok: bool,
        end_ok: bool,
        autocorrect: Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        let src = self.src();
        if extra_space(src, left, Side::Left)
            && !start_ok
            && let Some(left) = left
        {
            self.space_offense(
                node,
                left,
                Side::Right,
                message,
                NO_SPACE_COMMAND,
                autocorrect,
            )?;
        }
        // `|| (autocorrect_with_disable_uncorrectable? && !start_ok)`: false.
        if !extra_space(src, right, Side::Right) || end_ok {
            return Ok(());
        }
        if let Some(right) = right {
            self.space_offense(
                node,
                right,
                Side::Left,
                message,
                NO_SPACE_COMMAND,
                autocorrect,
            )?;
        }
        Ok(())
    }

    /// `space_offenses(node, left, right, message, start_ok:, end_ok:)`.
    /// Upstream raises (`nil.pos`) where a missing token would be reported;
    /// callers pass `start_ok`/`end_ok` so that it is not.
    #[allow(clippy::too_many_arguments)]
    pub fn space_offenses(
        &mut self,
        node: K,
        left: Option<&Token>,
        right: Option<&Token>,
        message: &str,
        start_ok: bool,
        end_ok: bool,
        autocorrect: Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        let src = self.src();
        if !(extra_space(src, left, Side::Left) || start_ok)
            && let Some(left) = left
        {
            self.space_offense(node, left, Side::None, message, SPACE_COMMAND, autocorrect)?;
        }
        // `|| (autocorrect_with_disable_uncorrectable? && !start_ok)`: false.
        if extra_space(src, right, Side::Right) || end_ok {
            return Ok(());
        }
        if let Some(right) = right {
            self.space_offense(node, right, Side::None, message, SPACE_COMMAND, autocorrect)?;
        }
        Ok(())
    }

    /// `empty_offenses(node, left, right, message)`, with the cop's
    /// `empty_config` (`EnforcedStyleForEmptyBrackets`, or whatever the cop
    /// returns from `empty_config`).
    pub fn empty_offenses(
        &mut self,
        left: &Token,
        right: &Token,
        message: &str,
        empty_config: Option<&str>,
        autocorrect: Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        let (begin, end) = (left.begin, right.end);
        if offending_empty_space(self.src(), empty_config, left, right) {
            self.empty_offense(begin, end, message, "Use one", autocorrect)?;
        }
        if offending_empty_no_space(empty_config, left, right) {
            self.empty_offense(begin, end, message, "Do not use", autocorrect)?;
        }
        Ok(())
    }

    /// `empty_offense(node, range, message, command)`: corrected by the
    /// node's `autocorrect` every time (no `ignore_node`).
    pub fn empty_offense(
        &mut self,
        begin: usize,
        end: usize,
        message: &str,
        command: &str,
        autocorrect: Autocorrect<'_>,
    ) -> Result<(), CorrectorError> {
        self.add_offense(begin, end, format_command(message, command), |_, c| {
            autocorrect(c)
        })?;
        Ok(())
    }
}

/// `SpaceCorrector.empty_corrections(processed_source, corrector,
/// empty_config, left, right)`.
pub fn empty_corrections(
    src: &[u8],
    corrector: &mut Corrector,
    empty_config: Option<&str>,
    left: &Token,
    right: &Token,
) -> Result<(), CorrectorError> {
    let (begin, end) = (left.end, right.begin);
    if offending_empty_space(src, empty_config, left, right) {
        corrector.remove(begin, end)?;
        corrector.insert_after(left.begin, left.end, " ")?;
    } else if offending_empty_no_space(empty_config, left, right) {
        corrector.remove(begin, end)?;
    }
    Ok(())
}

/// `SpaceCorrector.remove_space(processed_source, corrector, left, right)`.
/// The check is `space_after?`/`space_before?` (any `\s`), the removed range
/// only spaces and tabs (empty, so a no-op, for a newline).
pub fn remove_space(
    src: &[u8],
    corrector: &mut Corrector,
    left: &Token,
    right: &Token,
) -> Result<(), CorrectorError> {
    if space_after(src, left) {
        let (b, e) = side_space_range(src, left.begin, left.end, Side::Right, false);
        corrector.remove(b, e)?;
    }
    if !space_before(src, right) {
        return Ok(());
    }
    let (b, e) = side_space_range(src, right.begin, right.end, Side::Left, false);
    corrector.remove(b, e)
}

/// `SpaceCorrector.add_space(processed_source, corrector, left, right)`.
pub fn add_space(
    src: &[u8],
    corrector: &mut Corrector,
    left: &Token,
    right: &Token,
) -> Result<(), CorrectorError> {
    if !space_after(src, left) {
        corrector.insert_after(left.begin, left.end, " ")?;
    }
    if space_before(src, right) {
        return Ok(());
    }
    corrector.insert_before(right.begin, right.end, " ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reposition_matches_upstream() {
        let src = b"[ \t a  \n\n ]";
        assert_eq!(reposition(src, 1, true, false), 4);
        assert_eq!(reposition(src, 10, false, false), 9);
        assert_eq!(reposition(src, 10, false, true), 5);
        assert_eq!(reposition(src, 5, true, true), 10);
        assert_eq!(reposition(b"  x", 0, false, true), 0);
        // CRLF is one newline, a lone CR is not one.
        let crlf = b"[\r\n  [a]\r\n]";
        assert_eq!(reposition(crlf, 1, true, true), 5);
        assert_eq!(reposition(crlf, 10, false, true), 8);
        assert_eq!(reposition(b"[\r a]", 1, true, true), 1);
    }

    #[test]
    fn side_space_range_sides() {
        let src = b"[  a ]";
        assert_eq!(side_space_range(src, 0, 1, Side::Right, false), (1, 3));
        assert_eq!(side_space_range(src, 5, 6, Side::Left, false), (4, 5));
        assert_eq!(side_space_range(src, 5, 6, Side::None, false), (5, 6));
    }
}
