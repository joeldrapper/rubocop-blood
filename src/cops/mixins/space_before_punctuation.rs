//! `RuboCop::Cop::SpaceBeforePunctuation` (rubocop 1.92.3,
//! `lib/rubocop/cop/mixin/space_before_punctuation.rb`), with the part of
//! `RuboCop::Cop::PunctuationCorrector`
//! (`lib/rubocop/cop/correctors/punctuation_corrector.rb`) it uses.
//!
//! Upstream's including classes (`Layout/SpaceBeforeComma`,
//! `Layout/SpaceBeforeSemicolon`) only define `kind(token)`: the name of the
//! punctuation for the message, or `nil` for any other token. Here a cop
//! implements [`Punctuation`] for that and runs
//! [`SpaceBeforePunctuation::on_new_investigation`] from its
//! `investigate`; the settings upstream reads from other cops'
//! configuration on every call (`space_required_after_lcurly?`,
//! `space_required_after_lparen?`) are read once per configuration by
//! [`SpaceBeforePunctuation::new`].

use crate::config::{Config, Value};
use crate::cops::FileContext;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::tokens::{Token, Tokens};

/// The including class's side of the mixin.
pub trait Punctuation {
    /// The qualified cop name.
    fn cop_name(&self) -> &'static str;
    /// The including class's `kind(token)`: the punctuation's name in the
    /// message (`'comma'`), or `None` (`nil`) for a token the cop ignores.
    fn kind(&self, token: &Token) -> Option<&'static str>;
}

/// `SPACE_INSIDE_PARENS_STYLES`.
const SPACE_INSIDE_PARENS_STYLES: &[&str] = &["space", "compact"];

/// The mixin's configuration-dependent answers, for one resolved
/// configuration.
#[derive(Debug, Clone, Default)]
pub struct SpaceBeforePunctuation {
    /// `space_required_after_lcurly?`.
    pub space_required_after_lcurly: bool,
    /// `space_required_after_lparen?`.
    pub space_required_after_lparen: bool,
}

impl SpaceBeforePunctuation {
    pub fn new(config: &Config) -> SpaceBeforePunctuation {
        // `cfg = config.for_cop('Layout/SpaceInsideBlockBraces');
        //  style = cfg['EnforcedStyle'] || 'space'; style == 'space'`
        let braces = config.for_cop_owned("Layout/SpaceInsideBlockBraces");
        let lcurly = match braces.get("EnforcedStyle") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => true,
            Some(v) => is_str(v, "space"),
        };
        // `style = config.for_enabled_cop('Layout/SpaceInsideParens')['EnforcedStyle'];
        //  SPACE_INSIDE_PARENS_STYLES.include?(style)`
        let lparen = config.cop_enabled_in_config("Layout/SpaceInsideParens")
            && config
                .for_cop_owned("Layout/SpaceInsideParens")
                .get("EnforcedStyle")
                .is_some_and(|v| SPACE_INSIDE_PARENS_STYLES.iter().any(|s| is_str(v, s)));
        SpaceBeforePunctuation {
            space_required_after_lcurly: lcurly,
            space_required_after_lparen: lparen,
        }
    }

    /// `on_new_investigation`: an offense for every space before a token
    /// the cop's `kind` names, each corrected by
    /// [`PunctuationCorrector::remove_space`].
    pub fn on_new_investigation(
        &self,
        file: &FileContext<'_>,
        cop: &dyn Punctuation,
    ) -> Vec<Offense> {
        let tokens = file.tokens();
        let len = file.source.raw.len();
        let mut offenses = vec![];
        self.each_missing_space(tokens, cop, |token, begin, end| {
            // `format(MSG, token: kind(token))`
            let kind = cop.kind(token).unwrap_or_default();
            let mut corrector = Corrector::new(len);
            PunctuationCorrector::remove_space(&mut corrector, begin, end);
            offenses.push(Offense {
                cop_name: cop.cop_name().to_string(),
                severity: Severity::Convention,
                message: format!("Space found before {kind}."),
                begin,
                end,
                correctable: true,
                corrector: Some(corrector),
                ..Default::default()
            });
        });
        offenses
    }

    /// `each_missing_space(processed_source.sorted_tokens)`: yields the
    /// punctuation token and `pos_before_punctuation` (as byte offsets).
    fn each_missing_space(
        &self,
        tokens: &Tokens<'_>,
        cop: &dyn Punctuation,
        mut yield_: impl FnMut(&Token, usize, usize),
    ) {
        // `tokens.each_cons(2)`
        for i in 1..tokens.len() {
            let (token1, token2) = (tokens.sorted_at(i - 1), tokens.sorted_at(i));
            if cop.kind(token2).is_none() {
                continue;
            }
            if !space_missing(tokens, token1, token2) {
                continue;
            }
            if self.space_required_after(token1) {
                continue;
            }
            // `range_between(token1.end_pos, token2.begin_pos)`
            yield_(token2, token1.end, token2.begin);
        }
    }

    /// `space_required_after?(token)`.
    fn space_required_after(&self, token: &Token) -> bool {
        if token.left_curly_brace() {
            return self.space_required_after_lcurly;
        }
        if token.left_parens() {
            return self.space_required_after_lparen;
        }
        false
    }
}

/// `space_missing?(token1, token2)`: `same_line?` compares the lines the
/// tokens begin on (`token.line`).
fn space_missing(tokens: &Tokens<'_>, token1: &Token, token2: &Token) -> bool {
    tokens.line(token1) == tokens.line(token2) && token2.begin > token1.end
}

/// A configuration value `== 'string'` (a Ruby `String`).
fn is_str(v: &Value, s: &str) -> bool {
    matches!(v, Value::Str(x) if x == s)
}

/// `RuboCop::Cop::PunctuationCorrector` (only what
/// `SpaceBeforePunctuation` uses; `add_space` and `swap_comma` are not
/// ported here).
pub struct PunctuationCorrector;

impl PunctuationCorrector {
    /// `remove_space(corrector, space_before)`: `corrector.remove(space_before)`.
    pub fn remove_space(corrector: &mut Corrector, begin: usize, end: usize) {
        // The range is a gap between two tokens of the source, so it is
        // always within bounds and the corrector is fresh.
        let _ = corrector.remove(begin, end);
    }
}
