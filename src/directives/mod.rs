//! `# rubocop:` directive comments: which offenses they disable, and
//! `Lint/RedundantCopDisableDirective`, the pass that reports directives
//! that disable nothing.
//!
//! Ruby bridge workers run cops with `ignore_disable_comments` and return
//! every offense; Rust decides which are disabled. Per file:
//!
//! 1. `comments(&parse)`: the comment list (as Parser lists it).
//! 2. `CommentConfig::new(...)`: directives, disabled line ranges, opt-ins.
//!    Cops it opts in (`cop_opted_in`) run on the file even when the config
//!    disables them (`Team#roundup_relevant_cops`).
//! 3. For each offense, `offense_disabled(cop, begin, end)`; a disabled
//!    offense gets no correction and is dropped from the report.
//! 4. When `redundant_check_runs(...)`, `redundant_disables(...)` over all
//!    offenses, disabled ones included (minus corrected ones). Its offenses
//!    are themselves subject to directives (`DirectiveOffense::disabled`).
//!
//! Port of `lib/rubocop/comment_config.rb` (+ `comment_config/*`),
//! `directive_comment.rb`, `cop/lint/redundant_cop_disable_directive.rb`
//! and the parts of `runner.rb`, `cop/base.rb` and `cop/team.rb` that
//! decide when they apply, from RuboCop 1.92.3.

mod comment_config;
mod comments;
mod directive;
mod lines;
mod names;
mod redundant;
mod registry;

#[cfg(test)]
mod difftest;
#[cfg(test)]
mod difftest_cli;
#[cfg(test)]
mod tests;

pub use comment_config::{CommentConfig, DirRef, DirectiveRange, NEG_INF, POS_INF};
pub use comments::{Comment, comments};
pub use directive::{DirectiveComment, MODES, Mode, before_comment, directive_regex};
pub use names::{
    AmbiguousCopName, Badge, find_similar_name, find_similar_names, qualified_cop_name,
    similar_cop_name,
};
pub use redundant::{
    DirectiveOffense, RedundantOptions, RedundantResult, redundant_check_runs, redundant_disables,
};
pub use registry::{CopIndex, CopRegistry, DirectiveConfig, StaticConfig};
