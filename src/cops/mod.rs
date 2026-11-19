//! Native cops: the hook milestone 3 ports plug into.
//!
//! The runner (`src/runner/`) decides, per file, which cops are enabled
//! exactly as upstream's `Registry`/`Team` would. Every enabled cop listed in
//! [`REGISTRY`] runs here, in Rust, on Prism's AST; every other enabled cop
//! runs in a Ruby bridge worker. `RUBOCOP_NATIVE_BRIDGE_ONLY=1` sends every
//! cop to the bridge (the differential harness's baseline mode).
//!
//! # Adding a cop
//!
//! 1. Write `src/cops/<department>_<cop_name>.rs` with a unit struct that
//!    implements [`NativeCop`] (see `style_string_literals.rs`), and add it
//!    to [`REGISTRY`]. Nothing else in the runner changes.
//! 2. Run the differential harness (`bench/difftest.rb`, default mode) on
//!    the corpus: the cop must give zero diffs against the bridge-only
//!    baseline and upstream.
//!
//! # What the runner does for you
//!
//! - Enablement: `Enabled`, `pending`/`NewCops`, `preview`, `--only`,
//!   `--except`, `--safe`, `StyleGuideCopsOnly`, opt-in through
//!   `# rubocop:enable`. A cop is only asked about files it is enabled for.
//! - Relevance: the cop's `Include`/`Exclude` and `requires_gem`
//!   (`Cop::Base#relevant_file?`), and the class's minimum/maximum target
//!   Ruby and Rails versions as recorded in `vendor/rubocop/registry.json`.
//! - Syntax: a cop never sees a file Prism rejects, or one the worker's
//!   parser rejects for the target Ruby (upstream runs no cop but
//!   `Lint/Syntax` on those); such files go to the bridge whole.
//! - Disable comments, `Lint/RedundantCopDisableDirective`, sorting.
//! - Configuration overrides of the generic keys: `Severity` (as
//!   `Cop::Base#find_severity`), `AutoCorrect` (`false`/`disabled` makes the
//!   offense uncorrectable and drops its edits, as `Cop::Base#use_corrector`
//!   and `#new_offense` do), and message annotation (cop name prefix,
//!   `Details` with `-E`/`ExtraDetails`, style guide links with
//!   `-S`/`DisplayStyleGuide`), as `MessageAnnotator` does.
//!
//! # What a cop must return
//!
//! [`ConfiguredCop::investigate`] returns the offenses upstream's cop adds
//! for the file, in any order, each with:
//!
//! - `cop_name`: the cop's qualified name;
//! - `severity`: what upstream's `add_offense` would get before the
//!   `Severity` override: the department default (`DEPARTMENT_SEVERITIES`:
//!   `Lint` and `Security` warning, `Metrics` refactor, everything else
//!   convention) unless the cop passes `severity:` itself;
//! - `message`: the bare message (no `Cop/Name: ` prefix, no details);
//! - `begin`/`end`: the offense range as byte offsets into
//!   `SourceFile::raw` (upstream's character offsets are converted at the
//!   reporting boundary; CRLF and non-UTF-8 encodings are handled there);
//! - `correctable: true` and `edits` when upstream's cop yields a corrector
//!   for the offense (byte ranges into the raw source, non-overlapping);
//! - `global: true` for `add_global_offense` (begin = end = 0).
//!
//! A cop drops a second offense at a range it already reported, as
//! `Cop::Base#add_offense` does (`current_offense_locations`).
//!
//! # Tokens
//!
//! A cop that walks `processed_source.tokens` (most of `Layout`) calls
//! [`FileContext::tokens`]: the same token types, ranges, texts and order
//! upstream's cops get, for the file's target Ruby and `ParserEngine`. The
//! API and how it was verified are in `src/tokens/mod.rs` and
//! `docs/tokens.md`.
//!
//! # Configuration
//!
//! [`NativeCop::configure`] is called once per distinct resolved
//! configuration with `Config#for_badge(cop)` (the department section
//! merged under the cop's own section, i.e. upstream's `cop_config`) and
//! the whole `Config` (for `AllCops` keys, target Ruby version and the
//! like). Read parameters with `CopConfig::{get,str,bool,int,strings}`.
//! Return `Err` for a configuration the cop cannot handle natively (an
//! unexpected `EnforcedStyle`, say): the runner then sends the cop to the
//! bridge for that configuration, so upstream's own behaviour (including
//! its error) is reproduced.

pub mod style_string_literals;

use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use crate::source::SourceFile;
use std::path::Path;

/// One file, as a native cop sees it.
#[allow(dead_code)] // not every cop needs every field
pub struct FileContext<'a> {
    /// The path upstream gives the cop (`processed_source.file_path`):
    /// absolute, as target discovery found it.
    pub path: &'a Path,
    pub source: &'a SourceFile,
    /// Prism's parse of `source.raw`, without errors.
    pub parse: &'a ruby_prism::ParseResult<'a>,
    pub config: &'a Config,
    /// `processed_source.tokens`, built on first use by [`Self::tokens`].
    pub tokens: std::cell::OnceCell<crate::tokens::Tokens<'a>>,
}

impl<'a> FileContext<'a> {
    pub fn new(
        path: &'a Path,
        source: &'a SourceFile,
        parse: &'a ruby_prism::ParseResult<'a>,
        config: &'a Config,
    ) -> FileContext<'a> {
        FileContext {
            path,
            source,
            parse,
            config,
            tokens: std::cell::OnceCell::new(),
        }
    }

    /// The file's tokens as upstream's cops see them (Parser gem types and
    /// texts, upstream's order), lexed once per file on first use. See
    /// [`crate::tokens`] and `docs/tokens.md`.
    #[allow(dead_code)] // used by token-based cops as they are ported
    pub fn tokens(&self) -> &crate::tokens::Tokens<'a> {
        self.tokens.get_or_init(|| {
            crate::tokens::Tokens::for_file(
                &self.source.raw,
                self.source.line_index(),
                &self.parse.node(),
                self.config,
            )
        })
    }
}

/// A native cop (stateless; registered in [`REGISTRY`]).
pub trait NativeCop: Send + Sync {
    /// The qualified cop name, e.g. `Style/StringLiterals`.
    fn name(&self) -> &'static str;
    /// Builds the cop for one resolved configuration.
    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String>;
}

/// A native cop with its configuration read, shared by the runner's threads.
pub trait ConfiguredCop: Send + Sync {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense>;
}

/// Every native cop.
pub static REGISTRY: &[&dyn NativeCop] = &[&style_string_literals::StringLiterals];

/// The native implementation of `name`, if any.
pub fn find(name: &str) -> Option<&'static dyn NativeCop> {
    REGISTRY.iter().copied().find(|c| c.name() == name)
}

/// `RUBOCOP_NATIVE_BRIDGE_ONLY=1`: run every cop through the bridge.
pub fn bridge_only() -> bool {
    std::env::var_os("RUBOCOP_NATIVE_BRIDGE_ONLY").is_some_and(|v| v == "1")
}
