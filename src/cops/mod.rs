//! Native cops: the hook milestone 3 ports plug into.
//!
//! The runner (`src/runner/`) decides, per file, which cops are enabled
//! exactly as upstream's `Registry`/`Team` would. Every enabled cop listed in
//! [`ALL`] with a native implementation runs here, in Rust, on Prism's AST; every other enabled cop
//! runs in a Ruby bridge worker. `RUBOCOP_NATIVE_BRIDGE_ONLY=1` sends every
//! cop to the bridge (the differential harness's baseline mode).
//!
//! # The cop files
//!
//! Every core cop of the pinned RuboCop has its own file,
//! `src/cops/<department>_<cop_name>.rs`, declared once in the generated section
//! at the end of this file (`ruby bench/cops_scaffold.rb`). Each file defines
//! `pub const COP: super::Cop`. A cop that is not native yet is a stub with
//! [`Cop::BRIDGE`]: the runner sends it to the Ruby bridge, exactly as if it
//! had no file, and a stub costs nothing at run time.
//!
//! # Porting a cop
//!
//! A port edits only its cop's file; this file and `COPS.md` stay as they
//! are.
//!
//! 1. Claim the cop: `pub const COP: super::Cop = super::Cop { status:
//!    super::Status::Porting, ..super::Cop::BRIDGE };` (still the bridge).
//! 2. Replace the stub with a unit struct that implements [`NativeCop`] (see
//!    `style_string_literals.rs`) and point `COP` at it: `native:
//!    Some(&TheCop)`, `status: super::Status::Ported`, and `notes` for
//!    anything `COPS.md` should show.
//! 3. Run the differential harness (`bench/difftest.rb`, default mode) on
//!    the corpus: the cop must give zero diffs against the bridge-only
//!    baseline and upstream. `Verified` means zero diffs on the full corpus
//!    with the cop's options exercised.
//!
//! `COPS.md` and `cops.json` are generated from the cop files
//! (`ruby bench/cops_table.rb`, which reads `status` and `notes` from each
//! `COP`), and CI regenerates them on `main` after every merge.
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
//!   `Lint/Syntax` on those). At a Prism target, when every cop in the
//!   team is a core cop, the runner reports `Lint/Syntax` for them natively
//!   (`lint_syntax::prism_offenses`); otherwise they go to the bridge whole.
//! - Disable comments, `Lint/RedundantCopDisableDirective`, sorting.
//! - Autocorrect: whether the cop corrects in this run (`-a`/`-A`,
//!   `AutoCorrect`, `Safe`/`SafeAutoCorrect`, from the cop's
//!   `support_autocorrect?` recorded in `vendor/rubocop/autocorrect.json`),
//!   offense status (`[Corrected]`), merging each offense's correction into
//!   the cop's corrector and the cops' correctors in team order
//!   (`autocorrect_incompatible_with` included), and the correction loop.
//!   A cop's `investigate` is the same with and without autocorrect.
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
//! - `message_state`: `None` for a plain UTF-8 message. A message that
//!   quotes non-ASCII bytes of a `# encoding: binary` source is a binary
//!   Ruby string upstream, written out byte for byte (or making a formatter
//!   raise): quote such text with `SourceFile::quote` (or `exact_text` when
//!   the correction uses it too, turned back into bytes with `text_bytes`),
//!   and set the state of the string upstream's cop builds
//!   (`State::FORMATTED_BINARY` for `format`, `State::BINARY` for
//!   interpolation); see `src/rstring.rs`;
//! - `begin`/`end`: the offense range as byte offsets into
//!   `SourceFile::raw` (upstream's character offsets are converted at the
//!   reporting boundary; CRLF and non-UTF-8 encodings are handled there);
//! - `correctable: true` and its correction when upstream's cop yields a
//!   corrector for the offense: either `edits` (byte ranges into the raw
//!   source, non-overlapping), when upstream only calls `replace`/`remove`
//!   on it, or `corrector` (a [`crate::corrector::Corrector`], built with
//!   the same calls upstream's makes: `insert_before`, `insert_after`,
//!   `wrap`, `swap`, ...) when it inserts. The difference matters when
//!   corrections are merged: two insertions at one position combine, while
//!   two different replacements of one range clobber. Replacement text is
//!   UTF-8, as upstream's buffer text is. A cop that needs the corrected
//!   text itself (upstream cops that build a correction and reparse it)
//!   uses the same type in memory: `Corrector::new(source.raw.len())`, the
//!   calls (each returns `Err` where upstream raises `ClobberingError` or
//!   `IndexError`), `merge`, then `rewrite(&source.raw)`. Don't write a
//!   separate rewriter;
//! - `global: true` for `add_global_offense` (begin = end = 0).
//!
//! A cop drops a second offense at a range it already reported, as
//! `Cop::Base#add_offense` does (`current_offense_locations`).
//!
//! # Errors
//!
//! A native cop that reproduces an upstream exception rescued by
//! `Commissioner` (`with_cop_error_handling`) records it here with
//! [`FileContext::cop_error`]: the cop name, the line and column upstream
//! prints (`node.loc.line` / `node.loc.column` of the node whose callback
//! raised), and the exception's class and message. The runner reports it as
//! it reports a bridge cop's error (the stderr line, the end-of-run summary).
//! Whatever upstream's callback had added before raising stays added; the
//! cop stops where upstream's callback stopped. When the exception comes
//! from a corrector block, ask [`FileContext::enabled_lines`] first:
//! upstream does not run the block for an offense a directive disables.
//! An exception from `on_investigation_end`, which has no node, goes to
//! [`FileContext::cop_error_at_end`] instead: upstream reports it after the
//! walk's.
//!
//! # Directives
//!
//! The runner marks offenses on disabled lines itself, so a cop just
//! reports them. A cop asks about directives only when upstream's behaviour
//! depends on them, and then through one of three [`FileContext`] methods,
//! named after what upstream calls:
//!
//! - [`FileContext::enabled_lines`]`(cop, begin, end)` is `Base#enabled_lines?`:
//!   `add_offense` yields the corrector block only when this holds, so a
//!   block with side effects (`ignore_node`, state that later offenses read,
//!   an exception) runs them only then.
//! - [`FileContext::enabled_line`]`(cop, line0)` is `Base#enabled_line?`, for
//!   cops that call it, or `add_global_offense`-style checks of one line.
//! - [`FileContext::cop_enabled_at_line`]`(cop, line0)` is
//!   `processed_source.comment_config.cop_enabled_at_line?`, which some cops
//!   call directly about another cop. Unlike the two above, it does not
//!   become true everywhere under `--ignore-disable-comments`.
//!
//! Cops that inspect the directives themselves (`Style/DirectiveScope`,
//! the redundant-directive cops) read [`FileContext::comment_config`].
//!
//! # The shared walk
//!
//! Walking the whole tree costs about as much as a typical cop's own
//! work, so cops don't walk it themselves: [`FileContext::nodes`] gives
//! every node of the file, walked once ([`nodes::NodeIndex`]), in the order
//! a `ruby_prism::Visit` reaches them, with each node's Prism parent and
//! subtree. A cop that upstream runs `on_send` for loops over
//! `file.nodes().of(nodes::Kind::CallNode)`; one with callbacks for several
//! types loops over `ids_of_any(&[..])`, which merges them in walk order.
//! `parent`/`ancestors` replace an ancestor stack, and `subtree`/`contains`
//! replace skipping a subtree. Cops still run one at a time in team order,
//! so a cop's offenses, errors and corrections come out as before.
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

use crate::config::{Config, CopConfig};
use crate::directives::CommentConfig;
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
    /// Every node of the tree, walked once per file on first use by
    /// [`Self::nodes`] (the shared walk, [`nodes`]).
    pub nodes: std::cell::OnceCell<nodes::NodeIndex<'a>>,
    /// `processed_source.tokens`, built on first use by [`Self::tokens`].
    pub tokens: std::cell::OnceCell<crate::tokens::Tokens<'a>>,
    /// The Parser-shaped tree the `VariableForce` cops share, built on
    /// first use by [`Self::variable_force_tree`].
    pub variable_force_tree: std::cell::OnceCell<mixins::variable_force::Tree<'a>>,
    /// Upstream cop errors reproduced by native cops ([`Self::cop_error`]),
    /// drained by the runner after each cop.
    pub errors: std::cell::RefCell<Vec<CopError>>,
    /// Those raised in `on_investigation_end` ([`Self::cop_error_at_end`]).
    pub end_errors: std::cell::RefCell<Vec<CopError>>,
    /// The file's directives (`processed_source.comment_config`), even with
    /// `--ignore-disable-comments`. Cops that ask whether a cop is enabled
    /// use [`Self::enabled_line`], [`Self::enabled_lines`] or
    /// [`Self::cop_enabled_at_line`]; this is for cops that inspect the
    /// directives themselves.
    pub comment_config: Option<&'a CommentConfig>,
    /// `--ignore-disable-comments`: upstream's `enabled_line?` is then true
    /// for every line.
    pub ignore_disable_comments: bool,
    /// Whether autocorrection runs (upstream's `autocorrect?`). A few cops
    /// (`Layout/IndentationWidth`) offer fewer corrections when it does.
    pub autocorrect: bool,
    /// `--stdin` (upstream's `@options.key?(:stdin)`, which
    /// `Lint/ScriptPermission` checks).
    pub stdin: bool,
    /// Whether upstream inspects this run's files in parallel
    /// (`Runner#run_in_parallel?`), which loads `concurrent-ruby` into the
    /// process (`Lint/ShadowedException` resolves constants in it).
    pub parallel: bool,
    /// The run's registry options (`--only`, `--safe`, pending and preview
    /// flags), for cops that ask `processed_source.registry.enabled?` about
    /// another cop. `None` outside a run: default options.
    pub registry: Option<&'a crate::config::RegistryOptions>,
    /// Corrections tied to no offense ([`Self::correct`]), drained by the
    /// runner after each cop.
    pub corrections: std::cell::RefCell<Vec<CorrectionOnly>>,
    /// The cops of [`mixins::variable_force::JOINING_COPS`] that share
    /// upstream's one `VariableForce` with the cop being run on this file
    /// (the native cops of its `Commissioner`: correcting or not), in team
    /// order; set by the runner. See `VariableForce::run_joined`.
    pub force_cops: std::cell::RefCell<Vec<&'static str>>,
    /// Where `Lint/UselessAssignment`'s hook raises on this file (the
    /// ordinal of the `after_leaving_scope` call), computed once by
    /// `VariableForce::run_joined`.
    pub vf_abort: std::cell::OnceCell<Option<usize>>,
}

/// A correction a cop makes with upstream's `Base#correct(range)` outside
/// `add_offense` (`Style/BisectedAttrAccessor` corrects in `after_class`).
#[derive(Debug, Clone)]
pub struct CorrectionOnly {
    /// Where the node the cop was visiting starts: a `ClobberingError` is
    /// reported there, and drops the corrections the same visit makes
    /// after it.
    pub visited_at: usize,
    pub corrector: crate::corrector::Corrector,
}

/// An exception upstream's cop raises and `Commissioner` rescues.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CopError {
    /// The qualified cop name.
    pub cop: &'static str,
    /// 1-based line of the node whose callback raised (`node.loc.line`).
    pub line: Option<u64>,
    /// 0-based character column of that node (`node.loc.column`).
    pub column: Option<u64>,
    /// The exception's class, e.g. `NoMethodError`.
    pub class: String,
    /// The exception's message.
    pub message: String,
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
            nodes: std::cell::OnceCell::new(),
            tokens: std::cell::OnceCell::new(),
            variable_force_tree: std::cell::OnceCell::new(),
            errors: std::cell::RefCell::new(Vec::new()),
            end_errors: std::cell::RefCell::new(Vec::new()),
            comment_config: None,
            ignore_disable_comments: false,
            autocorrect: false,
            stdin: false,
            parallel: false,
            registry: None,
            corrections: std::cell::RefCell::new(Vec::new()),
            force_cops: std::cell::RefCell::new(Vec::new()),
            vf_abort: std::cell::OnceCell::new(),
        }
    }

    /// Upstream's `Base#correct(range) { |corrector| ... }` outside
    /// `add_offense`: when the cop autocorrects ([`Self::autocorrect`]),
    /// `corrector` joins the cop's corrections in the order given, with no
    /// directive check and no offense. Otherwise it is dropped. An empty
    /// corrector is dropped too (upstream's `corrector.empty?`).
    #[allow(dead_code)] // used by cops as they are ported
    pub fn correct(&self, visited_at: usize, corrector: crate::corrector::Corrector) {
        if self.autocorrect && !corrector.is_empty() {
            self.corrections.borrow_mut().push(CorrectionOnly {
                visited_at,
                corrector,
            });
        }
    }

    /// Upstream's `Base#enabled_lines?` for an offense of `cop` at bytes
    /// `begin..end`: whether no directive disables `cop` on any of its lines
    /// (always true with `--ignore-disable-comments`). See "Directives" in
    /// the module docs.
    #[allow(dead_code)] // used by cops as they are ported
    pub fn enabled_lines(&self, cop: &str, begin: usize, end: usize) -> bool {
        self.ignore_disable_comments
            || self
                .comment_config
                .is_none_or(|cc| !cc.offense_disabled(cop, begin, end))
    }

    /// The old name of [`Self::enabled_lines`].
    #[deprecated(note = "use `enabled_lines`")]
    #[allow(dead_code)]
    pub fn offense_enabled(&self, cop: &str, begin: usize, end: usize) -> bool {
        self.enabled_lines(cop, begin, end)
    }

    /// Records an upstream cop error (see the module docs, "Errors").
    #[allow(dead_code)] // used by cops that reproduce upstream exceptions
    pub fn cop_error(&self, error: CopError) {
        self.errors.borrow_mut().push(error);
    }

    /// [`Self::cop_error`] for an exception raised in
    /// `on_investigation_end`, which upstream reports after every error of
    /// the walk (`Commissioner#investigate` runs the callbacks in order).
    pub fn cop_error_at_end(&self, error: CopError) {
        self.end_errors.borrow_mut().push(error);
    }

    /// Upstream's `Base#enabled_line?` for `cop` at the 0-based `line0`:
    /// whether no directive disables it there (always true with
    /// `--ignore-disable-comments`). See "Directives" in the module docs.
    #[allow(dead_code)] // used by cops as they are ported
    pub fn enabled_line(&self, cop: &str, line0: usize) -> bool {
        self.ignore_disable_comments || self.cop_enabled_at_line(cop, line0)
    }

    /// `processed_source.comment_config.cop_enabled_at_line?` for `cop` at
    /// the 0-based `line0`, which upstream cops call directly about another
    /// cop (`IndentationConsistency` about `Layout/IndentationWidth`,
    /// `StatementModifier` about `Layout/LineLength`). Unlike
    /// [`Self::enabled_line`] it reads the directives even with
    /// `--ignore-disable-comments`.
    #[allow(dead_code)] // used by cops as they are ported
    pub fn cop_enabled_at_line(&self, cop: &str, line0: usize) -> bool {
        self.comment_config
            .is_none_or(|cc| cc.cop_enabled_at_line(cop, line0))
    }

    /// The file's nodes ([`nodes::NodeIndex`]), walked once per file on
    /// first use. Prefer this to walking `parse.node()` with a visitor of
    /// the cop's own: see "The shared walk" in the module docs.
    pub fn nodes(&self) -> &nodes::NodeIndex<'a> {
        self.nodes
            .get_or_init(|| nodes::NodeIndex::build(&self.parse.node()))
    }

    /// The file's tokens as upstream's cops see them (Parser gem types and
    /// texts, upstream's order), lexed once per file on first use. See
    /// [`crate::tokens`] and `docs/tokens.md`.
    #[allow(dead_code)] // used by token-based cops as they are ported
    pub fn tokens(&self) -> &crate::tokens::Tokens<'a> {
        self.tokens.get_or_init(|| {
            crate::tokens::Tokens::for_file(self.source, &self.parse.node(), self.config)
        })
    }

    /// [`mixins::variable_force::Tree::for_file`], built once per file.
    pub fn variable_force_tree(&self) -> &mixins::variable_force::Tree<'a> {
        self.variable_force_tree
            .get_or_init(|| mixins::variable_force::Tree::for_file(self))
    }
}

/// A native cop (stateless; referenced from its file's [`Cop`]).
pub trait NativeCop: Send + Sync {
    /// The qualified cop name, e.g. `Style/StringLiterals` (tests check it
    /// against the cop's entry in [`ALL`]).
    #[allow(dead_code)]
    fn name(&self) -> &'static str;
    /// Builds the cop for one resolved configuration.
    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn ConfiguredCop>, String>;
    /// Whether the cop's corrections run natively in `-a`/`-A` runs. Until
    /// a port says so, a cop that supports autocorrect runs in the bridge
    /// whenever the run autocorrects (it stays native otherwise): its
    /// corrections must build the same corrector tree as upstream's
    /// (`Offense::corrector`, or `edits` where upstream only replaces), and
    /// flattened edits that rewrite to the same text are not enough, because
    /// the team's merge decides clobbering on the tree. Return `true` once
    /// `bench/difftest.rb --autocorrect a` and `--autocorrect A` show 0 diffs
    /// with the cop native (`RUBOCOP_NATIVE_AUTOCORRECT=Dept/Name,...` or
    /// `=all` forces native corrections for a trial run).
    fn native_autocorrect(&self) -> bool {
        false
    }
}

/// Whether `cop` corrects natively in an autocorrecting run
/// ([`NativeCop::native_autocorrect`], or `RUBOCOP_NATIVE_AUTOCORRECT`).
pub fn native_autocorrect(cop: &dyn NativeCop) -> bool {
    static FORCED: std::sync::OnceLock<Option<Vec<String>>> = std::sync::OnceLock::new();
    let forced = FORCED.get_or_init(|| {
        std::env::var("RUBOCOP_NATIVE_AUTOCORRECT")
            .ok()
            .map(|v| v.split(',').map(|s| s.trim().to_string()).collect())
    });
    cop.native_autocorrect()
        || forced
            .as_ref()
            .is_some_and(|l| l.iter().any(|n| n == "all" || n == cop.name()))
}

/// A native cop with its configuration read, shared by the runner's threads.
pub trait ConfiguredCop: Send + Sync {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense>;

    /// Whether this cop runs in the bridge for a file with this source,
    /// where its native answer may differ from upstream's (case-insensitive
    /// patterns on text with special case folds:
    /// [`crate::config::regex::has_special_fold`]). Not for the
    /// `VariableForce` cops, which share one force.
    fn bridges_file(&self, _raw: &[u8]) -> bool {
        false
    }
}

/// Where a cop's port stands, as `COPS.md` reports it.
#[allow(dead_code)] // read by `bench/cops_table.rb` from the source
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// Runs in the Ruby bridge.
    Bridge,
    /// Claimed by a port in progress; runs wherever `native` says.
    Porting,
    /// Native, with zero diffs on the harness.
    Ported,
    /// Native, with zero diffs on the full corpus, options exercised.
    Verified,
}

/// One cop's entry, defined as `COP` in the cop's own file.
#[allow(dead_code)] // `status` and `notes` are read by `bench/cops_table.rb`
pub struct Cop {
    pub status: Status,
    /// The native implementation; `None` sends the cop to the bridge.
    pub native: Option<&'static dyn NativeCop>,
    /// Shown in `COPS.md`: diffs, caveats, links.
    pub notes: &'static str,
}

impl Cop {
    /// A cop that is not native: it runs in the Ruby bridge.
    pub const BRIDGE: Cop = Cop {
        status: Status::Bridge,
        native: None,
        notes: "",
    };
}

/// The native implementation of `name`, if any.
pub fn find(name: &str) -> Option<&'static dyn NativeCop> {
    let i = ALL.binary_search_by(|(n, _)| (*n).cmp(name)).ok()?;
    ALL[i].1.native
}

/// `RUBOCOP_NATIVE_BRIDGE_ONLY=1`: run every cop through the bridge.
pub fn bridge_only() -> bool {
    std::env::var_os("RUBOCOP_NATIVE_BRIDGE_ONLY").is_some_and(|v| v == "1")
}

/// Mixins shared by native cops.
pub mod mixins;
pub mod nodes;
/// Helpers shared by native cops.
pub mod util;

// BEGIN GENERATED by `ruby bench/cops_scaffold.rb`: do not edit by hand.
// Every core cop of RuboCop 1.92.3; each module is one cop's file.
pub mod bundler_duplicated_gem;
pub mod bundler_duplicated_group;
pub mod bundler_gem_comment;
pub mod bundler_gem_filename;
pub mod bundler_gem_version;
pub mod bundler_insecure_protocol_source;
pub mod bundler_ordered_gems;
pub mod gemspec_add_runtime_dependency;
pub mod gemspec_attribute_assignment;
pub mod gemspec_dependency_version;
pub mod gemspec_deprecated_attribute_assignment;
pub mod gemspec_development_dependencies;
pub mod gemspec_duplicated_assignment;
pub mod gemspec_ordered_dependencies;
pub mod gemspec_require_mfa;
pub mod gemspec_required_ruby_version;
pub mod gemspec_ruby_version_globals_usage;
pub mod layout_access_modifier_indentation;
pub mod layout_argument_alignment;
pub mod layout_array_alignment;
pub mod layout_assignment_indentation;
pub mod layout_begin_end_alignment;
pub mod layout_block_alignment;
pub mod layout_block_end_newline;
pub mod layout_case_indentation;
pub mod layout_class_structure;
pub mod layout_closing_heredoc_indentation;
pub mod layout_closing_parenthesis_indentation;
pub mod layout_comment_indentation;
pub mod layout_condition_position;
pub mod layout_def_end_alignment;
pub mod layout_dot_position;
pub mod layout_else_alignment;
pub mod layout_empty_comment;
pub mod layout_empty_line_after_guard_clause;
pub mod layout_empty_line_after_magic_comment;
pub mod layout_empty_line_after_multiline_condition;
pub mod layout_empty_line_between_defs;
pub mod layout_empty_lines;
pub mod layout_empty_lines_after_module_inclusion;
pub mod layout_empty_lines_around_access_modifier;
pub mod layout_empty_lines_around_arguments;
pub mod layout_empty_lines_around_attribute_accessor;
pub mod layout_empty_lines_around_begin_body;
pub mod layout_empty_lines_around_block_body;
pub mod layout_empty_lines_around_class_body;
pub mod layout_empty_lines_around_exception_handling_keywords;
pub mod layout_empty_lines_around_method_body;
pub mod layout_empty_lines_around_module_body;
pub mod layout_end_alignment;
pub mod layout_end_of_line;
pub mod layout_extra_spacing;
pub mod layout_first_argument_indentation;
pub mod layout_first_array_element_indentation;
pub mod layout_first_array_element_line_break;
pub mod layout_first_hash_element_indentation;
pub mod layout_first_hash_element_line_break;
pub mod layout_first_method_argument_line_break;
pub mod layout_first_method_parameter_line_break;
pub mod layout_first_parameter_indentation;
pub mod layout_hash_alignment;
pub mod layout_heredoc_argument_closing_parenthesis;
pub mod layout_heredoc_indentation;
pub mod layout_indentation_consistency;
pub mod layout_indentation_style;
pub mod layout_indentation_width;
pub mod layout_initial_indentation;
pub mod layout_leading_comment_space;
pub mod layout_leading_empty_lines;
pub mod layout_line_continuation_leading_space;
pub mod layout_line_continuation_spacing;
pub mod layout_line_end_string_concatenation_indentation;
pub mod layout_line_length;
pub mod layout_multiline_array_brace_layout;
pub mod layout_multiline_array_line_breaks;
pub mod layout_multiline_assignment_layout;
pub mod layout_multiline_block_layout;
pub mod layout_multiline_hash_brace_layout;
pub mod layout_multiline_hash_key_line_breaks;
pub mod layout_multiline_method_argument_line_breaks;
pub mod layout_multiline_method_call_brace_layout;
pub mod layout_multiline_method_call_indentation;
pub mod layout_multiline_method_definition_brace_layout;
pub mod layout_multiline_method_parameter_line_breaks;
pub mod layout_multiline_operation_indentation;
pub mod layout_parameter_alignment;
pub mod layout_redundant_line_break;
pub mod layout_rescue_ensure_alignment;
pub mod layout_single_line_block_chain;
pub mod layout_space_after_colon;
pub mod layout_space_after_comma;
pub mod layout_space_after_method_name;
pub mod layout_space_after_not;
pub mod layout_space_after_semicolon;
pub mod layout_space_around_block_parameters;
pub mod layout_space_around_equals_in_parameter_default;
pub mod layout_space_around_keyword;
pub mod layout_space_around_method_call_operator;
pub mod layout_space_around_operators;
pub mod layout_space_before_block_braces;
pub mod layout_space_before_brackets;
pub mod layout_space_before_comma;
pub mod layout_space_before_comment;
pub mod layout_space_before_first_arg;
pub mod layout_space_before_semicolon;
pub mod layout_space_in_lambda_literal;
pub mod layout_space_inside_array_literal_brackets;
pub mod layout_space_inside_array_percent_literal;
pub mod layout_space_inside_block_braces;
pub mod layout_space_inside_hash_literal_braces;
pub mod layout_space_inside_parens;
pub mod layout_space_inside_percent_literal_delimiters;
pub mod layout_space_inside_range_literal;
pub mod layout_space_inside_reference_brackets;
pub mod layout_space_inside_string_interpolation;
pub mod layout_trailing_empty_lines;
pub mod layout_trailing_whitespace;
pub mod lint_ambiguous_assignment;
pub mod lint_ambiguous_block_association;
pub mod lint_ambiguous_operator;
pub mod lint_ambiguous_operator_precedence;
pub mod lint_ambiguous_range;
pub mod lint_ambiguous_regexp_literal;
pub mod lint_argument_mismatch;
pub mod lint_array_literal_in_regexp;
pub mod lint_assignment_in_condition;
pub mod lint_big_decimal_new;
pub mod lint_binary_operator_with_identical_operands;
pub mod lint_boolean_symbol;
pub mod lint_circular_argument_reference;
pub mod lint_constant_definition_in_block;
pub mod lint_constant_overwritten_in_rescue;
pub mod lint_constant_reassignment;
pub mod lint_constant_resolution;
pub mod lint_cop_directive_syntax;
pub mod lint_data_define_override;
pub mod lint_debugger;
pub mod lint_deprecated_class_methods;
pub mod lint_deprecated_constants;
pub mod lint_deprecated_open_ssl_constant;
pub mod lint_deprecated_reference;
pub mod lint_disjunctive_assignment_in_constructor;
pub mod lint_duplicate_branch;
pub mod lint_duplicate_case_condition;
pub mod lint_duplicate_elsif_condition;
pub mod lint_duplicate_hash_key;
pub mod lint_duplicate_magic_comment;
pub mod lint_duplicate_match_pattern;
pub mod lint_duplicate_methods;
pub mod lint_duplicate_regexp_character_class_element;
pub mod lint_duplicate_require;
pub mod lint_duplicate_rescue_exception;
pub mod lint_duplicate_set_element;
pub mod lint_each_with_object_argument;
pub mod lint_else_layout;
pub mod lint_empty_block;
pub mod lint_empty_class;
pub mod lint_empty_conditional_body;
pub mod lint_empty_ensure;
pub mod lint_empty_expression;
pub mod lint_empty_file;
pub mod lint_empty_in_pattern;
pub mod lint_empty_interpolation;
pub mod lint_empty_when;
pub mod lint_ensure_return;
pub mod lint_erb_new_arguments;
pub mod lint_flip_flop;
pub mod lint_float_comparison;
pub mod lint_float_out_of_range;
pub mod lint_format_parameter_mismatch;
pub mod lint_hash_compare_by_identity;
pub mod lint_hash_new_with_keyword_arguments_as_default;
pub mod lint_heredoc_method_call_position;
pub mod lint_identity_comparison;
pub mod lint_implicit_string_concatenation;
pub mod lint_incompatible_io_select_with_fiber_scheduler;
pub mod lint_ineffective_access_modifier;
pub mod lint_inherit_exception;
pub mod lint_interpolation_check;
pub mod lint_it_without_arguments_in_block;
pub mod lint_lambda_without_literal_block;
pub mod lint_literal_as_condition;
pub mod lint_literal_assignment_in_condition;
pub mod lint_literal_in_interpolation;
pub mod lint_loop;
pub mod lint_misplaced_magic_comment;
pub mod lint_missing_cop_enable_directive;
pub mod lint_missing_super;
pub mod lint_mixed_case_range;
pub mod lint_mixed_regexp_capture_types;
pub mod lint_multiple_comparison;
pub mod lint_name_typo;
pub mod lint_nested_method_definition;
pub mod lint_nested_percent_literal;
pub mod lint_next_without_accumulator;
pub mod lint_no_return_in_begin_end_blocks;
pub mod lint_non_atomic_file_operation;
pub mod lint_non_deterministic_require_order;
pub mod lint_non_local_exit_from_iterator;
pub mod lint_number_conversion;
pub mod lint_numbered_parameter_assignment;
pub mod lint_numeric_operation_with_constant_result;
pub mod lint_or_assignment_to_constant;
pub mod lint_ordered_magic_comments;
pub mod lint_out_of_range_regexp_ref;
pub mod lint_parentheses_as_grouped_expression;
pub mod lint_percent_string_array;
pub mod lint_percent_symbol_array;
pub mod lint_raise_exception;
pub mod lint_rand_one;
pub mod lint_redundant_cop_disable_directive;
pub mod lint_redundant_cop_enable_directive;
pub mod lint_redundant_dir_glob_sort;
pub mod lint_redundant_regexp_quantifiers;
pub mod lint_redundant_require_statement;
pub mod lint_redundant_safe_navigation;
pub mod lint_redundant_splat_expansion;
pub mod lint_redundant_string_coercion;
pub mod lint_redundant_type_conversion;
pub mod lint_redundant_with_index;
pub mod lint_redundant_with_object;
pub mod lint_refinement_import_methods;
pub mod lint_regexp_as_condition;
pub mod lint_require_parentheses;
pub mod lint_require_range_parentheses;
pub mod lint_require_relative_self_path;
pub mod lint_rescue_exception;
pub mod lint_rescue_type;
pub mod lint_return_in_void_context;
pub mod lint_safe_navigation_chain;
pub mod lint_safe_navigation_consistency;
pub mod lint_safe_navigation_with_empty;
pub mod lint_script_permission;
pub mod lint_self_assignment;
pub mod lint_send_with_mixin_argument;
pub mod lint_shadowed_argument;
pub mod lint_shadowed_exception;
pub mod lint_shadowing_outer_local_variable;
pub mod lint_shared_mutable_default;
pub mod lint_struct_new_override;
pub mod lint_super_argument_mismatch;
pub mod lint_suppressed_exception;
pub mod lint_suppressed_exception_in_number_conversion;
pub mod lint_symbol_conversion;
pub mod lint_syntax;
pub mod lint_to_enum_arguments;
pub mod lint_to_json;
pub mod lint_top_level_return_with_argument;
pub mod lint_trailing_comma_in_attribute_declaration;
pub mod lint_triple_quotes;
pub mod lint_underscore_prefixed_variable_name;
pub mod lint_unescaped_bracket_in_regexp;
pub mod lint_unexpected_block_arity;
pub mod lint_unified_integer;
pub mod lint_unmodified_reduce_accumulator;
pub mod lint_unreachable_code;
pub mod lint_unreachable_loop;
pub mod lint_unreachable_pattern_branch;
pub mod lint_unused_block_argument;
pub mod lint_unused_method_argument;
pub mod lint_unused_private_method;
pub mod lint_uri_escape_unescape;
pub mod lint_uri_regexp;
pub mod lint_useless_access_modifier;
pub mod lint_useless_assignment;
pub mod lint_useless_constant_scoping;
pub mod lint_useless_default_value_argument;
pub mod lint_useless_defined;
pub mod lint_useless_else_without_rescue;
pub mod lint_useless_method_definition;
pub mod lint_useless_numeric_operation;
pub mod lint_useless_or;
pub mod lint_useless_rescue;
pub mod lint_useless_ruby2_keywords;
pub mod lint_useless_setter_call;
pub mod lint_useless_times;
pub mod lint_void;
pub mod metrics_abc_size;
pub mod metrics_block_length;
pub mod metrics_block_nesting;
pub mod metrics_class_length;
pub mod metrics_collection_literal_length;
pub mod metrics_cyclomatic_complexity;
pub mod metrics_method_length;
pub mod metrics_module_length;
pub mod metrics_parameter_lists;
pub mod metrics_perceived_complexity;
pub mod migration_department_name;
pub mod naming_accessor_method_name;
pub mod naming_ascii_identifiers;
pub mod naming_binary_operator_parameter_name;
pub mod naming_block_forwarding;
pub mod naming_block_parameter_name;
pub mod naming_class_and_module_camel_case;
pub mod naming_constant_name;
pub mod naming_file_name;
pub mod naming_heredoc_delimiter_case;
pub mod naming_heredoc_delimiter_naming;
pub mod naming_inclusive_language;
pub mod naming_memoized_instance_variable_name;
pub mod naming_method_name;
pub mod naming_method_parameter_name;
pub mod naming_predicate_method;
pub mod naming_predicate_prefix;
pub mod naming_rescued_exceptions_variable_name;
pub mod naming_variable_name;
pub mod naming_variable_number;
pub mod security_compound_hash;
pub mod security_eval;
pub mod security_io_methods;
pub mod security_json_load;
pub mod security_marshal_load;
pub mod security_open;
pub mod security_yaml_load;
pub mod style_access_modifier_declarations;
pub mod style_accessor_grouping;
pub mod style_alias;
pub mod style_ambiguous_endless_method_definition;
pub mod style_and_or;
pub mod style_arguments_forwarding;
pub mod style_array_coercion;
pub mod style_array_first_last;
pub mod style_array_intersect;
pub mod style_array_intersect_with_single_element;
pub mod style_array_join;
pub mod style_ascii_comments;
pub mod style_attr;
pub mod style_auto_resource_cleanup;
pub mod style_bare_percent_literals;
pub mod style_begin_block;
pub mod style_bisected_attr_accessor;
pub mod style_bitwise_predicate;
pub mod style_block_comments;
pub mod style_block_delimiters;
pub mod style_case_equality;
pub mod style_case_like_if;
pub mod style_character_literal;
pub mod style_class_and_module_children;
pub mod style_class_check;
pub mod style_class_equality_comparison;
pub mod style_class_methods;
pub mod style_class_methods_definitions;
pub mod style_class_vars;
pub mod style_collection_compact;
pub mod style_collection_methods;
pub mod style_collection_querying;
pub mod style_colon_method_call;
pub mod style_colon_method_definition;
pub mod style_combinable_defined;
pub mod style_combinable_loops;
pub mod style_command_literal;
pub mod style_comment_annotation;
pub mod style_commented_keyword;
pub mod style_comparable_between;
pub mod style_comparable_clamp;
pub mod style_concat_array_literals;
pub mod style_conditional_assignment;
pub mod style_constant_visibility;
pub mod style_copyright;
pub mod style_data_inheritance;
pub mod style_date_time;
pub mod style_def_with_parentheses;
pub mod style_dig_chain;
pub mod style_dir;
pub mod style_dir_empty;
pub mod style_directive_scope;
pub mod style_disable_cops_within_source_code_directive;
pub mod style_document_dynamic_eval_definition;
pub mod style_documentation;
pub mod style_documentation_method;
pub mod style_double_negation;
pub mod style_each_for_simple_loop;
pub mod style_each_with_object;
pub mod style_empty_block_parameter;
pub mod style_empty_case_condition;
pub mod style_empty_class_definition;
pub mod style_empty_else;
pub mod style_empty_heredoc;
pub mod style_empty_lambda_parameter;
pub mod style_empty_literal;
pub mod style_empty_method;
pub mod style_empty_string_inside_interpolation;
pub mod style_encoding;
pub mod style_end_block;
pub mod style_endless_method;
pub mod style_env_home;
pub mod style_eval_with_location;
pub mod style_even_odd;
pub mod style_exact_regexp_match;
pub mod style_expand_path_arguments;
pub mod style_explicit_block_argument;
pub mod style_exponential_notation;
pub mod style_fetch_env_var;
pub mod style_file_empty;
pub mod style_file_null;
pub mod style_file_open;
pub mod style_file_read;
pub mod style_file_touch;
pub mod style_file_write;
pub mod style_float_division;
pub mod style_for;
pub mod style_format_string;
pub mod style_format_string_token;
pub mod style_frozen_string_literal_comment;
pub mod style_global_std_stream;
pub mod style_global_vars;
pub mod style_guard_clause;
pub mod style_hash_as_last_array_item;
pub mod style_hash_conversion;
pub mod style_hash_each_methods;
pub mod style_hash_except;
pub mod style_hash_fetch_chain;
pub mod style_hash_like_case;
pub mod style_hash_lookup_method;
pub mod style_hash_slice;
pub mod style_hash_syntax;
pub mod style_hash_transform_keys;
pub mod style_hash_transform_values;
pub mod style_identical_conditional_branches;
pub mod style_if_inside_else;
pub mod style_if_unless_modifier;
pub mod style_if_unless_modifier_of_if_unless;
pub mod style_if_with_boolean_literal_branches;
pub mod style_if_with_semicolon;
pub mod style_implicit_runtime_error;
pub mod style_in_pattern_then;
pub mod style_infinite_loop;
pub mod style_inline_comment;
pub mod style_inverse_methods;
pub mod style_invertible_unless_condition;
pub mod style_ip_addresses;
pub mod style_it_assignment;
pub mod style_it_block_parameter;
pub mod style_keyword_arguments_merging;
pub mod style_keyword_parameters_order;
pub mod style_lambda;
pub mod style_lambda_call;
pub mod style_line_end_concatenation;
pub mod style_magic_comment_format;
pub mod style_map_compact_with_conditional_block;
pub mod style_map_into_array;
pub mod style_map_join;
pub mod style_map_to_hash;
pub mod style_map_to_set;
pub mod style_method_call_with_args_parentheses;
pub mod style_method_call_without_args_parentheses;
pub mod style_method_called_on_do_end_block;
pub mod style_method_def_parentheses;
pub mod style_min_max;
pub mod style_min_max_comparison;
pub mod style_missing_else;
pub mod style_missing_respond_to_missing;
pub mod style_mixin_grouping;
pub mod style_mixin_usage;
pub mod style_module_function;
pub mod style_module_member_existence_check;
pub mod style_multiline_block_chain;
pub mod style_multiline_if_modifier;
pub mod style_multiline_if_then;
pub mod style_multiline_in_pattern_then;
pub mod style_multiline_memoization;
pub mod style_multiline_method_signature;
pub mod style_multiline_ternary_operator;
pub mod style_multiline_when_then;
pub mod style_multiple_comparison;
pub mod style_mutable_constant;
pub mod style_negated_if;
pub mod style_negated_if_else_condition;
pub mod style_negated_unless;
pub mod style_negated_while;
pub mod style_negative_array_index;
pub mod style_nested_file_dirname;
pub mod style_nested_modifier;
pub mod style_nested_parenthesized_calls;
pub mod style_nested_ternary_operator;
pub mod style_next;
pub mod style_nil_comparison;
pub mod style_nil_lambda;
pub mod style_non_nil_check;
pub mod style_not;
pub mod style_numbered_parameters;
pub mod style_numbered_parameters_limit;
pub mod style_numeric_literal_prefix;
pub mod style_numeric_literals;
pub mod style_numeric_predicate;
pub mod style_object_then;
pub mod style_one_class_per_file;
pub mod style_one_line_conditional;
pub mod style_open_struct_use;
pub mod style_operator_method_call;
pub mod style_option_hash;
pub mod style_optional_arguments;
pub mod style_optional_boolean_parameter;
pub mod style_or_assignment;
pub mod style_parallel_assignment;
pub mod style_parentheses_around_condition;
pub mod style_partition_instead_of_double_select;
pub mod style_percent_literal_delimiters;
pub mod style_percent_q_literals;
pub mod style_perl_backrefs;
pub mod style_predicate_with_kind;
pub mod style_preferred_hash_methods;
pub mod style_proc;
pub mod style_quoted_symbols;
pub mod style_raise_args;
pub mod style_random_with_offset;
pub mod style_reduce_to_hash;
pub mod style_redundant_argument;
pub mod style_redundant_array_constructor;
pub mod style_redundant_array_flatten;
pub mod style_redundant_assignment;
pub mod style_redundant_begin;
pub mod style_redundant_capital_w;
pub mod style_redundant_condition;
pub mod style_redundant_conditional;
pub mod style_redundant_constant_base;
pub mod style_redundant_current_directory_in_path;
pub mod style_redundant_double_splat_hash_braces;
pub mod style_redundant_each;
pub mod style_redundant_exception;
pub mod style_redundant_fetch_block;
pub mod style_redundant_file_extension_in_require;
pub mod style_redundant_filter_chain;
pub mod style_redundant_format;
pub mod style_redundant_freeze;
pub mod style_redundant_heredoc_delimiter_quotes;
pub mod style_redundant_initialize;
pub mod style_redundant_interpolation;
pub mod style_redundant_interpolation_unfreeze;
pub mod style_redundant_line_continuation;
pub mod style_redundant_min_max_by;
pub mod style_redundant_parentheses;
pub mod style_redundant_percent_q;
pub mod style_redundant_regexp_argument;
pub mod style_redundant_regexp_character_class;
pub mod style_redundant_regexp_constructor;
pub mod style_redundant_regexp_escape;
pub mod style_redundant_return;
pub mod style_redundant_self;
pub mod style_redundant_self_assignment;
pub mod style_redundant_self_assignment_branch;
pub mod style_redundant_sort;
pub mod style_redundant_sort_by;
pub mod style_redundant_string_escape;
pub mod style_redundant_struct_keyword_init;
pub mod style_regexp_literal;
pub mod style_require_order;
pub mod style_rescue_modifier;
pub mod style_rescue_standard_error;
pub mod style_return_nil;
pub mod style_return_nil_in_predicate_method_definition;
pub mod style_reverse_find;
pub mod style_safe_navigation;
pub mod style_safe_navigation_chain_length;
pub mod style_sample;
pub mod style_select_by_kind;
pub mod style_select_by_range;
pub mod style_select_by_regexp;
pub mod style_self_assignment;
pub mod style_semicolon;
pub mod style_send;
pub mod style_send_with_literal_method_name;
pub mod style_signal_exception;
pub mod style_single_argument_dig;
pub mod style_single_line_block_params;
pub mod style_single_line_do_end_block;
pub mod style_single_line_methods;
pub mod style_slicing_with_range;
pub mod style_sole_nested_conditional;
pub mod style_special_global_vars;
pub mod style_stabby_lambda_parentheses;
pub mod style_static_class;
pub mod style_stderr_puts;
pub mod style_string_chars;
pub mod style_string_concatenation;
pub mod style_string_hash_keys;
pub mod style_string_literals;
pub mod style_string_literals_in_interpolation;
pub mod style_string_methods;
pub mod style_strip;
pub mod style_struct_inheritance;
pub mod style_super_arguments;
pub mod style_super_with_args_parentheses;
pub mod style_swap_values;
pub mod style_symbol_array;
pub mod style_symbol_literal;
pub mod style_symbol_proc;
pub mod style_tally_method;
pub mod style_ternary_parentheses;
pub mod style_time_now;
pub mod style_top_level_method_definition;
pub mod style_trailing_body_on_class;
pub mod style_trailing_body_on_method_definition;
pub mod style_trailing_body_on_module;
pub mod style_trailing_comma_in_arguments;
pub mod style_trailing_comma_in_array_literal;
pub mod style_trailing_comma_in_block_args;
pub mod style_trailing_comma_in_hash_literal;
pub mod style_trailing_method_end_statement;
pub mod style_trailing_underscore_variable;
pub mod style_trivial_accessors;
pub mod style_unless_else;
pub mod style_unless_logical_operators;
pub mod style_unpack_first;
pub mod style_variable_interpolation;
pub mod style_when_then;
pub mod style_while_until_do;
pub mod style_while_until_modifier;
pub mod style_word_array;
pub mod style_yaml_file_read;
pub mod style_yoda_condition;
pub mod style_yoda_expression;
pub mod style_zero_length_predicate;

/// Every core cop, sorted by name, with its entry in its own file.
pub static ALL: &[(&str, &Cop)] = &[
    ("Bundler/DuplicatedGem", &bundler_duplicated_gem::COP),
    ("Bundler/DuplicatedGroup", &bundler_duplicated_group::COP),
    ("Bundler/GemComment", &bundler_gem_comment::COP),
    ("Bundler/GemFilename", &bundler_gem_filename::COP),
    ("Bundler/GemVersion", &bundler_gem_version::COP),
    (
        "Bundler/InsecureProtocolSource",
        &bundler_insecure_protocol_source::COP,
    ),
    ("Bundler/OrderedGems", &bundler_ordered_gems::COP),
    (
        "Gemspec/AddRuntimeDependency",
        &gemspec_add_runtime_dependency::COP,
    ),
    (
        "Gemspec/AttributeAssignment",
        &gemspec_attribute_assignment::COP,
    ),
    (
        "Gemspec/DependencyVersion",
        &gemspec_dependency_version::COP,
    ),
    (
        "Gemspec/DeprecatedAttributeAssignment",
        &gemspec_deprecated_attribute_assignment::COP,
    ),
    (
        "Gemspec/DevelopmentDependencies",
        &gemspec_development_dependencies::COP,
    ),
    (
        "Gemspec/DuplicatedAssignment",
        &gemspec_duplicated_assignment::COP,
    ),
    (
        "Gemspec/OrderedDependencies",
        &gemspec_ordered_dependencies::COP,
    ),
    ("Gemspec/RequireMFA", &gemspec_require_mfa::COP),
    (
        "Gemspec/RequiredRubyVersion",
        &gemspec_required_ruby_version::COP,
    ),
    (
        "Gemspec/RubyVersionGlobalsUsage",
        &gemspec_ruby_version_globals_usage::COP,
    ),
    (
        "Layout/AccessModifierIndentation",
        &layout_access_modifier_indentation::COP,
    ),
    ("Layout/ArgumentAlignment", &layout_argument_alignment::COP),
    ("Layout/ArrayAlignment", &layout_array_alignment::COP),
    (
        "Layout/AssignmentIndentation",
        &layout_assignment_indentation::COP,
    ),
    ("Layout/BeginEndAlignment", &layout_begin_end_alignment::COP),
    ("Layout/BlockAlignment", &layout_block_alignment::COP),
    ("Layout/BlockEndNewline", &layout_block_end_newline::COP),
    ("Layout/CaseIndentation", &layout_case_indentation::COP),
    ("Layout/ClassStructure", &layout_class_structure::COP),
    (
        "Layout/ClosingHeredocIndentation",
        &layout_closing_heredoc_indentation::COP,
    ),
    (
        "Layout/ClosingParenthesisIndentation",
        &layout_closing_parenthesis_indentation::COP,
    ),
    (
        "Layout/CommentIndentation",
        &layout_comment_indentation::COP,
    ),
    ("Layout/ConditionPosition", &layout_condition_position::COP),
    ("Layout/DefEndAlignment", &layout_def_end_alignment::COP),
    ("Layout/DotPosition", &layout_dot_position::COP),
    ("Layout/ElseAlignment", &layout_else_alignment::COP),
    ("Layout/EmptyComment", &layout_empty_comment::COP),
    (
        "Layout/EmptyLineAfterGuardClause",
        &layout_empty_line_after_guard_clause::COP,
    ),
    (
        "Layout/EmptyLineAfterMagicComment",
        &layout_empty_line_after_magic_comment::COP,
    ),
    (
        "Layout/EmptyLineAfterMultilineCondition",
        &layout_empty_line_after_multiline_condition::COP,
    ),
    (
        "Layout/EmptyLineBetweenDefs",
        &layout_empty_line_between_defs::COP,
    ),
    ("Layout/EmptyLines", &layout_empty_lines::COP),
    (
        "Layout/EmptyLinesAfterModuleInclusion",
        &layout_empty_lines_after_module_inclusion::COP,
    ),
    (
        "Layout/EmptyLinesAroundAccessModifier",
        &layout_empty_lines_around_access_modifier::COP,
    ),
    (
        "Layout/EmptyLinesAroundArguments",
        &layout_empty_lines_around_arguments::COP,
    ),
    (
        "Layout/EmptyLinesAroundAttributeAccessor",
        &layout_empty_lines_around_attribute_accessor::COP,
    ),
    (
        "Layout/EmptyLinesAroundBeginBody",
        &layout_empty_lines_around_begin_body::COP,
    ),
    (
        "Layout/EmptyLinesAroundBlockBody",
        &layout_empty_lines_around_block_body::COP,
    ),
    (
        "Layout/EmptyLinesAroundClassBody",
        &layout_empty_lines_around_class_body::COP,
    ),
    (
        "Layout/EmptyLinesAroundExceptionHandlingKeywords",
        &layout_empty_lines_around_exception_handling_keywords::COP,
    ),
    (
        "Layout/EmptyLinesAroundMethodBody",
        &layout_empty_lines_around_method_body::COP,
    ),
    (
        "Layout/EmptyLinesAroundModuleBody",
        &layout_empty_lines_around_module_body::COP,
    ),
    ("Layout/EndAlignment", &layout_end_alignment::COP),
    ("Layout/EndOfLine", &layout_end_of_line::COP),
    ("Layout/ExtraSpacing", &layout_extra_spacing::COP),
    (
        "Layout/FirstArgumentIndentation",
        &layout_first_argument_indentation::COP,
    ),
    (
        "Layout/FirstArrayElementIndentation",
        &layout_first_array_element_indentation::COP,
    ),
    (
        "Layout/FirstArrayElementLineBreak",
        &layout_first_array_element_line_break::COP,
    ),
    (
        "Layout/FirstHashElementIndentation",
        &layout_first_hash_element_indentation::COP,
    ),
    (
        "Layout/FirstHashElementLineBreak",
        &layout_first_hash_element_line_break::COP,
    ),
    (
        "Layout/FirstMethodArgumentLineBreak",
        &layout_first_method_argument_line_break::COP,
    ),
    (
        "Layout/FirstMethodParameterLineBreak",
        &layout_first_method_parameter_line_break::COP,
    ),
    (
        "Layout/FirstParameterIndentation",
        &layout_first_parameter_indentation::COP,
    ),
    ("Layout/HashAlignment", &layout_hash_alignment::COP),
    (
        "Layout/HeredocArgumentClosingParenthesis",
        &layout_heredoc_argument_closing_parenthesis::COP,
    ),
    (
        "Layout/HeredocIndentation",
        &layout_heredoc_indentation::COP,
    ),
    (
        "Layout/IndentationConsistency",
        &layout_indentation_consistency::COP,
    ),
    ("Layout/IndentationStyle", &layout_indentation_style::COP),
    ("Layout/IndentationWidth", &layout_indentation_width::COP),
    (
        "Layout/InitialIndentation",
        &layout_initial_indentation::COP,
    ),
    (
        "Layout/LeadingCommentSpace",
        &layout_leading_comment_space::COP,
    ),
    ("Layout/LeadingEmptyLines", &layout_leading_empty_lines::COP),
    (
        "Layout/LineContinuationLeadingSpace",
        &layout_line_continuation_leading_space::COP,
    ),
    (
        "Layout/LineContinuationSpacing",
        &layout_line_continuation_spacing::COP,
    ),
    (
        "Layout/LineEndStringConcatenationIndentation",
        &layout_line_end_string_concatenation_indentation::COP,
    ),
    ("Layout/LineLength", &layout_line_length::COP),
    (
        "Layout/MultilineArrayBraceLayout",
        &layout_multiline_array_brace_layout::COP,
    ),
    (
        "Layout/MultilineArrayLineBreaks",
        &layout_multiline_array_line_breaks::COP,
    ),
    (
        "Layout/MultilineAssignmentLayout",
        &layout_multiline_assignment_layout::COP,
    ),
    (
        "Layout/MultilineBlockLayout",
        &layout_multiline_block_layout::COP,
    ),
    (
        "Layout/MultilineHashBraceLayout",
        &layout_multiline_hash_brace_layout::COP,
    ),
    (
        "Layout/MultilineHashKeyLineBreaks",
        &layout_multiline_hash_key_line_breaks::COP,
    ),
    (
        "Layout/MultilineMethodArgumentLineBreaks",
        &layout_multiline_method_argument_line_breaks::COP,
    ),
    (
        "Layout/MultilineMethodCallBraceLayout",
        &layout_multiline_method_call_brace_layout::COP,
    ),
    (
        "Layout/MultilineMethodCallIndentation",
        &layout_multiline_method_call_indentation::COP,
    ),
    (
        "Layout/MultilineMethodDefinitionBraceLayout",
        &layout_multiline_method_definition_brace_layout::COP,
    ),
    (
        "Layout/MultilineMethodParameterLineBreaks",
        &layout_multiline_method_parameter_line_breaks::COP,
    ),
    (
        "Layout/MultilineOperationIndentation",
        &layout_multiline_operation_indentation::COP,
    ),
    (
        "Layout/ParameterAlignment",
        &layout_parameter_alignment::COP,
    ),
    (
        "Layout/RedundantLineBreak",
        &layout_redundant_line_break::COP,
    ),
    (
        "Layout/RescueEnsureAlignment",
        &layout_rescue_ensure_alignment::COP,
    ),
    (
        "Layout/SingleLineBlockChain",
        &layout_single_line_block_chain::COP,
    ),
    ("Layout/SpaceAfterColon", &layout_space_after_colon::COP),
    ("Layout/SpaceAfterComma", &layout_space_after_comma::COP),
    (
        "Layout/SpaceAfterMethodName",
        &layout_space_after_method_name::COP,
    ),
    ("Layout/SpaceAfterNot", &layout_space_after_not::COP),
    (
        "Layout/SpaceAfterSemicolon",
        &layout_space_after_semicolon::COP,
    ),
    (
        "Layout/SpaceAroundBlockParameters",
        &layout_space_around_block_parameters::COP,
    ),
    (
        "Layout/SpaceAroundEqualsInParameterDefault",
        &layout_space_around_equals_in_parameter_default::COP,
    ),
    (
        "Layout/SpaceAroundKeyword",
        &layout_space_around_keyword::COP,
    ),
    (
        "Layout/SpaceAroundMethodCallOperator",
        &layout_space_around_method_call_operator::COP,
    ),
    (
        "Layout/SpaceAroundOperators",
        &layout_space_around_operators::COP,
    ),
    (
        "Layout/SpaceBeforeBlockBraces",
        &layout_space_before_block_braces::COP,
    ),
    (
        "Layout/SpaceBeforeBrackets",
        &layout_space_before_brackets::COP,
    ),
    ("Layout/SpaceBeforeComma", &layout_space_before_comma::COP),
    (
        "Layout/SpaceBeforeComment",
        &layout_space_before_comment::COP,
    ),
    (
        "Layout/SpaceBeforeFirstArg",
        &layout_space_before_first_arg::COP,
    ),
    (
        "Layout/SpaceBeforeSemicolon",
        &layout_space_before_semicolon::COP,
    ),
    (
        "Layout/SpaceInLambdaLiteral",
        &layout_space_in_lambda_literal::COP,
    ),
    (
        "Layout/SpaceInsideArrayLiteralBrackets",
        &layout_space_inside_array_literal_brackets::COP,
    ),
    (
        "Layout/SpaceInsideArrayPercentLiteral",
        &layout_space_inside_array_percent_literal::COP,
    ),
    (
        "Layout/SpaceInsideBlockBraces",
        &layout_space_inside_block_braces::COP,
    ),
    (
        "Layout/SpaceInsideHashLiteralBraces",
        &layout_space_inside_hash_literal_braces::COP,
    ),
    ("Layout/SpaceInsideParens", &layout_space_inside_parens::COP),
    (
        "Layout/SpaceInsidePercentLiteralDelimiters",
        &layout_space_inside_percent_literal_delimiters::COP,
    ),
    (
        "Layout/SpaceInsideRangeLiteral",
        &layout_space_inside_range_literal::COP,
    ),
    (
        "Layout/SpaceInsideReferenceBrackets",
        &layout_space_inside_reference_brackets::COP,
    ),
    (
        "Layout/SpaceInsideStringInterpolation",
        &layout_space_inside_string_interpolation::COP,
    ),
    (
        "Layout/TrailingEmptyLines",
        &layout_trailing_empty_lines::COP,
    ),
    (
        "Layout/TrailingWhitespace",
        &layout_trailing_whitespace::COP,
    ),
    ("Lint/AmbiguousAssignment", &lint_ambiguous_assignment::COP),
    (
        "Lint/AmbiguousBlockAssociation",
        &lint_ambiguous_block_association::COP,
    ),
    ("Lint/AmbiguousOperator", &lint_ambiguous_operator::COP),
    (
        "Lint/AmbiguousOperatorPrecedence",
        &lint_ambiguous_operator_precedence::COP,
    ),
    ("Lint/AmbiguousRange", &lint_ambiguous_range::COP),
    (
        "Lint/AmbiguousRegexpLiteral",
        &lint_ambiguous_regexp_literal::COP,
    ),
    ("Lint/ArgumentMismatch", &lint_argument_mismatch::COP),
    (
        "Lint/ArrayLiteralInRegexp",
        &lint_array_literal_in_regexp::COP,
    ),
    (
        "Lint/AssignmentInCondition",
        &lint_assignment_in_condition::COP,
    ),
    ("Lint/BigDecimalNew", &lint_big_decimal_new::COP),
    (
        "Lint/BinaryOperatorWithIdenticalOperands",
        &lint_binary_operator_with_identical_operands::COP,
    ),
    ("Lint/BooleanSymbol", &lint_boolean_symbol::COP),
    (
        "Lint/CircularArgumentReference",
        &lint_circular_argument_reference::COP,
    ),
    (
        "Lint/ConstantDefinitionInBlock",
        &lint_constant_definition_in_block::COP,
    ),
    (
        "Lint/ConstantOverwrittenInRescue",
        &lint_constant_overwritten_in_rescue::COP,
    ),
    (
        "Lint/ConstantReassignment",
        &lint_constant_reassignment::COP,
    ),
    ("Lint/ConstantResolution", &lint_constant_resolution::COP),
    ("Lint/CopDirectiveSyntax", &lint_cop_directive_syntax::COP),
    ("Lint/DataDefineOverride", &lint_data_define_override::COP),
    ("Lint/Debugger", &lint_debugger::COP),
    (
        "Lint/DeprecatedClassMethods",
        &lint_deprecated_class_methods::COP,
    ),
    ("Lint/DeprecatedConstants", &lint_deprecated_constants::COP),
    (
        "Lint/DeprecatedOpenSSLConstant",
        &lint_deprecated_open_ssl_constant::COP,
    ),
    ("Lint/DeprecatedReference", &lint_deprecated_reference::COP),
    (
        "Lint/DisjunctiveAssignmentInConstructor",
        &lint_disjunctive_assignment_in_constructor::COP,
    ),
    ("Lint/DuplicateBranch", &lint_duplicate_branch::COP),
    (
        "Lint/DuplicateCaseCondition",
        &lint_duplicate_case_condition::COP,
    ),
    (
        "Lint/DuplicateElsifCondition",
        &lint_duplicate_elsif_condition::COP,
    ),
    ("Lint/DuplicateHashKey", &lint_duplicate_hash_key::COP),
    (
        "Lint/DuplicateMagicComment",
        &lint_duplicate_magic_comment::COP,
    ),
    (
        "Lint/DuplicateMatchPattern",
        &lint_duplicate_match_pattern::COP,
    ),
    ("Lint/DuplicateMethods", &lint_duplicate_methods::COP),
    (
        "Lint/DuplicateRegexpCharacterClassElement",
        &lint_duplicate_regexp_character_class_element::COP,
    ),
    ("Lint/DuplicateRequire", &lint_duplicate_require::COP),
    (
        "Lint/DuplicateRescueException",
        &lint_duplicate_rescue_exception::COP,
    ),
    ("Lint/DuplicateSetElement", &lint_duplicate_set_element::COP),
    (
        "Lint/EachWithObjectArgument",
        &lint_each_with_object_argument::COP,
    ),
    ("Lint/ElseLayout", &lint_else_layout::COP),
    ("Lint/EmptyBlock", &lint_empty_block::COP),
    ("Lint/EmptyClass", &lint_empty_class::COP),
    (
        "Lint/EmptyConditionalBody",
        &lint_empty_conditional_body::COP,
    ),
    ("Lint/EmptyEnsure", &lint_empty_ensure::COP),
    ("Lint/EmptyExpression", &lint_empty_expression::COP),
    ("Lint/EmptyFile", &lint_empty_file::COP),
    ("Lint/EmptyInPattern", &lint_empty_in_pattern::COP),
    ("Lint/EmptyInterpolation", &lint_empty_interpolation::COP),
    ("Lint/EmptyWhen", &lint_empty_when::COP),
    ("Lint/EnsureReturn", &lint_ensure_return::COP),
    ("Lint/ErbNewArguments", &lint_erb_new_arguments::COP),
    ("Lint/FlipFlop", &lint_flip_flop::COP),
    ("Lint/FloatComparison", &lint_float_comparison::COP),
    ("Lint/FloatOutOfRange", &lint_float_out_of_range::COP),
    (
        "Lint/FormatParameterMismatch",
        &lint_format_parameter_mismatch::COP,
    ),
    (
        "Lint/HashCompareByIdentity",
        &lint_hash_compare_by_identity::COP,
    ),
    (
        "Lint/HashNewWithKeywordArgumentsAsDefault",
        &lint_hash_new_with_keyword_arguments_as_default::COP,
    ),
    (
        "Lint/HeredocMethodCallPosition",
        &lint_heredoc_method_call_position::COP,
    ),
    ("Lint/IdentityComparison", &lint_identity_comparison::COP),
    (
        "Lint/ImplicitStringConcatenation",
        &lint_implicit_string_concatenation::COP,
    ),
    (
        "Lint/IncompatibleIoSelectWithFiberScheduler",
        &lint_incompatible_io_select_with_fiber_scheduler::COP,
    ),
    (
        "Lint/IneffectiveAccessModifier",
        &lint_ineffective_access_modifier::COP,
    ),
    ("Lint/InheritException", &lint_inherit_exception::COP),
    ("Lint/InterpolationCheck", &lint_interpolation_check::COP),
    (
        "Lint/ItWithoutArgumentsInBlock",
        &lint_it_without_arguments_in_block::COP,
    ),
    (
        "Lint/LambdaWithoutLiteralBlock",
        &lint_lambda_without_literal_block::COP,
    ),
    ("Lint/LiteralAsCondition", &lint_literal_as_condition::COP),
    (
        "Lint/LiteralAssignmentInCondition",
        &lint_literal_assignment_in_condition::COP,
    ),
    (
        "Lint/LiteralInInterpolation",
        &lint_literal_in_interpolation::COP,
    ),
    ("Lint/Loop", &lint_loop::COP),
    (
        "Lint/MisplacedMagicComment",
        &lint_misplaced_magic_comment::COP,
    ),
    (
        "Lint/MissingCopEnableDirective",
        &lint_missing_cop_enable_directive::COP,
    ),
    ("Lint/MissingSuper", &lint_missing_super::COP),
    ("Lint/MixedCaseRange", &lint_mixed_case_range::COP),
    (
        "Lint/MixedRegexpCaptureTypes",
        &lint_mixed_regexp_capture_types::COP,
    ),
    ("Lint/MultipleComparison", &lint_multiple_comparison::COP),
    ("Lint/NameTypo", &lint_name_typo::COP),
    (
        "Lint/NestedMethodDefinition",
        &lint_nested_method_definition::COP,
    ),
    (
        "Lint/NestedPercentLiteral",
        &lint_nested_percent_literal::COP,
    ),
    (
        "Lint/NextWithoutAccumulator",
        &lint_next_without_accumulator::COP,
    ),
    (
        "Lint/NoReturnInBeginEndBlocks",
        &lint_no_return_in_begin_end_blocks::COP,
    ),
    (
        "Lint/NonAtomicFileOperation",
        &lint_non_atomic_file_operation::COP,
    ),
    (
        "Lint/NonDeterministicRequireOrder",
        &lint_non_deterministic_require_order::COP,
    ),
    (
        "Lint/NonLocalExitFromIterator",
        &lint_non_local_exit_from_iterator::COP,
    ),
    ("Lint/NumberConversion", &lint_number_conversion::COP),
    (
        "Lint/NumberedParameterAssignment",
        &lint_numbered_parameter_assignment::COP,
    ),
    (
        "Lint/NumericOperationWithConstantResult",
        &lint_numeric_operation_with_constant_result::COP,
    ),
    (
        "Lint/OrAssignmentToConstant",
        &lint_or_assignment_to_constant::COP,
    ),
    (
        "Lint/OrderedMagicComments",
        &lint_ordered_magic_comments::COP,
    ),
    (
        "Lint/OutOfRangeRegexpRef",
        &lint_out_of_range_regexp_ref::COP,
    ),
    (
        "Lint/ParenthesesAsGroupedExpression",
        &lint_parentheses_as_grouped_expression::COP,
    ),
    ("Lint/PercentStringArray", &lint_percent_string_array::COP),
    ("Lint/PercentSymbolArray", &lint_percent_symbol_array::COP),
    ("Lint/RaiseException", &lint_raise_exception::COP),
    ("Lint/RandOne", &lint_rand_one::COP),
    (
        "Lint/RedundantCopDisableDirective",
        &lint_redundant_cop_disable_directive::COP,
    ),
    (
        "Lint/RedundantCopEnableDirective",
        &lint_redundant_cop_enable_directive::COP,
    ),
    (
        "Lint/RedundantDirGlobSort",
        &lint_redundant_dir_glob_sort::COP,
    ),
    (
        "Lint/RedundantRegexpQuantifiers",
        &lint_redundant_regexp_quantifiers::COP,
    ),
    (
        "Lint/RedundantRequireStatement",
        &lint_redundant_require_statement::COP,
    ),
    (
        "Lint/RedundantSafeNavigation",
        &lint_redundant_safe_navigation::COP,
    ),
    (
        "Lint/RedundantSplatExpansion",
        &lint_redundant_splat_expansion::COP,
    ),
    (
        "Lint/RedundantStringCoercion",
        &lint_redundant_string_coercion::COP,
    ),
    (
        "Lint/RedundantTypeConversion",
        &lint_redundant_type_conversion::COP,
    ),
    ("Lint/RedundantWithIndex", &lint_redundant_with_index::COP),
    ("Lint/RedundantWithObject", &lint_redundant_with_object::COP),
    (
        "Lint/RefinementImportMethods",
        &lint_refinement_import_methods::COP,
    ),
    ("Lint/RegexpAsCondition", &lint_regexp_as_condition::COP),
    ("Lint/RequireParentheses", &lint_require_parentheses::COP),
    (
        "Lint/RequireRangeParentheses",
        &lint_require_range_parentheses::COP,
    ),
    (
        "Lint/RequireRelativeSelfPath",
        &lint_require_relative_self_path::COP,
    ),
    ("Lint/RescueException", &lint_rescue_exception::COP),
    ("Lint/RescueType", &lint_rescue_type::COP),
    (
        "Lint/ReturnInVoidContext",
        &lint_return_in_void_context::COP,
    ),
    ("Lint/SafeNavigationChain", &lint_safe_navigation_chain::COP),
    (
        "Lint/SafeNavigationConsistency",
        &lint_safe_navigation_consistency::COP,
    ),
    (
        "Lint/SafeNavigationWithEmpty",
        &lint_safe_navigation_with_empty::COP,
    ),
    ("Lint/ScriptPermission", &lint_script_permission::COP),
    ("Lint/SelfAssignment", &lint_self_assignment::COP),
    (
        "Lint/SendWithMixinArgument",
        &lint_send_with_mixin_argument::COP,
    ),
    ("Lint/ShadowedArgument", &lint_shadowed_argument::COP),
    ("Lint/ShadowedException", &lint_shadowed_exception::COP),
    (
        "Lint/ShadowingOuterLocalVariable",
        &lint_shadowing_outer_local_variable::COP,
    ),
    (
        "Lint/SharedMutableDefault",
        &lint_shared_mutable_default::COP,
    ),
    ("Lint/StructNewOverride", &lint_struct_new_override::COP),
    (
        "Lint/SuperArgumentMismatch",
        &lint_super_argument_mismatch::COP,
    ),
    ("Lint/SuppressedException", &lint_suppressed_exception::COP),
    (
        "Lint/SuppressedExceptionInNumberConversion",
        &lint_suppressed_exception_in_number_conversion::COP,
    ),
    ("Lint/SymbolConversion", &lint_symbol_conversion::COP),
    ("Lint/Syntax", &lint_syntax::COP),
    ("Lint/ToEnumArguments", &lint_to_enum_arguments::COP),
    ("Lint/ToJSON", &lint_to_json::COP),
    (
        "Lint/TopLevelReturnWithArgument",
        &lint_top_level_return_with_argument::COP,
    ),
    (
        "Lint/TrailingCommaInAttributeDeclaration",
        &lint_trailing_comma_in_attribute_declaration::COP,
    ),
    ("Lint/TripleQuotes", &lint_triple_quotes::COP),
    (
        "Lint/UnderscorePrefixedVariableName",
        &lint_underscore_prefixed_variable_name::COP,
    ),
    (
        "Lint/UnescapedBracketInRegexp",
        &lint_unescaped_bracket_in_regexp::COP,
    ),
    (
        "Lint/UnexpectedBlockArity",
        &lint_unexpected_block_arity::COP,
    ),
    ("Lint/UnifiedInteger", &lint_unified_integer::COP),
    (
        "Lint/UnmodifiedReduceAccumulator",
        &lint_unmodified_reduce_accumulator::COP,
    ),
    ("Lint/UnreachableCode", &lint_unreachable_code::COP),
    ("Lint/UnreachableLoop", &lint_unreachable_loop::COP),
    (
        "Lint/UnreachablePatternBranch",
        &lint_unreachable_pattern_branch::COP,
    ),
    ("Lint/UnusedBlockArgument", &lint_unused_block_argument::COP),
    (
        "Lint/UnusedMethodArgument",
        &lint_unused_method_argument::COP,
    ),
    ("Lint/UnusedPrivateMethod", &lint_unused_private_method::COP),
    ("Lint/UriEscapeUnescape", &lint_uri_escape_unescape::COP),
    ("Lint/UriRegexp", &lint_uri_regexp::COP),
    (
        "Lint/UselessAccessModifier",
        &lint_useless_access_modifier::COP,
    ),
    ("Lint/UselessAssignment", &lint_useless_assignment::COP),
    (
        "Lint/UselessConstantScoping",
        &lint_useless_constant_scoping::COP,
    ),
    (
        "Lint/UselessDefaultValueArgument",
        &lint_useless_default_value_argument::COP,
    ),
    ("Lint/UselessDefined", &lint_useless_defined::COP),
    (
        "Lint/UselessElseWithoutRescue",
        &lint_useless_else_without_rescue::COP,
    ),
    (
        "Lint/UselessMethodDefinition",
        &lint_useless_method_definition::COP,
    ),
    (
        "Lint/UselessNumericOperation",
        &lint_useless_numeric_operation::COP,
    ),
    ("Lint/UselessOr", &lint_useless_or::COP),
    ("Lint/UselessRescue", &lint_useless_rescue::COP),
    (
        "Lint/UselessRuby2Keywords",
        &lint_useless_ruby2_keywords::COP,
    ),
    ("Lint/UselessSetterCall", &lint_useless_setter_call::COP),
    ("Lint/UselessTimes", &lint_useless_times::COP),
    ("Lint/Void", &lint_void::COP),
    ("Metrics/AbcSize", &metrics_abc_size::COP),
    ("Metrics/BlockLength", &metrics_block_length::COP),
    ("Metrics/BlockNesting", &metrics_block_nesting::COP),
    ("Metrics/ClassLength", &metrics_class_length::COP),
    (
        "Metrics/CollectionLiteralLength",
        &metrics_collection_literal_length::COP,
    ),
    (
        "Metrics/CyclomaticComplexity",
        &metrics_cyclomatic_complexity::COP,
    ),
    ("Metrics/MethodLength", &metrics_method_length::COP),
    ("Metrics/ModuleLength", &metrics_module_length::COP),
    ("Metrics/ParameterLists", &metrics_parameter_lists::COP),
    (
        "Metrics/PerceivedComplexity",
        &metrics_perceived_complexity::COP,
    ),
    ("Migration/DepartmentName", &migration_department_name::COP),
    (
        "Naming/AccessorMethodName",
        &naming_accessor_method_name::COP,
    ),
    ("Naming/AsciiIdentifiers", &naming_ascii_identifiers::COP),
    (
        "Naming/BinaryOperatorParameterName",
        &naming_binary_operator_parameter_name::COP,
    ),
    ("Naming/BlockForwarding", &naming_block_forwarding::COP),
    (
        "Naming/BlockParameterName",
        &naming_block_parameter_name::COP,
    ),
    (
        "Naming/ClassAndModuleCamelCase",
        &naming_class_and_module_camel_case::COP,
    ),
    ("Naming/ConstantName", &naming_constant_name::COP),
    ("Naming/FileName", &naming_file_name::COP),
    (
        "Naming/HeredocDelimiterCase",
        &naming_heredoc_delimiter_case::COP,
    ),
    (
        "Naming/HeredocDelimiterNaming",
        &naming_heredoc_delimiter_naming::COP,
    ),
    ("Naming/InclusiveLanguage", &naming_inclusive_language::COP),
    (
        "Naming/MemoizedInstanceVariableName",
        &naming_memoized_instance_variable_name::COP,
    ),
    ("Naming/MethodName", &naming_method_name::COP),
    (
        "Naming/MethodParameterName",
        &naming_method_parameter_name::COP,
    ),
    ("Naming/PredicateMethod", &naming_predicate_method::COP),
    ("Naming/PredicatePrefix", &naming_predicate_prefix::COP),
    (
        "Naming/RescuedExceptionsVariableName",
        &naming_rescued_exceptions_variable_name::COP,
    ),
    ("Naming/VariableName", &naming_variable_name::COP),
    ("Naming/VariableNumber", &naming_variable_number::COP),
    ("Security/CompoundHash", &security_compound_hash::COP),
    ("Security/Eval", &security_eval::COP),
    ("Security/IoMethods", &security_io_methods::COP),
    ("Security/JSONLoad", &security_json_load::COP),
    ("Security/MarshalLoad", &security_marshal_load::COP),
    ("Security/Open", &security_open::COP),
    ("Security/YAMLLoad", &security_yaml_load::COP),
    (
        "Style/AccessModifierDeclarations",
        &style_access_modifier_declarations::COP,
    ),
    ("Style/AccessorGrouping", &style_accessor_grouping::COP),
    ("Style/Alias", &style_alias::COP),
    (
        "Style/AmbiguousEndlessMethodDefinition",
        &style_ambiguous_endless_method_definition::COP,
    ),
    ("Style/AndOr", &style_and_or::COP),
    (
        "Style/ArgumentsForwarding",
        &style_arguments_forwarding::COP,
    ),
    ("Style/ArrayCoercion", &style_array_coercion::COP),
    ("Style/ArrayFirstLast", &style_array_first_last::COP),
    ("Style/ArrayIntersect", &style_array_intersect::COP),
    (
        "Style/ArrayIntersectWithSingleElement",
        &style_array_intersect_with_single_element::COP,
    ),
    ("Style/ArrayJoin", &style_array_join::COP),
    ("Style/AsciiComments", &style_ascii_comments::COP),
    ("Style/Attr", &style_attr::COP),
    (
        "Style/AutoResourceCleanup",
        &style_auto_resource_cleanup::COP,
    ),
    (
        "Style/BarePercentLiterals",
        &style_bare_percent_literals::COP,
    ),
    ("Style/BeginBlock", &style_begin_block::COP),
    (
        "Style/BisectedAttrAccessor",
        &style_bisected_attr_accessor::COP,
    ),
    ("Style/BitwisePredicate", &style_bitwise_predicate::COP),
    ("Style/BlockComments", &style_block_comments::COP),
    ("Style/BlockDelimiters", &style_block_delimiters::COP),
    ("Style/CaseEquality", &style_case_equality::COP),
    ("Style/CaseLikeIf", &style_case_like_if::COP),
    ("Style/CharacterLiteral", &style_character_literal::COP),
    (
        "Style/ClassAndModuleChildren",
        &style_class_and_module_children::COP,
    ),
    ("Style/ClassCheck", &style_class_check::COP),
    (
        "Style/ClassEqualityComparison",
        &style_class_equality_comparison::COP,
    ),
    ("Style/ClassMethods", &style_class_methods::COP),
    (
        "Style/ClassMethodsDefinitions",
        &style_class_methods_definitions::COP,
    ),
    ("Style/ClassVars", &style_class_vars::COP),
    ("Style/CollectionCompact", &style_collection_compact::COP),
    ("Style/CollectionMethods", &style_collection_methods::COP),
    ("Style/CollectionQuerying", &style_collection_querying::COP),
    ("Style/ColonMethodCall", &style_colon_method_call::COP),
    (
        "Style/ColonMethodDefinition",
        &style_colon_method_definition::COP,
    ),
    ("Style/CombinableDefined", &style_combinable_defined::COP),
    ("Style/CombinableLoops", &style_combinable_loops::COP),
    ("Style/CommandLiteral", &style_command_literal::COP),
    ("Style/CommentAnnotation", &style_comment_annotation::COP),
    ("Style/CommentedKeyword", &style_commented_keyword::COP),
    ("Style/ComparableBetween", &style_comparable_between::COP),
    ("Style/ComparableClamp", &style_comparable_clamp::COP),
    (
        "Style/ConcatArrayLiterals",
        &style_concat_array_literals::COP,
    ),
    (
        "Style/ConditionalAssignment",
        &style_conditional_assignment::COP,
    ),
    ("Style/ConstantVisibility", &style_constant_visibility::COP),
    ("Style/Copyright", &style_copyright::COP),
    ("Style/DataInheritance", &style_data_inheritance::COP),
    ("Style/DateTime", &style_date_time::COP),
    ("Style/DefWithParentheses", &style_def_with_parentheses::COP),
    ("Style/DigChain", &style_dig_chain::COP),
    ("Style/Dir", &style_dir::COP),
    ("Style/DirEmpty", &style_dir_empty::COP),
    ("Style/DirectiveScope", &style_directive_scope::COP),
    (
        "Style/DisableCopsWithinSourceCodeDirective",
        &style_disable_cops_within_source_code_directive::COP,
    ),
    (
        "Style/DocumentDynamicEvalDefinition",
        &style_document_dynamic_eval_definition::COP,
    ),
    ("Style/Documentation", &style_documentation::COP),
    (
        "Style/DocumentationMethod",
        &style_documentation_method::COP,
    ),
    ("Style/DoubleNegation", &style_double_negation::COP),
    ("Style/EachForSimpleLoop", &style_each_for_simple_loop::COP),
    ("Style/EachWithObject", &style_each_with_object::COP),
    (
        "Style/EmptyBlockParameter",
        &style_empty_block_parameter::COP,
    ),
    ("Style/EmptyCaseCondition", &style_empty_case_condition::COP),
    (
        "Style/EmptyClassDefinition",
        &style_empty_class_definition::COP,
    ),
    ("Style/EmptyElse", &style_empty_else::COP),
    ("Style/EmptyHeredoc", &style_empty_heredoc::COP),
    (
        "Style/EmptyLambdaParameter",
        &style_empty_lambda_parameter::COP,
    ),
    ("Style/EmptyLiteral", &style_empty_literal::COP),
    ("Style/EmptyMethod", &style_empty_method::COP),
    (
        "Style/EmptyStringInsideInterpolation",
        &style_empty_string_inside_interpolation::COP,
    ),
    ("Style/Encoding", &style_encoding::COP),
    ("Style/EndBlock", &style_end_block::COP),
    ("Style/EndlessMethod", &style_endless_method::COP),
    ("Style/EnvHome", &style_env_home::COP),
    ("Style/EvalWithLocation", &style_eval_with_location::COP),
    ("Style/EvenOdd", &style_even_odd::COP),
    ("Style/ExactRegexpMatch", &style_exact_regexp_match::COP),
    (
        "Style/ExpandPathArguments",
        &style_expand_path_arguments::COP,
    ),
    (
        "Style/ExplicitBlockArgument",
        &style_explicit_block_argument::COP,
    ),
    (
        "Style/ExponentialNotation",
        &style_exponential_notation::COP,
    ),
    ("Style/FetchEnvVar", &style_fetch_env_var::COP),
    ("Style/FileEmpty", &style_file_empty::COP),
    ("Style/FileNull", &style_file_null::COP),
    ("Style/FileOpen", &style_file_open::COP),
    ("Style/FileRead", &style_file_read::COP),
    ("Style/FileTouch", &style_file_touch::COP),
    ("Style/FileWrite", &style_file_write::COP),
    ("Style/FloatDivision", &style_float_division::COP),
    ("Style/For", &style_for::COP),
    ("Style/FormatString", &style_format_string::COP),
    ("Style/FormatStringToken", &style_format_string_token::COP),
    (
        "Style/FrozenStringLiteralComment",
        &style_frozen_string_literal_comment::COP,
    ),
    ("Style/GlobalStdStream", &style_global_std_stream::COP),
    ("Style/GlobalVars", &style_global_vars::COP),
    ("Style/GuardClause", &style_guard_clause::COP),
    (
        "Style/HashAsLastArrayItem",
        &style_hash_as_last_array_item::COP,
    ),
    ("Style/HashConversion", &style_hash_conversion::COP),
    ("Style/HashEachMethods", &style_hash_each_methods::COP),
    ("Style/HashExcept", &style_hash_except::COP),
    ("Style/HashFetchChain", &style_hash_fetch_chain::COP),
    ("Style/HashLikeCase", &style_hash_like_case::COP),
    ("Style/HashLookupMethod", &style_hash_lookup_method::COP),
    ("Style/HashSlice", &style_hash_slice::COP),
    ("Style/HashSyntax", &style_hash_syntax::COP),
    ("Style/HashTransformKeys", &style_hash_transform_keys::COP),
    (
        "Style/HashTransformValues",
        &style_hash_transform_values::COP,
    ),
    (
        "Style/IdenticalConditionalBranches",
        &style_identical_conditional_branches::COP,
    ),
    ("Style/IfInsideElse", &style_if_inside_else::COP),
    ("Style/IfUnlessModifier", &style_if_unless_modifier::COP),
    (
        "Style/IfUnlessModifierOfIfUnless",
        &style_if_unless_modifier_of_if_unless::COP,
    ),
    (
        "Style/IfWithBooleanLiteralBranches",
        &style_if_with_boolean_literal_branches::COP,
    ),
    ("Style/IfWithSemicolon", &style_if_with_semicolon::COP),
    (
        "Style/ImplicitRuntimeError",
        &style_implicit_runtime_error::COP,
    ),
    ("Style/InPatternThen", &style_in_pattern_then::COP),
    ("Style/InfiniteLoop", &style_infinite_loop::COP),
    ("Style/InlineComment", &style_inline_comment::COP),
    ("Style/InverseMethods", &style_inverse_methods::COP),
    (
        "Style/InvertibleUnlessCondition",
        &style_invertible_unless_condition::COP,
    ),
    ("Style/IpAddresses", &style_ip_addresses::COP),
    ("Style/ItAssignment", &style_it_assignment::COP),
    ("Style/ItBlockParameter", &style_it_block_parameter::COP),
    (
        "Style/KeywordArgumentsMerging",
        &style_keyword_arguments_merging::COP,
    ),
    (
        "Style/KeywordParametersOrder",
        &style_keyword_parameters_order::COP,
    ),
    ("Style/Lambda", &style_lambda::COP),
    ("Style/LambdaCall", &style_lambda_call::COP),
    (
        "Style/LineEndConcatenation",
        &style_line_end_concatenation::COP,
    ),
    ("Style/MagicCommentFormat", &style_magic_comment_format::COP),
    (
        "Style/MapCompactWithConditionalBlock",
        &style_map_compact_with_conditional_block::COP,
    ),
    ("Style/MapIntoArray", &style_map_into_array::COP),
    ("Style/MapJoin", &style_map_join::COP),
    ("Style/MapToHash", &style_map_to_hash::COP),
    ("Style/MapToSet", &style_map_to_set::COP),
    (
        "Style/MethodCallWithArgsParentheses",
        &style_method_call_with_args_parentheses::COP,
    ),
    (
        "Style/MethodCallWithoutArgsParentheses",
        &style_method_call_without_args_parentheses::COP,
    ),
    (
        "Style/MethodCalledOnDoEndBlock",
        &style_method_called_on_do_end_block::COP,
    ),
    (
        "Style/MethodDefParentheses",
        &style_method_def_parentheses::COP,
    ),
    ("Style/MinMax", &style_min_max::COP),
    ("Style/MinMaxComparison", &style_min_max_comparison::COP),
    ("Style/MissingElse", &style_missing_else::COP),
    (
        "Style/MissingRespondToMissing",
        &style_missing_respond_to_missing::COP,
    ),
    ("Style/MixinGrouping", &style_mixin_grouping::COP),
    ("Style/MixinUsage", &style_mixin_usage::COP),
    ("Style/ModuleFunction", &style_module_function::COP),
    (
        "Style/ModuleMemberExistenceCheck",
        &style_module_member_existence_check::COP,
    ),
    (
        "Style/MultilineBlockChain",
        &style_multiline_block_chain::COP,
    ),
    (
        "Style/MultilineIfModifier",
        &style_multiline_if_modifier::COP,
    ),
    ("Style/MultilineIfThen", &style_multiline_if_then::COP),
    (
        "Style/MultilineInPatternThen",
        &style_multiline_in_pattern_then::COP,
    ),
    (
        "Style/MultilineMemoization",
        &style_multiline_memoization::COP,
    ),
    (
        "Style/MultilineMethodSignature",
        &style_multiline_method_signature::COP,
    ),
    (
        "Style/MultilineTernaryOperator",
        &style_multiline_ternary_operator::COP,
    ),
    ("Style/MultilineWhenThen", &style_multiline_when_then::COP),
    ("Style/MultipleComparison", &style_multiple_comparison::COP),
    ("Style/MutableConstant", &style_mutable_constant::COP),
    ("Style/NegatedIf", &style_negated_if::COP),
    (
        "Style/NegatedIfElseCondition",
        &style_negated_if_else_condition::COP,
    ),
    ("Style/NegatedUnless", &style_negated_unless::COP),
    ("Style/NegatedWhile", &style_negated_while::COP),
    ("Style/NegativeArrayIndex", &style_negative_array_index::COP),
    ("Style/NestedFileDirname", &style_nested_file_dirname::COP),
    ("Style/NestedModifier", &style_nested_modifier::COP),
    (
        "Style/NestedParenthesizedCalls",
        &style_nested_parenthesized_calls::COP,
    ),
    (
        "Style/NestedTernaryOperator",
        &style_nested_ternary_operator::COP,
    ),
    ("Style/Next", &style_next::COP),
    ("Style/NilComparison", &style_nil_comparison::COP),
    ("Style/NilLambda", &style_nil_lambda::COP),
    ("Style/NonNilCheck", &style_non_nil_check::COP),
    ("Style/Not", &style_not::COP),
    ("Style/NumberedParameters", &style_numbered_parameters::COP),
    (
        "Style/NumberedParametersLimit",
        &style_numbered_parameters_limit::COP,
    ),
    (
        "Style/NumericLiteralPrefix",
        &style_numeric_literal_prefix::COP,
    ),
    ("Style/NumericLiterals", &style_numeric_literals::COP),
    ("Style/NumericPredicate", &style_numeric_predicate::COP),
    ("Style/ObjectThen", &style_object_then::COP),
    ("Style/OneClassPerFile", &style_one_class_per_file::COP),
    ("Style/OneLineConditional", &style_one_line_conditional::COP),
    ("Style/OpenStructUse", &style_open_struct_use::COP),
    ("Style/OperatorMethodCall", &style_operator_method_call::COP),
    ("Style/OptionHash", &style_option_hash::COP),
    ("Style/OptionalArguments", &style_optional_arguments::COP),
    (
        "Style/OptionalBooleanParameter",
        &style_optional_boolean_parameter::COP,
    ),
    ("Style/OrAssignment", &style_or_assignment::COP),
    ("Style/ParallelAssignment", &style_parallel_assignment::COP),
    (
        "Style/ParenthesesAroundCondition",
        &style_parentheses_around_condition::COP,
    ),
    (
        "Style/PartitionInsteadOfDoubleSelect",
        &style_partition_instead_of_double_select::COP,
    ),
    (
        "Style/PercentLiteralDelimiters",
        &style_percent_literal_delimiters::COP,
    ),
    ("Style/PercentQLiterals", &style_percent_q_literals::COP),
    ("Style/PerlBackrefs", &style_perl_backrefs::COP),
    ("Style/PredicateWithKind", &style_predicate_with_kind::COP),
    (
        "Style/PreferredHashMethods",
        &style_preferred_hash_methods::COP,
    ),
    ("Style/Proc", &style_proc::COP),
    ("Style/QuotedSymbols", &style_quoted_symbols::COP),
    ("Style/RaiseArgs", &style_raise_args::COP),
    ("Style/RandomWithOffset", &style_random_with_offset::COP),
    ("Style/ReduceToHash", &style_reduce_to_hash::COP),
    ("Style/RedundantArgument", &style_redundant_argument::COP),
    (
        "Style/RedundantArrayConstructor",
        &style_redundant_array_constructor::COP,
    ),
    (
        "Style/RedundantArrayFlatten",
        &style_redundant_array_flatten::COP,
    ),
    (
        "Style/RedundantAssignment",
        &style_redundant_assignment::COP,
    ),
    ("Style/RedundantBegin", &style_redundant_begin::COP),
    ("Style/RedundantCapitalW", &style_redundant_capital_w::COP),
    ("Style/RedundantCondition", &style_redundant_condition::COP),
    (
        "Style/RedundantConditional",
        &style_redundant_conditional::COP,
    ),
    (
        "Style/RedundantConstantBase",
        &style_redundant_constant_base::COP,
    ),
    (
        "Style/RedundantCurrentDirectoryInPath",
        &style_redundant_current_directory_in_path::COP,
    ),
    (
        "Style/RedundantDoubleSplatHashBraces",
        &style_redundant_double_splat_hash_braces::COP,
    ),
    ("Style/RedundantEach", &style_redundant_each::COP),
    ("Style/RedundantException", &style_redundant_exception::COP),
    (
        "Style/RedundantFetchBlock",
        &style_redundant_fetch_block::COP,
    ),
    (
        "Style/RedundantFileExtensionInRequire",
        &style_redundant_file_extension_in_require::COP,
    ),
    (
        "Style/RedundantFilterChain",
        &style_redundant_filter_chain::COP,
    ),
    ("Style/RedundantFormat", &style_redundant_format::COP),
    ("Style/RedundantFreeze", &style_redundant_freeze::COP),
    (
        "Style/RedundantHeredocDelimiterQuotes",
        &style_redundant_heredoc_delimiter_quotes::COP,
    ),
    (
        "Style/RedundantInitialize",
        &style_redundant_initialize::COP,
    ),
    (
        "Style/RedundantInterpolation",
        &style_redundant_interpolation::COP,
    ),
    (
        "Style/RedundantInterpolationUnfreeze",
        &style_redundant_interpolation_unfreeze::COP,
    ),
    (
        "Style/RedundantLineContinuation",
        &style_redundant_line_continuation::COP,
    ),
    ("Style/RedundantMinMaxBy", &style_redundant_min_max_by::COP),
    (
        "Style/RedundantParentheses",
        &style_redundant_parentheses::COP,
    ),
    ("Style/RedundantPercentQ", &style_redundant_percent_q::COP),
    (
        "Style/RedundantRegexpArgument",
        &style_redundant_regexp_argument::COP,
    ),
    (
        "Style/RedundantRegexpCharacterClass",
        &style_redundant_regexp_character_class::COP,
    ),
    (
        "Style/RedundantRegexpConstructor",
        &style_redundant_regexp_constructor::COP,
    ),
    (
        "Style/RedundantRegexpEscape",
        &style_redundant_regexp_escape::COP,
    ),
    ("Style/RedundantReturn", &style_redundant_return::COP),
    ("Style/RedundantSelf", &style_redundant_self::COP),
    (
        "Style/RedundantSelfAssignment",
        &style_redundant_self_assignment::COP,
    ),
    (
        "Style/RedundantSelfAssignmentBranch",
        &style_redundant_self_assignment_branch::COP,
    ),
    ("Style/RedundantSort", &style_redundant_sort::COP),
    ("Style/RedundantSortBy", &style_redundant_sort_by::COP),
    (
        "Style/RedundantStringEscape",
        &style_redundant_string_escape::COP,
    ),
    (
        "Style/RedundantStructKeywordInit",
        &style_redundant_struct_keyword_init::COP,
    ),
    ("Style/RegexpLiteral", &style_regexp_literal::COP),
    ("Style/RequireOrder", &style_require_order::COP),
    ("Style/RescueModifier", &style_rescue_modifier::COP),
    (
        "Style/RescueStandardError",
        &style_rescue_standard_error::COP,
    ),
    ("Style/ReturnNil", &style_return_nil::COP),
    (
        "Style/ReturnNilInPredicateMethodDefinition",
        &style_return_nil_in_predicate_method_definition::COP,
    ),
    ("Style/ReverseFind", &style_reverse_find::COP),
    ("Style/SafeNavigation", &style_safe_navigation::COP),
    (
        "Style/SafeNavigationChainLength",
        &style_safe_navigation_chain_length::COP,
    ),
    ("Style/Sample", &style_sample::COP),
    ("Style/SelectByKind", &style_select_by_kind::COP),
    ("Style/SelectByRange", &style_select_by_range::COP),
    ("Style/SelectByRegexp", &style_select_by_regexp::COP),
    ("Style/SelfAssignment", &style_self_assignment::COP),
    ("Style/Semicolon", &style_semicolon::COP),
    ("Style/Send", &style_send::COP),
    (
        "Style/SendWithLiteralMethodName",
        &style_send_with_literal_method_name::COP,
    ),
    ("Style/SignalException", &style_signal_exception::COP),
    ("Style/SingleArgumentDig", &style_single_argument_dig::COP),
    (
        "Style/SingleLineBlockParams",
        &style_single_line_block_params::COP,
    ),
    (
        "Style/SingleLineDoEndBlock",
        &style_single_line_do_end_block::COP,
    ),
    ("Style/SingleLineMethods", &style_single_line_methods::COP),
    ("Style/SlicingWithRange", &style_slicing_with_range::COP),
    (
        "Style/SoleNestedConditional",
        &style_sole_nested_conditional::COP,
    ),
    ("Style/SpecialGlobalVars", &style_special_global_vars::COP),
    (
        "Style/StabbyLambdaParentheses",
        &style_stabby_lambda_parentheses::COP,
    ),
    ("Style/StaticClass", &style_static_class::COP),
    ("Style/StderrPuts", &style_stderr_puts::COP),
    ("Style/StringChars", &style_string_chars::COP),
    (
        "Style/StringConcatenation",
        &style_string_concatenation::COP,
    ),
    ("Style/StringHashKeys", &style_string_hash_keys::COP),
    ("Style/StringLiterals", &style_string_literals::COP),
    (
        "Style/StringLiteralsInInterpolation",
        &style_string_literals_in_interpolation::COP,
    ),
    ("Style/StringMethods", &style_string_methods::COP),
    ("Style/Strip", &style_strip::COP),
    ("Style/StructInheritance", &style_struct_inheritance::COP),
    ("Style/SuperArguments", &style_super_arguments::COP),
    (
        "Style/SuperWithArgsParentheses",
        &style_super_with_args_parentheses::COP,
    ),
    ("Style/SwapValues", &style_swap_values::COP),
    ("Style/SymbolArray", &style_symbol_array::COP),
    ("Style/SymbolLiteral", &style_symbol_literal::COP),
    ("Style/SymbolProc", &style_symbol_proc::COP),
    ("Style/TallyMethod", &style_tally_method::COP),
    ("Style/TernaryParentheses", &style_ternary_parentheses::COP),
    ("Style/TimeNow", &style_time_now::COP),
    (
        "Style/TopLevelMethodDefinition",
        &style_top_level_method_definition::COP,
    ),
    (
        "Style/TrailingBodyOnClass",
        &style_trailing_body_on_class::COP,
    ),
    (
        "Style/TrailingBodyOnMethodDefinition",
        &style_trailing_body_on_method_definition::COP,
    ),
    (
        "Style/TrailingBodyOnModule",
        &style_trailing_body_on_module::COP,
    ),
    (
        "Style/TrailingCommaInArguments",
        &style_trailing_comma_in_arguments::COP,
    ),
    (
        "Style/TrailingCommaInArrayLiteral",
        &style_trailing_comma_in_array_literal::COP,
    ),
    (
        "Style/TrailingCommaInBlockArgs",
        &style_trailing_comma_in_block_args::COP,
    ),
    (
        "Style/TrailingCommaInHashLiteral",
        &style_trailing_comma_in_hash_literal::COP,
    ),
    (
        "Style/TrailingMethodEndStatement",
        &style_trailing_method_end_statement::COP,
    ),
    (
        "Style/TrailingUnderscoreVariable",
        &style_trailing_underscore_variable::COP,
    ),
    ("Style/TrivialAccessors", &style_trivial_accessors::COP),
    ("Style/UnlessElse", &style_unless_else::COP),
    (
        "Style/UnlessLogicalOperators",
        &style_unless_logical_operators::COP,
    ),
    ("Style/UnpackFirst", &style_unpack_first::COP),
    (
        "Style/VariableInterpolation",
        &style_variable_interpolation::COP,
    ),
    ("Style/WhenThen", &style_when_then::COP),
    ("Style/WhileUntilDo", &style_while_until_do::COP),
    ("Style/WhileUntilModifier", &style_while_until_modifier::COP),
    ("Style/WordArray", &style_word_array::COP),
    ("Style/YAMLFileRead", &style_yaml_file_read::COP),
    ("Style/YodaCondition", &style_yoda_condition::COP),
    ("Style/YodaExpression", &style_yoda_expression::COP),
    (
        "Style/ZeroLengthPredicate",
        &style_zero_length_predicate::COP,
    ),
];
// END GENERATED

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_is_sorted_and_consistent() {
        assert!(
            ALL.windows(2).all(|w| w[0].0 < w[1].0),
            "ALL must be sorted"
        );
        for (name, cop) in ALL {
            match (cop.status, cop.native) {
                (Status::Bridge, Some(_)) => panic!("{name}: Bridge but native"),
                (Status::Ported | Status::Verified, None) => panic!("{name}: no native cop"),
                _ => {}
            }
            if let Some(native) = cop.native {
                assert_eq!(native.name(), *name);
                assert_eq!(find(name).map(|c| c.name()), Some(*name));
            }
        }
        assert!(find("Style/StringLiterals").is_some());
        // Any cop still on the bridge has no native implementation.
        if let Some((name, _)) = ALL.iter().find(|(_, c)| c.native.is_none()) {
            assert!(find(name).is_none(), "{name}");
        }
        assert!(find("Custom/NotACop").is_none());
    }

    /// Every native cop configures with the default configuration (at the
    /// default target Ruby, at a Prism one, and at 3.4 under
    /// parser_whitequark). A cop whose `configure` fails runs in the bridge
    /// without a word, so its port would do nothing, and bench/copdiff.rb
    /// would compare upstream with upstream.
    #[test]
    fn every_native_cop_configures_with_the_default_config() {
        use crate::config::{ConfigOptions, ConfigStore};
        let mut failures = vec![];
        let mut checked = 0;
        for yml in [
            "",
            "AllCops:\n  TargetRubyVersion: 3.4\n",
            "AllCops:\n  TargetRubyVersion: 3.4\n  ParserEngine: parser_whitequark\n",
        ] {
            let dir = std::env::temp_dir().join(format!(
                "rubocop-native-default-configure-{}-{}",
                std::process::id(),
                yml.len()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            if !yml.is_empty() {
                std::fs::write(dir.join(".rubocop.yml"), yml).unwrap();
            }
            let mut opts = ConfigOptions::new(dir.clone());
            opts.home = None;
            opts.xdg_config_home = None;
            let store = ConfigStore::new(opts).unwrap();
            let config = store.for_dir(&dir).unwrap();
            for (name, cop) in ALL {
                let Some(native) = cop.native else { continue };
                checked += 1;
                let cop_config = config.for_badge_owned(name);
                if let Err(e) = native.configure(&cop_config, &config) {
                    let target = if yml.is_empty() {
                        "default target"
                    } else if yml.contains("parser_whitequark") {
                        "Ruby 3.4, parser_whitequark"
                    } else {
                        "Ruby 3.4"
                    };
                    failures.push(format!("{name} ({target}): {e}"));
                }
            }
            let _ = std::fs::remove_dir_all(&dir);
        }
        assert!(checked > 400, "{checked}");
        assert!(
            failures.is_empty(),
            "configure failed:\n{}",
            failures.join("\n")
        );
    }
}
