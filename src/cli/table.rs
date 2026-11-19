//! RuboCop 1.92.3's option definitions (`RuboCop::Options#define_options`)
//! and help texts (`RuboCop::OptionsHelp::TEXT`), in definition order.

/// What an option's block does beyond `@options[key] = value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Plain,
    /// `-l`: `only << 'Lint'`.
    Lint,
    /// `-x`: `only << 'Layout'`, `autocorrect = true`.
    FixLayout,
    /// `--except` / `--only` (`add_cop_selection_csv_option`).
    CopList,
    Changed,
    FailLevel,
    CacheRoot,
    Format,
    Out,
    MaxOffenses,
    /// `-a`: `safe_autocorrect = true`.
    SafeAutocorrect,
    /// `--auto-correct`, `--safe-auto-correct`: deprecated spellings of `-a`.
    DeprecatedSafe,
    /// `-A`: `autocorrect = true`.
    AutocorrectAll,
    /// `--auto-correct-all`: deprecated spelling of `-A`.
    DeprecatedAll,
    RegenerateTodo,
    ExcludeLimit,
    /// `--show-cops`, `--show-docs-url`: optional comma list.
    ShowList,
    Explain,
    Plugin,
    Require,
    Profile,
}

pub struct OptDef {
    pub short: Option<&'static str>,
    pub long: &'static str,
    /// `long_opt_symbol`: the key in upstream's options hash.
    pub key: &'static str,
    pub kind: Kind,
}

pub enum Entry {
    Section(&'static str),
    Opt(OptDef),
}

const fn o(
    short: Option<&'static str>,
    long: &'static str,
    key: &'static str,
    kind: Kind,
) -> Entry {
    Entry::Opt(OptDef {
        short,
        long,
        key,
        kind,
    })
}

use Kind::*;

pub const ENTRIES: &[Entry] = &[
    Entry::Section("Basic Options"),
    o(Some("-l"), "--lint", "lint", Lint),
    o(Some("-x"), "--fix-layout", "fix_layout", FixLayout),
    o(None, "--safe", "safe", Plain),
    o(None, "--except [COP1,COP2,...]", "except", CopList),
    o(None, "--only [COP1,COP2,...]", "only", CopList),
    o(None, "--only-guide-cops", "only_guide_cops", Plain),
    o(Some("-F"), "--fail-fast", "fail_fast", Plain),
    o(
        None,
        "--disable-pending-cops",
        "disable_pending_cops",
        Plain,
    ),
    o(None, "--enable-pending-cops", "enable_pending_cops", Plain),
    o(None, "--disable-all-cops", "disable_all_cops", Plain),
    o(None, "--enable-all-cops", "enable_all_cops", Plain),
    o(None, "--[no-]preview", "preview", Plain),
    o(
        None,
        "--ignore-disable-comments",
        "ignore_disable_comments",
        Plain,
    ),
    o(None, "--force-exclusion", "force_exclusion", Plain),
    o(
        None,
        "--only-recognized-file-types",
        "only_recognized_file_types",
        Plain,
    ),
    o(
        None,
        "--ignore-parent-exclusion",
        "ignore_parent_exclusion",
        Plain,
    ),
    o(
        None,
        "--ignore-unrecognized-cops",
        "ignore_unrecognized_cops",
        Plain,
    ),
    o(
        None,
        "--force-default-config",
        "force_default_config",
        Plain,
    ),
    o(None, "--changed [REVISION]", "changed", Changed),
    o(Some("-s"), "--stdin FILE", "stdin", Plain),
    o(None, "--editor-mode", "editor_mode", Plain),
    o(Some("-P"), "--[no-]parallel", "parallel", Plain),
    o(None, "--raise-cop-error", "raise_cop_error", Plain),
    o(None, "--fail-level SEVERITY", "fail_level", FailLevel),
    Entry::Section("Caching"),
    o(Some("-C"), "--cache FLAG", "cache", Plain),
    o(None, "--cache-root DIR", "cache_root", CacheRoot),
    Entry::Section("LSP Option"),
    o(None, "--lsp", "lsp", Plain),
    Entry::Section("MCP Option"),
    o(None, "--mcp", "mcp", Plain),
    Entry::Section("Server Options"),
    o(None, "--[no-]server", "server", Plain),
    o(None, "--restart-server", "restart_server", Plain),
    o(None, "--start-server", "start_server", Plain),
    o(None, "--stop-server", "stop_server", Plain),
    o(None, "--server-status", "server_status", Plain),
    o(None, "--no-detach", "no_detach", Plain),
    Entry::Section("Output Options"),
    o(Some("-f"), "--format FORMATTER", "format", Format),
    o(
        Some("-D"),
        "--[no-]display-cop-names",
        "display_cop_names",
        Plain,
    ),
    o(Some("-E"), "--extra-details", "extra_details", Plain),
    o(
        Some("-S"),
        "--display-style-guide",
        "display_style_guide",
        Plain,
    ),
    o(Some("-o"), "--out FILE", "out", Out),
    o(None, "--stderr", "stderr", Plain),
    o(None, "--display-time", "display_time", Plain),
    o(None, "--display-only-failed", "display_only_failed", Plain),
    o(
        None,
        "--display-only-fail-level-offenses",
        "display_only_fail_level_offenses",
        Plain,
    ),
    o(
        None,
        "--display-only-correctable",
        "display_only_correctable",
        Plain,
    ),
    o(
        None,
        "--display-only-safe-correctable",
        "display_only_safe_correctable",
        Plain,
    ),
    o(None, "--display-suppressed", "display_suppressed", Plain),
    o(
        None,
        "--max-offenses-per-cop COUNT",
        "max_offenses_per_cop",
        MaxOffenses,
    ),
    Entry::Section("Autocorrection"),
    o(Some("-a"), "--autocorrect", "autocorrect", SafeAutocorrect),
    o(None, "--auto-correct", "auto_correct", DeprecatedSafe),
    o(
        None,
        "--safe-auto-correct",
        "safe_auto_correct",
        DeprecatedSafe,
    ),
    o(
        Some("-A"),
        "--autocorrect-all",
        "autocorrect_all",
        AutocorrectAll,
    ),
    o(
        None,
        "--auto-correct-all",
        "auto_correct_all",
        DeprecatedAll,
    ),
    o(
        None,
        "--disable-uncorrectable",
        "disable_uncorrectable",
        Plain,
    ),
    o(None, "--diff", "diff", Plain),
    Entry::Section("Config Generation"),
    o(None, "--auto-gen-config", "auto_gen_config", Plain),
    o(None, "--regenerate-todo", "regenerate_todo", RegenerateTodo),
    o(
        None,
        "--report-unused-todo-entries",
        "report_unused_todo_entries",
        Plain,
    ),
    o(None, "--exclude-limit COUNT", "exclude_limit", ExcludeLimit),
    o(None, "--no-exclude-limit", "no_exclude_limit", Plain),
    o(None, "--[no-]offense-counts", "offense_counts", Plain),
    o(
        None,
        "--[no-]auto-gen-only-exclude",
        "auto_gen_only_exclude",
        Plain,
    ),
    o(
        None,
        "--[no-]auto-gen-timestamp",
        "auto_gen_timestamp",
        Plain,
    ),
    o(
        None,
        "--[no-]auto-gen-enforced-style",
        "auto_gen_enforced_style",
        Plain,
    ),
    Entry::Section("Additional Modes"),
    o(
        Some("-L"),
        "--list-target-files",
        "list_target_files",
        Plain,
    ),
    o(
        None,
        "--list-enabled-cops-for PATH",
        "list_enabled_cops_for",
        Plain,
    ),
    o(None, "--show-cops [COP1,COP2,...]", "show_cops", ShowList),
    o(
        None,
        "--show-docs-url [COP1,COP2,...]",
        "show_docs_url",
        ShowList,
    ),
    o(None, "--explain COP1,COP2,...", "explain", Explain),
    Entry::Section("General Options"),
    o(None, "--init", "init", Plain),
    o(Some("-c"), "--config FILE", "config", Plain),
    o(Some("-d"), "--debug", "debug", Plain),
    o(None, "--plugin FILE", "plugin", Plugin),
    o(Some("-r"), "--require FILE", "require", Require),
    o(None, "--[no-]color", "color", Plain),
    o(Some("-v"), "--version", "version", Plain),
    o(Some("-V"), "--verbose-version", "verbose_version", Plain),
    // `add_profile_options` is only defined on CRuby off Windows, which is
    // the platform this port targets.
    Entry::Section("Profiling Options"),
    o(None, "--profile", "profile", Profile),
    o(None, "--memory", "memory", Plain),
];

/// `RuboCop::Cop::Severity::NAMES + [:autocorrect]` and `CODE_TABLE.merge(A: :autocorrect)`,
/// in the order OptionParser's CompletingHash receives them.
pub const FAIL_LEVELS: &[(&str, &str)] = &[
    ("info", "info"),
    ("refactor", "refactor"),
    ("convention", "convention"),
    ("warning", "warning"),
    ("error", "error"),
    ("fatal", "fatal"),
    ("autocorrect", "autocorrect"),
    ("I", "info"),
    ("R", "refactor"),
    ("C", "convention"),
    ("W", "warning"),
    ("E", "error"),
    ("F", "fatal"),
    ("A", "autocorrect"),
];

/// `FormatterSet::BUILTIN_FORMATTERS_FOR_KEYS.keys`.
pub const FORMATTER_KEYS: &[&str] = &[
    "[a]utogenconf",
    "[c]lang",
    "[e]macs",
    "[fi]les",
    "[fu]ubar",
    "[g]ithub",
    "[h]tml",
    "[j]son",
    "[ju]nit",
    "[m]arkdown",
    "[o]ffenses",
    "[pa]cman",
    "[p]rogress",
    "[q]uiet",
    "[sa]rif",
    "[s]imple",
    "[t]ap",
    "[w]orst",
];

/// `RuboCop::OptionsHelp::TEXT[key]`.
pub fn help_text(key: &str) -> Vec<String> {
    let lines: &[&str] = match key {
        "only" => &["Run only the given cop(s)."],
        "only_guide_cops" => &["Run only cops for rules that link to a", "style guide."],
        "except" => &["Exclude the given cop(s)."],
        "plugin" => &["Load a RuboCop plugin."],
        "require" => &["Require Ruby file."],
        "config" => &["Specify configuration file."],
        "auto_gen_config" => &["Generate a configuration file acting as a", "TODO list."],
        "regenerate_todo" => &[
            "Regenerate the TODO configuration file using",
            "the last configuration. If there is no existing",
            "TODO file, acts like --auto-gen-config.",
        ],
        "report_unused_todo_entries" => &[
            "Also report TODO configuration file entries that",
            "are no longer needed, and fail if any are found.",
        ],
        "offense_counts" => &[
            "Include offense counts in configuration",
            "file generated by --auto-gen-config.",
            "Default is true.",
        ],
        "auto_gen_timestamp" => &[
            "Include the date and time when the --auto-gen-config",
            "was run in the file it generates. Default is true.",
        ],
        "auto_gen_enforced_style" => &[
            "Add a setting to the TODO configuration file to enforce",
            "the style used, rather than a per-file exclusion",
            "if one style is used in all files for cop with",
            "EnforcedStyle as a configurable option",
            "when the --auto-gen-config was run",
            "in the file it generates. Default is true.",
        ],
        "auto_gen_only_exclude" => &[
            "Generate only Exclude parameters and not Max",
            "when running --auto-gen-config, except if the",
            "number of files with offenses is bigger than",
            "exclude-limit. Default is false.",
        ],
        "max_offenses_per_cop" => &[
            "Report at most COUNT offenses per cop across the",
            "whole run, so a single noisy cop cannot bury the",
            "rest. Offenses beyond the limit are not reported",
            "and do not count towards the totals, the same way",
            "the other display filters work.",
        ],
        "exclude_limit" => &[
            "Set the limit for how many files to explicitly exclude.",
            "If there are more files than the limit, the cop will",
            "be disabled instead. Default is 15.",
        ],
        "disable_uncorrectable" => &[
            "Used with --autocorrect to annotate any",
            "offenses that do not support autocorrect",
            "with `rubocop:todo` comments.",
        ],
        "diff" => &[
            "Print a unified diff of what autocorrection",
            "would change, without writing any files.",
            "Turns on safe autocorrection unless a mode",
            "was already given with -a, -A or -x.",
        ],
        "no_exclude_limit" => &["Do not set the limit for how many files to exclude."],
        "force_exclusion" => &[
            "Any files excluded by `Exclude` in configuration",
            "files will be excluded, even if given explicitly",
            "as arguments.",
        ],
        "only_recognized_file_types" => &[
            "Inspect files given on the command line only if",
            "they are listed in `AllCops/Include` parameters",
            "of user configuration or default configuration.",
        ],
        "ignore_disable_comments" => &[
            "Report offenses even if they have been manually disabled",
            "with a `rubocop:disable` or `rubocop:todo` directive.",
        ],
        "ignore_parent_exclusion" => &[
            "Prevent from inheriting `AllCops/Exclude` from",
            "parent folders.",
        ],
        "ignore_unrecognized_cops" => &["Ignore unrecognized cops or departments in the config."],
        "changed" => &[
            "Inspect only the files that differ from a git",
            "revision, defaulting to HEAD. Untracked files",
            "count as changed. Pass a revision with",
            "`--changed=REVISION`.",
        ],
        "force_default_config" => &[
            "Use default configuration even if configuration",
            "files are present in the directory tree.",
        ],
        "format" => {
            let mut v: Vec<String> = [
                "Choose an output formatter. This option",
                "can be specified multiple times to enable",
                "multiple formatters at the same time.",
            ]
            .iter()
            .map(|s| s.to_string())
            .collect();
            for item in FORMATTER_KEYS {
                let default = if *item == "[p]rogress" {
                    " (default)"
                } else {
                    ""
                };
                v.push(format!("  {item}{default}"));
            }
            v.push("  custom formatter class name".to_string());
            return v;
        }
        "out" => &[
            "Write output to a file instead of STDOUT.",
            "This option applies to the previously",
            "specified --format, or the default format",
            "if no format is specified.",
        ],
        "fail_level" => &[
            "Minimum severity for exit with error code.",
            "Overrides `AllCops: FailLevel` in the configuration.",
            "  [A] autocorrect",
            "  [I] info",
            "  [R] refactor",
            "  [C] convention",
            "  [W] warning",
            "  [E] error",
            "  [F] fatal",
        ],
        "display_time" => &["Display elapsed time in seconds."],
        "display_only_failed" => &[
            "Only output offense messages. Omit passing",
            "cops. Only valid for --format junit.",
        ],
        "display_only_fail_level_offenses" => &[
            "Only output offense messages at",
            "the specified --fail-level or above.",
        ],
        "display_only_correctable" => &["Only output correctable offense messages."],
        "display_only_safe_correctable" => &[
            "Only output safe-correctable offense messages",
            "when combined with --display-only-correctable.",
        ],
        "display_suppressed" => &[
            "Also output offenses suppressed by directive",
            "comments. They do not affect the exit code.",
        ],
        "show_cops" => &[
            "Show the given cops, or all cops by",
            "default, and their configurations for the",
            "current directory.",
            "You can use `*` as a wildcard.",
        ],
        "explain" => &[
            "Explain what the given cops do: their",
            "description, configuration, whether they",
            "correct, and the examples from their own",
            "documentation.",
        ],
        "show_docs_url" => &[
            "Display url to documentation for the given",
            "cops, or base url by default.",
        ],
        "fail_fast" => &[
            "Inspect files in order of modification",
            "time and stop after the first file",
            "containing offenses.",
        ],
        "cache" => &[
            "Use result caching (FLAG=true) or don't",
            "(FLAG=false), default determined by",
            "configuration parameter AllCops: UseCache.",
        ],
        "cache_root" => &[
            "Set the cache root directory.",
            "Takes precedence over the configuration",
            "parameter AllCops: CacheRootDirectory and",
            "the $RUBOCOP_CACHE_ROOT environment variable.",
        ],
        "debug" => &["Display debug info."],
        "display_cop_names" => &["Display cop names in offense messages.", "Default is true."],
        "disable_pending_cops" => &["Run without pending cops."],
        "disable_all_cops" => &[
            "Run with all cops disabled by default,",
            "except `Lint/Syntax`. Overrides",
            "`AllCops/EnabledByDefault` and",
            "`AllCops/DisabledByDefault` in config files.",
        ],
        "display_style_guide" => &["Display style guide URLs in offense messages."],
        "enable_pending_cops" => &["Run with pending cops."],
        "preview" => &[
            "Opt in to unstable behavior: cops that are",
            "`Enabled: preview`, and changes to existing",
            "cops that are not the default yet.",
            "Overrides `AllCops: Preview`.",
        ],
        "enable_all_cops" => &[
            "Run with all cops enabled, including those",
            "disabled by default. Overrides",
            "`AllCops/EnabledByDefault` and",
            "`AllCops/DisabledByDefault` in config files.",
        ],
        "extra_details" => &["Display extra details in offense messages."],
        "lint" => &["Run only lint cops."],
        "safe" => &["Run only safe cops."],
        "stderr" => &[
            "Write all output to stderr except for the",
            "autocorrected source. This is especially useful",
            "when combined with --autocorrect and --stdin.",
        ],
        "list_target_files" => &["List all files RuboCop will inspect."],
        "list_enabled_cops_for" => &["List which cops will inspect a given file or", "directory."],
        "autocorrect" => &["Autocorrect offenses (only when it's safe)."],
        "auto_correct" => &["(same, deprecated)"],
        "safe_auto_correct" => &["(same, deprecated)"],
        "autocorrect_all" => &["Autocorrect offenses (safe and unsafe)."],
        "auto_correct_all" => &["(same, deprecated)"],
        "fix_layout" => &["Run only layout cops, with autocorrect on."],
        "color" => &["Force color output on or off."],
        "version" => &["Display version."],
        "verbose_version" => &["Display verbose version."],
        "parallel" => &[
            "Use available CPUs to execute inspection in",
            "parallel. Default is true.",
            "You can specify the number of parallel processes using",
            "the $PARALLEL_PROCESSOR_COUNT environment variable.",
        ],
        "stdin" => &[
            "Pipe source from STDIN, using FILE in offense",
            "reports. This is useful for editor integration.",
        ],
        "editor_mode" => &[
            "Optimize real-time feedback in editors,",
            "adjusting behaviors for editing experience.",
        ],
        "init" => &["Generate a .rubocop.yml file in the current directory."],
        "server" => &[
            "If a server process has not been started yet, start",
            "the server process and execute inspection with server.",
            "Default is false.",
            "You can specify the server host and port with the",
            "$RUBOCOP_SERVER_HOST and the $RUBOCOP_SERVER_PORT",
            "environment variables.",
        ],
        "restart_server" => &["Restart server process."],
        "start_server" => &["Start server process."],
        "stop_server" => &["Stop server process."],
        "server_status" => &["Show server status."],
        "no_detach" => &["Run the server process in the foreground."],
        "lsp" => &["Start a language server listening on STDIN."],
        "mcp" => &[
            "Start an MCP (Model Context Protocol) server that",
            "communicates over stdio.",
        ],
        "raise_cop_error" => &[
            "Raise cop-related errors with cause and location.",
            "This is used to prevent cops from failing silently.",
            "Default is false.",
        ],
        "profile" => &["Profile rubocop."],
        "memory" => &["Profile rubocop memory usage."],
        _ => &[],
    };
    lines.iter().map(|s| s.to_string()).collect()
}
