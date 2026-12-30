# Milestone 1 integration notes

What each module's author said the runner must do. The module APIs are in
their `mod.blood` doc comments; this page is the glue.

## cli (`src/cli/`)

- `cli::parse(args)` (args without argv[0]) → `Options` or `CliExit {stdout, stderr, status}`.
- Server pre-pass runs first: if `server.command` is start/stop/restart/status, only that field is set.
- `--stdin`: `opts.stdin` holds the path and `paths == [path]`; the runner reads stdin.
- Print `opts.warnings` to stderr before anything else.
- Exiting commands (`-v`, `-V`, `--show-cops`, …) run only after loading the config for the working directory (a broken config makes `-v` fail too). `--debug`/`--display-time` then print "Finished in …".
- `.rubocop` is read from the working directory only.
- Exit status: `cli::status::{minimum_severity_to_fail, considered_failure, offense_displayed, file_passed, run_status}`. `--format` doesn't affect status; `--display-only-*` filters do; `--max-offenses-per-cop` doesn't.
- `-V` needs Ruby-side versions (parser, prism, rubocop-ast, Ruby): TODO in `version.blood`.
- "Unrecognized cop or department" and `--only`/`--except` qualification happen in the runner (need the registry).
- `--plugin`/`-r` are recorded in order, to pass to `ConfigStore::with_cli_loads`.

## config + discovery (`src/config/`, `src/discovery.blood`)

- `ConfigStore::with_cli_loads(ConfigOptions::new(cwd) + flags, &loads)`; `for_file`/`for_dir`/`for_path`/`for_pwd`; `Config::bridge_document()` is what `ruby/worker.rb` registers. `ConfigStore`/`Config` are `Send + Sync`.
- `discovery::find_target_files(&store, &paths, &DiscoveryOptions)` equals `rubocop -L` exactly (order included) on the whole corpus.
- Ruby (`ruby/config_helper.rb`, one process per store) starts only for ERB with `<%`, `inherit_gem`, `require`/`plugins`, `--require`/`--plugin`; `store.started_ruby()` reports it.
- `Config::enabled_cops(&RegistryOptions)`, `cop_relevant_file`, `cop_supports_target_ruby/rails`, `pending_cops()` (for the pending-cops notice).
- Not ported: remote `inherit_from`, `--changed`, project index.

## directives (`src/directives/`)

- `CommentConfig::new(src, &parse_result, &comments(&parse_result), path, &registry, &directive_config)`; `Err(AmbiguousCopName)` aborts the run with exit 2 and `Error: Ambiguous cop name …`.
- Implement `CopRegistry` (global registry incl. plugins, in registry order: `src/directives/cops_1_92_3.tsv`, `CopIndex::new`) and `DirectiveConfig` per file: `config_disabled_cops()` (Registry#disabled_names, registry order), `enabled_set_to_true`, `cop_enabled` (incl. `--only`, `--safe`), `pending_not_enabled`, `disabled_by_preview`, `cop_excluded_for_file`.
- Flow: `offense_disabled(cop, begin, end)` per offense (a disabled offense gets no correction) → `redundant_disables(...)` over all offenses incl. disabled (minus those corrected this run) → drop disabled.
- Returned messages are bare (no MessageAnnotator prefix); severity is Warning before config `Severity`/`AutoCorrect` overrides.
- `cc.warnings()` print as `"<smart path>: Warning: …"`.
- Bridge workers may print their own "no department given" warnings: avoid duplicates.

## source + formatter (`src/source.blood`, `src/formatter/`)

- `FormatterSet::from_specs(&[(key, Option<path>)], &opts, StdStream::stdout() or ::stderr() for --stderr)`; default `[("progress", None)]`; a lone `-o` applies to it. Send other stdout writes through a clone of the same `StdStream`. `close()` at the end.
- `FormatterOptions`: `global_color = global_color(cli_color)`, `color`, `safe_autocorrect` (-a), `display_style_guide` (-S), `metadata` (JSON ruby_* fields), `minimum_severity_to_fail`, `cop_autocorrect` (from the *default* config, as upstream's offenses formatter), `pwd`.
- Call order: `started`, then per file in target order `file_started` → `file_problems` → `file_finished`, then `finished`. Serial order = upstream `--no-parallel` (matters only for pacman).
- Messages must arrive annotated (cop name prefix; omitted when the last `--format` is json unless `-D`).
- Mark global offenses (Lint/Syntax for encoding errors) `global: true`; `SourceFile::encoding_error()` gives the text (capitalise, add a period).

## bridge (`src/bridge/pool.blood`)

- `Pool::new(PoolOptions{max_workers, cwd, timeout})`, `prewarm(n)`, `inspect(path, src, &ConfigDoc{id, bytes}, &CopSet{id, names}) -> FileResult {offenses: Vec<BridgeOffense>, diagnostics, failure, unknown_cops}`, `shutdown()`, `stats`.
- Workers run cops with `ignore_disable_comments`, filter by per-cop Include/Exclude and target Ruby/Rails version themselves (CopSet#cops_for), and return every offense with byte ranges and edits.
- `Lint/RedundantCopDisableDirective` must not be sent to the bridge (the native program runs it).
