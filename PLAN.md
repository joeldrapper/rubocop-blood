# Plan

Current milestone: **1 (bridge baseline), in progress.** Milestone 0 merged (PR #1). RuboCop
1.92.3 is pinned and N = 20 is set (both signed off 2026-11-19).

## Decisions needed from Joel

None.

## Distance from the release gate

| Gate condition | Status |
|---|---|
| Every default-enabled cop native and verified | 0 of 394 verified; 1 ported with zero diffs (Style/StringLiterals) |
| No Ruby process with default config | not yet (no CLI) |
| Cold runs ≥ 20× faster on the benchmark corpus (≤ 5.4 s vs 109.0 s) | spike projection 30-70× |
| Zero unexplained diffs (offenses + autocorrect) | harness not built (milestone 1) |

## Milestone 0: spike (done)

- [x] Corpus pinned, default-config copies, per-cop cost measured (`COPS.md`)
- [x] Prism parsing via `ruby-prism`
- [x] Native Style/StringLiterals: zero diffs, 5 repos × up to 4 configs
- [x] Ruby worker pool + protocol v0; all default cops through the bridge
      match upstream except `Lint/RedundantCopDisableDirective` (Rust-owned)
- [x] Boot / round-trip / per-cop measurements, findings and risks
      (`docs/spike-findings.md`)

## Milestone 1: internal baseline via the bridge (next)

Serialised (shared infrastructure), in this order; reviewer on each:

1. **Source positions**: CRLF normalisation and non-UTF-8 encodings in
   `LineIndex` (bridge spike found `length` off by one on ranges spanning
   CRLF), magic encoding comments.
2. **CLI + file discovery**: flags, target-file rules (`AllCops`
   Include/Exclude, `--force-exclusion`, hidden files, `.gitignore`-free
   semantics as upstream), exit codes.
3. **Config resolution in Rust**: `inherit_from`, `inherit_gem`,
   `inherit_mode`, `require`/`plugins` (recorded and handed to workers),
   nested `.rubocop.yml`, per-cop Include/Exclude, `AllCops`, TargetRuby and
   Rails version detection, version-dependent defaults, `NewCops`,
   `DisabledByDefault`, `EnabledByDefault`. Replace `ruby/dump_config.rb`.
4. **Disable comments**: `rubocop:disable`/`enable`/`todo`, `all`,
   department names, `cop_opted_in?` via `rubocop:enable`,
   Lint/RedundantCopDisableDirective as a Rust pass over all offenses.
5. **Formatters**: `json` and `progress` first, written as streaming writers
   (the spike's `serde_json::Value` output cost ~1 s per 100k offenses).
6. **Differential harness**: run upstream and native on every corpus repo,
   with the repo's own config and with default config, compare offenses
   exactly; spec-suite extraction of inputs from RuboCop's and plugins'
   specs; CI job.
7. Bridge hardening: per-request timeout, worker pre-warm before `hello`,
   plugins via `require`/`plugins`, worker cwd.

Milestone 3 ports can start as soon as step 6 works, highest cost first
(`COPS.md`).

## Open tasks

Milestone 1 runs as parallel workers on disjoint modules (contract:
`docs/m1-modules.md`), then one integration into the runner.

| Task | Owner | Status |
|---|---|---|
| Steps 1 + 5: source positions/encodings, streaming formatters | worker A | merged (PR #2) |
| Step 4: disable comments, Lint/RedundantCopDisableDirective | worker C | merged (PR #2) |
| Step 2 (CLI): option parsing, help/version, exit codes | worker D | merged (PR #2) |
| Step 7: bridge pool, timeouts, prewarm, plugins | lead | merged (PR #2) |
| Steps 2 (discovery) + 3: config resolution, target finder | worker B | PR #3 |
| Runner integration, native-cop hook, differential harness + CI (step 6) | worker E | in progress |
| Spec-suite input extraction (step 6) | worker F | in progress |
| Lint/Syntax for TargetRubyVersion < 3.3 | Joel decided option A (DECISIONS.md); gate built in M3 | done |

## Risks

See `docs/spike-findings.md` § Risks. The ones that can move the plan:
syntax-version gating for TargetRubyVersion < 3.3 (Prism's oldest grammar is
3.3; upstream uses the Parser gem there), and flat cop cost (no small set of
hot cops; speedup comes only with near-complete native coverage).
