# Plan

Current milestone: **3 (native default cops).** Milestone 0 merged (PR #1); milestone 1 merged (PRs #2-#4); milestone 2 (autocorrect) done in PR #9. RuboCop
1.92.3 is pinned and N = 20 is set (both signed off 2026-11-19). The project moved from
Rust to Blood on 2026-12-30 (DECISIONS.md); older entries below name the Rust
files, whose Blood versions have the same paths.

## Decisions needed from Joel

None.

## Distance from the release gate

| Gate condition | Status |
|---|---|
| Every default-enabled cop native and verified | 0 of 394 verified; 1 ported with zero diffs (Style/StringLiterals) |
| No Ruby process with default config | CLI in place; Ruby still starts (one native cop, and Lint/Syntax is always on) |
| Cold runs ≥ 20× faster on the benchmark corpus (≤ 5.4 s vs 109.0 s) | spike projection 30-70× |
| Zero unexplained diffs (offenses + autocorrect) | offenses: 0 diffs on the corpus (5 repos × 2 configs × 2 modes) and on the spec corpus (4 suites); autocorrect `-a` and `-A`: 0 diffs on the same corpus and spec suites (offenses, output, every corrected file byte for byte) |
| Clean full regression run on the release commit (`bench/regression.sh`, or the manual `regression.yml` workflow: whole corpus, own and default config, the 4 spec suites, offenses, `-a`, `-A` and the token stream) | script added; first full run pending |

## Milestone 0: spike (done)

- [x] Corpus pinned, default-config copies, per-cop cost measured (`COPS.md`)
- [x] Prism parsing via `ruby-prism`
- [x] Native Style/StringLiterals: zero diffs, 5 repos × up to 4 configs
- [x] Ruby worker pool + protocol v0; all default cops through the bridge
      match upstream except `Lint/RedundantCopDisableDirective` (Rust-owned)
- [x] Boot / round-trip / per-cop measurements, findings and risks
      (`docs/spike-findings.md`)

## Milestone 1: internal baseline via the bridge (done, PRs #2-#4)

Status: `rubocop-native [options] [files]` runs as `rubocop` 1.92.3 for
inspection, with Style/StringLiterals native and every other cop in the
bridge. `bench/difftest.rb` compares it with upstream exactly (exit status,
file list, every offense field, JSON summary and metadata, `--format
progress` byte for byte); CI runs it on sinatra.

Results (bridge-only and native, every repo, its own config and default
config): **0 diffs** on rails, mastodon, rubocop-rspec, sinatra and
discourse, stderr identical as a set of lines. Spec corpus: 0 diffs on
rubocop-performance, rubocop-rails, rubocop-rspec and rubocop core (31,234
files, both modes; its earlier 19 diffs were fixed, or reproduced as an
upstream bug, see DIVERGENCES.md).

Cold wall time, default config, 4 cores, median of 3 (`bench/bench_cold.sh`,
upstream measured in the same session):

| repo | upstream | bridge only | native (1 cop) | bridge share of thread time |
|---|---:|---:|---:|---:|
| rails | 50.9 s | 46.6 s | 45.7 s | 99% |
| mastodon | 22.0 s | 19.2 s | 18.1 s | 97% |
| rubocop-rspec | 3.85 s | 3.54 s | 3.19 s | 97% |
| sinatra | 4.00 s | 3.99 s | 3.20 s | 93% |
| total | 80.7 s | 73.3 s | 70.2 s | |

The first worker is ready after ~0.45 s. Not supported yet (milestone 2 added autocorrect, below):
the result cache (cache flags are accepted and ignored), `--auto-gen-config`,
`--show-cops`/`--show-docs-url`, `--explain`, server, LSP and MCP modes,
extension versions in `-V`.

Original plan:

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

## Milestone 2: Rust-owned autocorrect (done, PR #9)

`-a`, `-A`, `-x` and `--stdin` with autocorrect. Rust owns the single
corrector (`src/corrector.rs`, a port of Parser's `TreeRewriter` with
RuboCop's `Corrector` policy, checked against upstream's on 1,200 random
call/merge cases), collation in team order with
`autocorrect_incompatible_with`, the iterate-until-stable loop (infinite
loop detection, 200 iterations), `Lint/RedundantCopDisableDirective`
corrections, and writing files. Workers return each cop's corrector as an
action tree (bridge protocol v1) and never apply it. Native cops return
`edits` (replacements) or an `Offense::corrector`; `src/cops/mod.rs`
describes both.

Results (`bench/difftest.rb --autocorrect a|A`: offenses, progress output,
exit status and every corrected file byte for byte): **0 diffs** for `-a`
and `-A` on rails, mastodon, rubocop-rspec, sinatra and discourse (own and
default config, bridge-only and native; 15,821 files corrected under `-a`,
16,512 under `-A`) and on the 4 spec suites (47,003 files; 16,063 corrected
under `-a`, 22,420 under `-A`). CI runs `-A` on sinatra.

## Open tasks

Milestone 1 is done (PRs #2, #3, #4); its module contract and glue are in
`docs/m1-modules.md` and `docs/m1-integration-notes.md`.

| Task | Owner | Status |
|---|---|---|
| Milestone 2: single corrector + iterate-until-stable loop, `-a`/`-A` byte-identical | M2 thread | done (PR #9) |
| M2 follow-ups: `--diff` (needs `UnifiedDiff`), native todo comments for `--disable-uncorrectable` (until then every cop runs in the bridge under it), Markdown (rubocop-md) autocorrect untested | unassigned | open |
| Milestone 3: port default cops, costliest first (`COPS.md`). Every core cop has a stub file `src/cops/<dept>_<cop>.blood` already registered; a port edits only that file (claim it with `Status::Porting`), never `mod.blood` or `COPS.md` (see `src/cops/mod.blood`) | porting threads | next |
| M3: native autocorrect per cop. In `-a`/`-A` runs a native cop that supports autocorrect still corrects in the bridge until its port returns `true` from `NativeCop::native_autocorrect` (verify with `RUBOCOP_NATIVE_AUTOCORRECT=Dept/Cop bench/difftest.rb --autocorrect a` and `A`). Corrections that upstream makes with `insert_before`/`insert_after` must set `Offense::corrector` (empty-range `edits` clobber or dedupe where upstream's combine). `util::alignment_corrector` has `correct_into`/`correct_range_into`/`align_end_into` for this; its users (ElseAlignment, IndentationWidth, ClosingParenthesisIndentation, AccessModifierIndentation, IndentationConsistency, ArgumentAlignment, EndAlignment, DefEndAlignment) correct natively | porting threads | open |
| M3 shared helper: Parser-compatible token stream on Prism (needed by ExtraSpacing, SpaceAroundOperators and most Layout cops) | unassigned | next, before token-based ports |
| M3: native Lint/Syntax + old-target version gate (DECISIONS.md option A) | runner thread | targets 3.3+ native (Prism); targets 2.7-3.2: native gate (`src/runner/old_syntax.blood`, `docs/old-target-syntax.md`), files it doubts and files the Parser gem rejects go to the bridge; targets 2.0-2.6 still send every file to the bridge |
| Full regression (`bench/regression.sh`; `regression.yml` runs it on demand, never on a schedule, to save Actions minutes): reruns each cop's one-time verification, because PR CI only covers sinatra. Run it before a release and after large merges. A diff means a regression outside sinatra: fix it or record it in DIVERGENCES.md before release | runner thread | added; release gate |
| Result cache, `-V` without Ruby, remote `inherit_from`, `--changed`. The cache must reproduce what `CachedData` does to offenses: replacements serialized with `to_s` (DIVERGENCES.md, Lint/UselessTimes) and byte messages (issue #181) scrubbed to U+FFFD, so a warm upstream cache prints a `# encoding: binary` message that crashes a cold run. Native runs always match upstream's cold runs until then | later | open |

## Risks

See `docs/spike-findings.md` § Risks. The ones that can move the plan:
syntax-version gating for TargetRubyVersion < 3.3 (Prism's oldest grammar is
3.3; upstream uses the Parser gem there), and flat cop cost (no small set of
hot cops; speedup comes only with near-complete native coverage).
