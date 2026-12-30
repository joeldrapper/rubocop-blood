# Milestone 0: spike findings

> Written about the original Rust spike, and kept as a record.

2026-11-19. Upstream: RuboCop 1.92.3 (proposed pin). Machine: 4-core cloud
container, 15 GB RAM, Ruby 3.3.6 (no YJIT), Rust 1.97, `ruby-prism` 2.1.0.

## Summary

- **The architecture holds up.** On the corpus, Prism parses everything upstream parses
  except one construct (top-level `yield` in `.builder`/`.rabl` templates),
  a native cop can match upstream exactly on Prism's AST, and a bridge worker
  running RuboCop's Commissioner reproduces upstream offenses exactly for
  every default cop that lives inside the Commissioner.
- **Native is roughly two orders of magnitude faster per unit of work.**
  Prism parses the whole benchmark corpus (7,449 files, 28.5 MB) in 0.35-0.46 s
  on one thread; upstream spends ~59 s parsing it. Native
  `Style/StringLiterals` takes 0.18 s on the corpus against upstream's 13.3 s
  inside the same cop (~75×), with zero diffs.
- **Upstream's cost is flat across cops.** No small set of hot cops dominates:
  the top 10 default cops are 27% of cop time, the top 100 are 84%. Speedup
  therefore arrives only as coverage approaches 100%, which matches the release
  gate's requirement that every default cop be native.
- **The bridge is cheap per file but slow to start.** Per-file round-trip
  overhead is under 1% of worker time; a worker needs ~1.1 s from spawn to its
  first result with all 394 default cops. All default cops through 4 workers
  run rails in 64 s against upstream's 69 s cold, so the milestone 1 baseline
  is already at parity.
- **N = 20** (proposed here, signed off by Joel 2026-11-19; projection 30-70×). See the end of this page.

## Benchmark corpus

`bench/corpus.txt` pins the repos and SHAs. "Default config" copies have every
`.rubocop*.yml` removed. Target Ruby versions upstream infers for them:
rails 3.3, mastodon 4.0, discourse 4.0, sinatra 2.7, rubocop-rspec 2.7.

| Repo | Role | Target files (`rubocop -L`) |
|---|---|---:|
| rails | bench | 3,597 |
| mastodon | bench | 3,391 |
| rubocop-rspec | bench | 299 |
| sinatra | bench | 162 |
| discourse | differential only | 13,578 |

## Upstream cold wall time

`bench/bench_cold.sh`: `rubocop -P --cache-root <empty>`, median of 3, idle
machine.

| Repo | Cold wall |
|---|---:|
| rails | 68.7 s |
| mastodon | 30.2 s |
| rubocop-rspec | 5.1 s |
| sinatra | 5.1 s |
| **Total** | **109.0 s** |

Warm (cache populated) rails: 10.6 s. Note `--cache false` silently disables
`-P`, so "no cache" upstream means single-process; the fair cold baseline is
parallel with an empty cache, which is how users experience a first run.

## Where upstream spends its time

`bench/cop_cost.rb` times every Commissioner callback, in one process, over the
benchmark corpus with default config. Absolute numbers include timer overhead
and were taken with 4 runs in parallel, so use shares. Full per-cop table:
`COPS.md` / `cops.json`.

| Component | Time | Share of per-file time |
|---|---:|---:|
| Parse (Parser gem or Prism translation, plus rubocop-ast) | 59.3 s | 11.0% |
| Cops' callbacks (394 default cops) | 377.1 s | 70.1% |
| VariableForce | 11.3 s | 2.1% |
| Everything else (cop setup per file, offense handling, disable comments, formatter) | ~90 s | ~16.8% |
| **Per-file total** | 538.0 s | |

Cop cost is flat:

| Top N default cops by cost | Share of default-cop time |
|---:|---:|
| 10 | 27.3% |
| 25 | 46.1% |
| 50 | 65.4% |
| 100 | 84.3% |
| 200 | 96.6% |
| 300 | 99.7% |

By department: Layout (81 cops) 174 s, Style (172) 102 s, Lint (101) 60 s,
Metrics (9) 26 s, Naming (16) 15 s. Layout is 46% of cop time with 21% of the
cops (token- and line-walking cops are expensive in Ruby), so milestone 3
should start there. The costliest single cops: Layout/LineLength 2.7%,
Style/StringLiterals 2.5%, Layout/ExtraSpacing 2.2%, Layout/EmptyLines 2.2%,
Layout/IndentationWidth 1.8%.

## Native side

- **Parsing:** 7,449 files in 0.35-0.46 s, one thread (16-21k files/s). Four
  files fail to parse: top-level `yield` in two sinatra and two rails
  template fixtures, which the Parser gem (target 2.7) accepts and Prism
  rejects.
- **Style/StringLiterals** (`src/cops/style_string_literals.rs`, ~680 lines
  including 18 unit tests, written directly on `ruby_prism::Visit`):
  - zero diffs against upstream on rails, mastodon, discourse, sinatra and
    rubocop-rspec with default config (~447k offenses), and on most repos
    with `EnforcedStyle: double_quotes`, `ConsistentQuotesInMultiline: true`
    and both. That covers both upstream parser paths: the Parser gem
    (targets below 3.3) and Prism's translation layer (3.3 and up).
  - autocorrect: byte-identical trees against upstream `-a` on sinatra,
    mastodon and rails subsets.
  - cost on the benchmark corpus: parse 0.39 s, cop 0.18 s, single thread.
  - Mapping Parser's AST onto Prism's was the bulk of the work: Parser splits
    multi-line literals into a `dstr` of per-line `str` children (with
    different rules for `'` and `"` and for backslash continuations), flattens
    adjacent literals, and defines "inside interpolation" by ancestor shape.
    Each was reproduced with a small amount of Rust; no NodePattern-like
    machinery was needed. Expect this to be the main cost of every port.
  - Four upstream quirks reproduced (not fixed); they will be logged in
    `DIVERGENCES.md` under "Upstream bugs reproduced" once the cop is verified.
- **JSON output is the native bottleneck:** building `serde_json::Value`s
  costs ~1.1 s for 115k offenses, six times the cop. Formatters must be
  streaming writers (milestone 1).

## Bridge

Details: `docs/bridge-protocol.md`. Measured by the bridge spike on an idle
machine, apart from intermittent cargo builds.

| Measurement | Result |
|---|---|
| Worker boot, spawn to ready (n=12) | median 522 ms (`require 'rubocop'` ~460 ms) |
| Register all 394 default cops | ~460 ms (one-off per worker) |
| First inspect warm-up | ~180 ms (Prism translation load) |
| Time to first result, all default cops | median 1.14 s |
| Echo round trip | median 47 µs, p99 213 µs |
| Per-file overhead with all cops (round trip minus in-worker time) | median 189-399 µs, <1% of worker time |
| Framing, 1 MB source | 1.05 ms binary vs 5.6 ms JSON-escaped (binary chosen) |
| rails, all default cops, 1 worker | 265 s (parse 30 s, cops 228 s) |
| rails, all default cops, 4 workers | 64.4 s (upstream cold 68.7 s) |
| mastodon, all default cops, 4 workers | 24.8 s (upstream cold 30.2 s) |

Correctness: Style/StringLiterals through the bridge has zero diffs on rails
and mastodon. All default cops through the bridge match upstream on rails
(178,357 of 178,360) and mastodon, except `Lint/RedundantCopDisableDirective`,
which upstream runs as a pass after all other cops. That pass belongs to Rust
in the fixed architecture. Byte offsets and edits round-trip correctly for
CRLF, multi-byte UTF-8, BOM, ISO-8859-1, Shift_JIS and `# encoding: binary`
sources (`ruby/test_offsets.rb`).

## Risks

1. **Syntax for TargetRubyVersion below 3.3.** Prism's oldest grammar is 3.3.
   Upstream uses the Parser gem for older targets, and with no version file
   the default target is 2.7, so this is the common case for small projects.
   Consequences: (a) Prism rejects some code Parser accepts (top-level
   `yield` in templates: 4 corpus files); (b) Prism accepts newer syntax that
   upstream reports as `Lint/Syntax` for an old target; (c) `Lint/Syntax`
   messages come from the Parser gem's diagnostics, which Prism can't
   reproduce word for word. Options for milestone 1, needing Joel's call:
   version-gate known constructs in Rust and accept message divergences for
   `Lint/Syntax`, or hand files Prism can't parse to the bridge (which breaks
   "no Ruby with default config" whenever a project has a syntax error).
   Every case will be measured on the corpus before proposing one.
2. **Flat cop cost.** No early win from porting a few cops; with a single
   bridged cop enabled every file is parsed again in Ruby (~11-12% of
   upstream's CPU) plus that cop's cost. Projects with plugins will see a
   modest speedup until plugin cops are ported (milestone 5). The bridge's
   share of run time will be reported, as the brief asks.
3. **Behaviour outside the Commissioner** that Rust must own:
   `Lint/RedundantCopDisableDirective` (a second pass over all offenses),
   `rubocop:enable` opting a config-disabled cop in for one file
   (`cop_opted_in?`), per-file relevance (Include/Exclude, target Ruby/Rails
   version), the autocorrect partition and loop, and
   `autocorrect_incompatible_with`.
4. **Bridge start-up** (~1.1 s to first result) dominates small runs that
   need Ruby. Mitigations: pre-warm before `hello`, an iseq cache, and the
   milestone 5 server mode. Cheap Ruby flags didn't help, and
   `--disable-gems` doesn't work because RuboCop requires Bundler.
5. **Encodings and line endings.** The spike's `LineIndex` counted the `\r`
   of CRLF (fixed in this branch) and counts UTF-8 characters in non-UTF-8
   files. Upstream converts every CRLF in a file to LF on its first
   correction, and writes non-UTF-8 files back as UTF-8, so the corrector
   must reproduce that rather than splice byte edits. Milestone 1/2 work.
6. **Cop instances aren't reusable across files** upstream (no core cop
   declares `support_multiple_source?`), so workers build cops per file.
   Measured as cheap next to the cops' own work.
7. **Bridge robustness:** no per-request timeout yet (a hung cop hangs its
   worker); one config per directory in the spike's `dump_config.rb`
   (nested `.rubocop.yml` comes with Rust config resolution); plugins
   untested (the corpus has none).

## Proposed speedup target N

Proposal: **N = 20**: with default config, cold rubocop-native must finish the
benchmark corpus in at most 109.0 s / 20 = **5.4 s** total wall on this
machine class.

Projection for a fully native default config:

- Parse: ~0.4 s on one thread (measured).
- Cops: upstream's default cops cost ~280-380 s of single-thread time on the
  corpus (the high figure includes timer overhead and contention). The one
  measured port ran ~75× faster than its Ruby counterpart. At 75× that is
  ~4-5 s; at a pessimistic 25× (more complex cops, shared helpers less tuned)
  it is ~11-15 s.
- Disable comments, offense handling, formatting: ~1 s once formatters stream.
- Spread over 4 cores: about **1.5-4 s wall**, i.e. **30-70×** faster than
  upstream's 109 s.

Why 20 and not the projection: a gate should be met with margin by the
pessimistic case, not hoped for by the optimistic one. 20× leaves room for
cops that port slower than StringLiterals, for parallel inefficiency on the
two small repos (whose upstream time is mostly Ruby boot, so they will show
far more than 20×), and for correctness fixes that cost speed. It can be
raised once milestone 3 has ported the 50 costliest cops and the measurement
is real rather than projected. Alternatives: 10× (very safe, undersells the
project), 40× (achievable only if most ports are as tight as the spike's).
