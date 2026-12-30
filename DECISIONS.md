# Decisions

Dated architectural decisions and why. Newest last. Anything marked
**PROPOSED** is waiting on Joel and must not be treated as settled.

## 2026-11-19: Architecture is fixed by the project brief

Prism (`ruby-prism` crate) for parsing; byte offsets internally, RuboCop's
line / character-column convention only at the reporting boundary; native
cops match Prism's AST directly (no NodePattern in Rust); a lazy pool of
long-lived Ruby workers runs every non-native cop through RuboCop's own
Commissioner; Rust owns CLI, discovery, config resolution, disable comments,
the single corrector and correction loop, formatters, exit codes, caching and
parallelism; Onigmo-compatible regex semantics for user-supplied regexes.
Changing any of this needs Joel's sign-off.

## 2026-11-19: Pin RuboCop 1.92.3 (signed off by Joel, 2026-11-19)

Target: **RuboCop 1.92.3** (rubygems, released 2026-11-17, the
latest release), with the dependency versions it resolves to here:
rubocop-ast 1.53.0, parser 3.3.14.0, prism 2.1.0, regexp_parser 2.13.4.

Why:
- It is the newest release, so the port starts on current behaviour and the
  first upgrade is as far away as possible.
- The prism gem it runs with (2.1.0) is the same Prism release as the
  `ruby-prism` 2.1.0 crate, so upstream's Prism-translation path and our
  native parser agree on syntax.
- Pin the released gem, not `joeldrapper/rubocop` master: the fork's master is
  already ahead of 1.92.3 (unreleased changelog entries, e.g. parsing gemspecs
  with Prism). Upstream behaviour is defined by what users actually run.

What "pinned" means in practice: the differential harness runs against
exactly `gem 'rubocop', '1.92.3'` and the dependency versions above
(`bench/pinned_gems.rb` checks them); every cop port reads the 1.92.3 source
(the `v1.92.3` tag of rubocop/rubocop); upgrading is a deliberate, separate
task with its own differential run, never a side effect.

## 2026-11-19: Speedup target N = 20 (signed off by Joel, 2026-11-19)

**N = 20**, measured as below: with default config, cold rubocop-native must
finish the benchmark corpus in at most 109.0 s / 20 = 5.4 s total wall on
the reference machine class (4 cores). Revisit once the 50 costliest cops are
ported and the number is measured rather than projected. See `docs/spike-findings.md` for
the evidence and projection.

## 2026-11-19: Benchmark corpus and how speed is measured

- Corpus pinned in `bench/corpus.txt`. Benchmark corpus (release gate N):
  rails, mastodon, rubocop-rspec, sinatra (7,449 files, ~860k lines).
  Differential-only (too big to benchmark every change): discourse
  (13,578 files). More real-world repos with varied configs join the
  differential corpus in milestone 1.
- "Default config" = the repo with every `.rubocop*.yml` removed
  (`bench/prepare_corpus.sh`), so only RuboCop's defaults apply. Target Ruby
  version is still inferred from each repo's own files, as upstream does.
- "Cold" = no result cache. Upstream is run the way users run it:
  `rubocop -P --cache-root <empty dir>` (parallel is the default, and
  RuboCop's parallel mode needs the cache, so `--cache false` silently runs
  single-process). rubocop-native runs with no cache.
- The gate number is the sum of per-repo median wall times over 3 runs, on
  the same machine, idle (`bench/bench_cold.sh`).
- Per-cop cost is measured in-process with `bench/cop_cost.rb` (timer around
  every Commissioner callback). It is for ordering ports, not for the gate.

## 2026-11-19: Bridge protocol v0 (spike, not frozen)

Documented in `docs/bridge-protocol.md`: newline-terminated JSON headers,
raw source bytes as a length-prefixed payload (no escaping, any encoding),
config registered once per worker and referenced by id, byte offsets into the
bytes as sent, edits as `[begin, end, replacement]`, errors as data. It may
change freely until the end of milestone 1, then changes need Joel's sign-off.

## 2026-11-19: Lint/Syntax for TargetRubyVersion below 3.3 (signed off by Joel, 2026-11-19)

Option A from `docs/old-target-syntax.md`. A native version gate on Prism's
AST decides which files are syntax errors for the target; those files, and
files Prism rejects, are inspected by a Ruby worker, so Lint/Syntax output
(and everything else upstream reports for them) is upstream's own. Zero
divergences. Ruby starts only in projects that have such files; on the corpus
at real targets that is none. The gate must flag exactly the files upstream
flags on the corpus with the target forced to every version from 2.0 to 3.2.

## 2026-11-19: rubydex crate for the native project index (signed off by Joel, 2026-11-19)

When the project index goes native (Phase B in `docs/project-index.md`,
after the first release), Rust builds it with Shopify's `rubydex` crate, the
same library the `rubydex` gem wraps, rather than our own index. The crate is
pinned to an exact version (`=0.4.4` as of this decision) and upgraded only
deliberately, like the RuboCop pin. Accepted costs: about 62 transitive
crates (including a C build of RBS) and a Rust toolchain of at least 1.99.1.
Not added before Phase B.

## 2026-11-19: Bridge protocol v1 for autocorrect (APPROVED by Joel, 2026-11-19)

Milestone 2 bumps the protocol to v1 (`docs/bridge-protocol.md`,
Autocorrect): a cop set can be registered with the run's autocorrect
options; `inspect` runs the correcting cops first and the others only when
nothing was corrected (`others: "skip"` when native cops corrected); the
response adds each offense's `st` (status), `others`, and `correctors`:
each cop's corrector as Parser's action tree in byte offsets. Inspection
without autocorrect is unchanged apart from the version number.

Why trees, not flat edits: upstream decides conflicts while merging
correctors (`Team#collate_corrections`), and the tree decides it (two
insertions at one position combine; two different replacements of one
range clobber, and the whole cop's correction is dropped). Flat edits
lose that, so Rust could not reproduce upstream's output. With trees,
`-a` and `-A` give 0 diffs on the whole corpus and spec suites.

## 2026-12-18: Shared walk as a per-file node index (Joel approved the pass, 2026-12-18)

Native cops no longer walk the Prism tree themselves. `FileContext::nodes()`
walks each file once into a `NodeIndex` (`src/cops/nodes/`): every node in
ruby-prism's visit order, with its Prism parent, the end of its subtree,
whether the visitor's enter hooks see it (`entered`), and per-kind lists in
walk order. Cops loop over the kinds they need.

Why an index rather than one walk calling every cop's callbacks (the
Commissioner shape): cops still run one at a time in team order, so each
cop's offenses, errors and corrections come out exactly as before and the
runner did not change; cops could move over one by one, each with zero
diffs. Measured on rails (4 cores, default config) before the change: a bare
walk cost about as much as a typical cop's whole run, so ~10–12 s of 25 s of
cop thread time was the same walk repeated. After converting 326 default cops
(PR 477): rails 6.9 s → 3.6 s cold, corpus total 14.0 s → 8.4 s, index build
0.08 s per rails run. Cops with scope machines or a visit order that isn't
preorder keep their own walk, some behind an exact early exit.

## 2026-12-30: The project is written in Blood, not Rust (asked for by Joel, 2026-12-30)

The whole program moved from Rust to Blood in one change. RuboCop's output is
still the fixed contract; how the program is built is not. Everywhere above,
"Rust" now reads "the native program", and `src/**/*.rs` paths are the
`.blood` files of the same name.

- **Parsing:** Prism 2.1.0's C sources are vendored and called directly.
  `src/prism/flat.c` writes the tree straight into the node index, so the
  `ruby-prism` crate and its separate walk are gone.
- **Regexps:** the same Oniguruma 6.9.10, vendored. Patterns that used Rust's
  `regex` crate run on it too (`src/regex/`).
- **YAML:** libyaml, vendored.
- **C in the project:** the five small files listed first in
  `package.blood`; everything else outside `vendor/` is Blood.
- **rubydex (decision of 2026-11-19) needs revisiting before Phase B.** It
  chose a Rust crate. From Blood the index can come from `rubydex`'s C
  interface (which needs a Rust toolchain to build) or be our own. Open until
  Phase B starts.
