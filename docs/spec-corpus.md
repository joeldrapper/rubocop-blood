# Spec corpus

Inputs extracted from the cop specs of RuboCop and its plugins, laid out as
directories that `rubocop` runs like any repository. Every spec example
becomes a Ruby file plus the config the example runs under, so a directory
run of upstream RuboCop reproduces what the spec exercises, with the cop's
configuration options exercised. The differential harness treats each suite
as one more repo variant; milestone 3 ports can run a single cop's directory.

Upstream truth is RuboCop 1.92.3. Specs are pinned in
[`bench/specs/sources.txt`](../bench/specs/sources.txt):

| suite | tag | commit |
|---|---|---|
| rubocop | v1.92.3 | c7dbe736e21d191d439eed1d734b5a15adeac190 |
| rubocop-performance | v1.27.0 | c07064ddee3fbac9e18f0e22727813cab6522043 |
| rubocop-rails | v2.38.0 | 9b253872cc696d5ca96b7cdc43a95771af8dbc52 |
| rubocop-rspec | v3.10.2 | 2488441eb70a9dd40843492d4ce76d491ee98a8f |

The plugin versions are the latest releases on rubygems.org as of 2026-11-19;
all three accept rubocop 1.92.3. Each tag's `lib/` is byte-identical to the
released gem's `lib/`.

## Building it

```sh
bench/specs/extract.sh                 # fetch gems capture generate validate
bench/specs/extract.sh generate validate   # any subset of steps, in order
SUITES=rubocop-rails bench/specs/extract.sh capture generate
```

| step | what it does | time (4 shared cores) |
|---|---|---|
| `fetch` | shallow-clones each tag into `$CORPUS/specs-src/<suite>` (no `.git`), checks the commit | ~1 min |
| `gems` | installs the plugins, their runtime dependencies and rspec at the exact versions in `bench/specs/gems.txt` into `$CORPUS/specs-gems` | ~30 s |
| `capture` | runs each suite's cop specs and records every assertion to `$CORPUS/specs-work/<suite>.jsonl` (`JOBS=2` suites at a time) | ~6 min |
| `generate` | rebuilds `$CORPUS/specs/<suite>/` from scratch from those records | ~1 min |
| `validate` | runs upstream over each suite and marks every example as match or mismatch | ~3.5 min |

`$CORPUS` defaults to `/home/user/corpus`. `generate` is deterministic: the same
records produce byte-identical trees and manifests. The corpus is not committed.

The plugins are not in the system gem directory. Anything that runs upstream
on the corpus needs them on the gem path: `. bench/specs/env.sh` sets
`GEM_HOME=$CORPUS/specs-gems` and `GEM_PATH=$GEM_HOME:<system gems>`.

### How extraction works

`capture.rb` does not scrape spec files. It runs each spec file under real
rspec-core (3.13), with the suite's own `spec_helper` (RuboCop core gets
`bench/specs/rubocop_spec_helper.rb`, a copy of its helper without webmock,
pry and the MCP helper), so `let(:cop_config)`, `let(:config)`,
`let(:other_cops)`, `:ruby27`-style metadata, context overrides, shared
examples and interpolated heredocs are evaluated as RSpec evaluates them.
`expect_offense`, `expect_no_offenses`, `expect_correction`,
`expect_no_corrections` (and rubocop-rspec's `expect_global_offense`) are
wrapped, not replaced:

- the source is the plain source from RuboCop's own
  `ExpectOffense::AnnotatedSource` after `format_offense` (`%{}`, `^{}`, `_{}`
  replacements, `chomp:`), and each annotation becomes
  `{line, column, length, message}` (`[...]` abbreviations kept as prefixes);
- the cop under test, its config, the target Ruby version and parser engine
  come from the cop object and `ProcessedSource` of the actual investigation;
- the original helper still runs, so each record also carries the in-process
  offenses and whether the assertion held. A failed assertion is recorded and
  swallowed so later calls in the same example are still captured;
- RSpec mocks in effect (`allow(...)`, `stub_const`) are listed, except the
  config's own `gem_versions_in_target` stub, which the corpus reproduces
  with a `Gemfile.lock`;
- every `Config#for_cop` lookup during the investigation is noted, to see
  which other cops the cop under test consults and whether they were enabled.

Bare `inspect_source` / `autocorrect_source` calls and `expect_correction(...,
source:)` have no annotations; when their example passed, the in-process
offenses become the expectation (flag `expected_from_inprocess`).

### How a spec config becomes a `.rubocop.yml`

```yaml
plugins: [rubocop-rails]          # plugin suites only
AllCops:
  DisabledByDefault: true
  SuggestExtensions: false
  TargetRubyVersion: 2.7          # the version the spec parsed with
  ParserEngine: parser_prism      # only when the spec used Prism (Ruby >= 3.4)
Rails/Foo:
  Enabled: true
  <every key whose value differs from the default>
Layout/LineLength:                # another cop the spec configured or consulted
  Enabled: true
  Exclude: ['**/*']               # it was enabled in the spec, but must not report
  Max: 80
  AllowURI: ~                     # absent from the spec's config: unset
```

- Only the cop under test reports. Other cops appear only as data for it. In a
  spec config, a cop that is not mentioned counts as enabled (no
  `DisabledByDefault`). So a cop that was consulted and enabled is written
  `Enabled: true` with `Exclude: ['**/*']`. One that is configured but disabled
  is written `Enabled: false`.
- Keys that the spec's config lacks are written as `~`. RuboCop unsets a
  key with a nil value when it merges with the defaults, so the cop reads nil,
  as it did in the spec. The exception is `Enforced*`/`Supported*` keys, which
  fail validation when nil: they keep their defaults (flags `custom_config`,
  `other_cop_defaults`). If a config with `~` keys fails to load or to build a
  team, the generator falls back to defaults (flag `unset_defaults_rejected`).
- Symbols in spec configs become strings (`symbols_stringified`), as a user
  would write them.
- A `Gemfile.lock` next to the config lists the gem versions that the spec's
  config stub returned (`railties` = `rails_version` or the default Rails
  version, plus any `let(:gem_versions)`).
- A spec that names a file (`expect_offense(src, 'app/models/user.rb')`)
  keeps that path. An example without a file gets `NNNN.rb`, or a name
  synthesized from the cop's `Include` (`NNNN_spec.rb`, `db/migrate/NNNN.rb`,
  `Gemfile`, …) so the cop applies to it. In the spec, a file-less example
  skips Include/Exclude entirely.
- Every config is loaded with `ConfigLoader` and mobilized into a `Team`
  before it is kept. An invalid config would abort the whole directory run,
  so its examples are skipped (`invalid_config`).

## Layout

```
$CORPUS/specs/
  <suite>/                          a suite root: run rubocop here
    .rubocop.yml                    DisabledByDefault only (discovery, silences notices)
    <department>/<cop>/             e.g. style/string_literals, rspec/be_nil
      .rubocop.yml  Gemfile.lock    when the cop has a single config group
      NNNN.rb …                     one file per example
      gNN/.rubocop.yml  gNN/NNNN.rb one directory per config group, largest first
      gNN/NNNN/<own path>           an example whose own file name collides
                                    (with its own .rubocop.yml if paths must stay
                                    relative to it)
  <suite>.manifest.jsonl            one line per corpus file (below)
  <suite>.skipped.jsonl             records not in the corpus, with reason
  <suite>.summary.json              counts, skip reasons, flag counts
  <suite>.validation.json           match rates, mismatch reasons, per-flag and per-cop
  <suite>.upstream.json/.stderr     the validation run's raw output
```

`NNNN` numbers a cop's examples in spec order (spec file, then example id,
then call order within the example). Examples that share a config share a
group directory. Exact duplicates (same config, file name, source,
expectation and correction, mostly from shared examples) are kept once
(`duplicates` on the manifest line).

A manifest line:

```json
{"path": "style/string_literals/g02/0042.rb", "cop": "Style/StringLiterals",
 "config_dir": "style/string_literals/g02", "kind": "offense",
 "expected": [{"line": 1, "column": 4, "length": 5, "message": "Prefer ...", "abbrev": false}],
 "correction": "s = 'abc'\n", "no_corrections": false,
 "spec": "spec/rubocop/cop/style/string_literals_spec.rb",
 "example_id": "spec/rubocop/cop/style/string_literals_spec.rb[1:2:3]",
 "call_site": "spec/rubocop/cop/style/string_literals_spec.rb:31",
 "description": "...", "inprocess": "pass", "inprocess_offenses": [...],
 "stubs": ["File#exist?"], "duplicates": 0, "flags": ["stubs"],
 "status": "match", "mismatch": {...}}
```

`kind` is `offense`, `no_offenses`, `global_offense`, `inspect_source`,
`autocorrect_source` or `correction_source`. `column` is 0-based, `length`
is the caret count: the offense's length on single-line offenses, the rest of
the first line otherwise, 0 for `^{}`. `correction` is the spec's expected
autocorrected source (null when none is asserted). It is recorded for a
later autocorrect comparison; validation does not check it yet.

## Counts

Generated 2026-11-19. "Records" are captured helper calls; "examples" are
corpus files after duplicates are merged.

| suite | cops covered / registered | records | examples | expect_offense | expect_no_offenses | from in-process | with correction | config dirs |
|---|---|---|---|---|---|---|---|---|
| rubocop | 611 / 613 | 32,338 | 31,234 | 16,710 | 14,272 | 252 | 13,479 | 2,246 |
| rubocop-performance | 52 / 52 | 9,270 | 9,213 | 1,202 | 2,988 | 5,023 | 3,533 | 88 |
| rubocop-rails | 138 / 138 | 4,870 | 4,735 | 2,384 | 2,193 | 158 | 1,712 | 363 |
| rubocop-rspec | 115 / 115 | 2,770 | 1,821 | 974 | 820 (+3 global) | 24 | 526 | 215 |

The core cops not covered are `Lint/Syntax` and `Bundler/GemFilename`, whose
spec calls `_investigate` directly with a stubbed buffer name.

Skipped records, by reason:

| reason | rubocop | perf | rails | rspec |
|---|---|---|---|---|
| `internal_affairs_cop`: development-only cops, loaded only with `require: rubocop/cop/internal_affairs` | 484 | | | |
| `smoke_test`: rubocop-rspec's "does not crash" runs over its smoke-test files, which assert nothing | | | | 928 |
| `invalid_config`: config the spec builds but RuboCop rejects: stub cops from `stub_cop_class`, invalid styles for other cops, `AutoCorrect: false` where the plugin wants a string | 26 | 28 | 10 | 10 |
| `inprocess_error`: the helper raised (e.g. `Use expect_no_offenses`, a parse error the spec expects) | 17 | | | 3 |
| `inprocess_assertion_failed`: the assertion fails in process; these specs wrap it in `expect { }.to raise_error` | 4 | | | 2 |
| `pending_example`: `pending` examples (expected to fail) | 3 | | 3 | 1 |
| `not_discoverable`: a file name a directory run does not pick up (no Ruby extension or name) | 4 | | | 2 |
| `unserializable_config`: a config value that YAML cannot hold (invalid UTF-8) | 1 | | | |

Specs that never call the helpers (custom matchers on `cop.offenses`,
`_investigate` called directly, non-cop specs under `spec/rubocop/cop/` such
as team/registry/corrector) produce no records and are not counted.

## Validation

`bench/specs/validate.rb` runs `rubocop _1.92.3_ --format json --parallel`
(with a throwaway `--cache-root`, since `--parallel` is ignored with
`--cache false`; `PARALLEL_PROCESSOR_COUNT=2`) from each suite root. For every
manifest entry, it compares the offenses that the cop under test reports
against the spec's annotations: count, line, column, caret length and message.
An offense from any other cop counts against the entry too. The result is
written back into the manifest as `status` and `mismatch`.

| suite | examples | match | match, unflagged examples | cops with every example matching |
|---|---|---|---|---|
| rubocop | 31,234 | 30,828 (98.70%) | 99.84% | 597 / 611 |
| rubocop-performance | 9,213 | 9,213 (100%) | 100% | 52 / 52 |
| rubocop-rails | 4,735 | 4,716 (99.60%) | 100% | 135 / 138 |
| rubocop-rspec | 1,821 | 1,819 (99.89%) | 100% | 114 / 115 |
| total | 47,003 | 46,576 (99.09%) | | 898 / 916 |

Upstream run time from the suite root with 2 workers: rubocop ~115 s,
performance ~12 s, rails ~17 s, rspec ~11 s.

The causes of the 427 mismatches, all expected:

- **Cross-file state (Lint/DuplicateMethods, 297).** The cop remembers
  definitions across the files of a run. In the spec, each example gets a
  fresh cop (or two files share one, as in `first.rb`/`second.rb`). In the
  corpus, every file in the suite feeds the same state, so a `def foo` in one
  example clashes with another's. Flags `cross_file_cop`, `multi_file_example`.
- **Directive cops (Lint/RedundantCopDisableDirective,
  Lint/RedundantCopEnableDirective, ~50).** What they
  report depends on which other cops run and what those cops report. Under
  `DisabledByDefault` the cops named in the directives do not run. The
  `RedundantCopDisableDirective` spec also injects offenses directly.
- **Hash parameters merged with defaults (Naming/InclusiveLanguage,
  Style/PercentLiteralDelimiters, Style/InverseMethods,
  Style/InvertibleUnlessCondition, ~30).** RuboCop deep-merges hash-valued
  parameters such as `FlaggedTerms` and `PreferredDelimiters` into the
  defaults. A spec that replaces the whole hash cannot be written as a config
  file. Flag `hash_param_merged`.
- **Other cops' style keys (Layout/RescueEnsureAlignment, Style/RescueModifier,
  ~11).** The spec's other cop had no `EnforcedStyle*` key. In the corpus it
  must keep its default (flag `other_cop_defaults`).
- **Stubs (rubocop-rails schema/migration specs that stub
  `SchemaLoader#db_schema_path`, `File#exist?`; RSpec/SpecFilePathFormat's
  ActiveSupport and `File.expand_path` stubs, ~21).** Flag `stubs`.
- **Spec-harness-only setup (Lint/ScriptPermission on a Tempfile with chmod,
  `cop_options` such as `--except`, ~5).** Flags `io_file`, `cop_options`,
  `cwd_changed`.
- **In-process Team vs. Runner (Style/CombinableDefined 8,
  Style/HashLookupMethod 3, Style/DirectiveScope 1).** These are unflagged.
  Overlapping offenses that the spec's single-cop Team keeps and a full
  `rubocop` run reports differently. They need a closer look when these cops
  are ported.

Mismatches are marks, not removals. The files stay in the corpus, because
for the upstream-vs-native comparison any input is valid.

## Consuming it from the harness

Each suite root is one more repo variant. Run upstream and native in it with
the same arguments and compare the JSON:

```sh
. bench/specs/env.sh                         # plugins on GEM_PATH
cd $CORPUS/specs/rubocop-rails
rubocop _1.92.3_ --format json --parallel --cache-root /tmp/rc-cache > upstream.json
rubocop-native   --format json            > native.json
ruby bench/diff_offenses.rb upstream.json native.json --root .
```

- Run from the suite root with no path arguments, or with paths below it
  (`rubocop style/string_literals` for one cop). Discovery and the root
  `.rubocop.yml` assume the suite root is the working directory.
- Every directory has its own `.rubocop.yml`. Config resolution therefore
  covers nested configs, `plugins:`, `DisabledByDefault`, `~` unsetting,
  `Exclude: ['**/*']` on enabled cops, per-directory `TargetRubyVersion`
  (2.0–4.1) and `ParserEngine: parser_prism`, and `Gemfile.lock` gem
  versions. The suite exercises the native config loader as much as the cops.
- The rubocop suite has about 2,200 config files. Config loading is a real
  share of its upstream time, which is worth knowing when benchmarking on it.
- To skip examples where upstream disagrees with the spec, read
  `<suite>.manifest.jsonl` and drop or flag entries with
  `"status": "mismatch"`. The upstream-vs-native comparison needs no
  filtering.
- `expected` (the spec's annotations) and `correction` (the spec's expected
  autocorrect output) let a port be checked against the spec itself as well
  as against upstream. `correction` is ready for an `-a` comparison.

## For milestone 3 ports

- `<suite>/<department>/<cop>/` holds all of one cop's examples and the
  configs that exercise its options. Run upstream and native there and diff.
  The `gNN` directories show which option sets the specs test.
- Cop behavior that depends on other cops' configs or enablement is real:
  `config.for_cop('Layout/LineLength')`, `cop_enabled?('Lint/SafeNavigationChain')`
  and similar lookups are exercised through the `Enabled: true` +
  `Exclude: ['**/*']` entries and the `~` unset keys. A native config lookup
  has to reproduce them, including nil for an unset key.
- Lint/DuplicateMethods keeps state across files. Its corpus results depend on
  every file in the run, so compare it on the whole suite, not one file at a
  time.
- Messages containing Tempfile names (Lint/ScriptPermission) differ between
  capture runs. Everything else in the records is deterministic.
