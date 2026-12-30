# rubocop-native

A drop-in replacement for the `rubocop` CLI, written in
[Blood](https://github.com/anomalyco/blood): same config files, same offenses,
same autocorrect output, same exit codes, much faster. Cops that
aren't native yet run in RuboCop itself through a pool of Ruby workers; a
project using only core RuboCop with default config will never start Ruby.

Status: **milestone 1 (bridge baseline)**, internal. `rubocop-native`
runs as `rubocop` 1.92.3 for inspection (no autocorrect, cache or server
yet; see `PLAN.md`), with one native cop and every other cop in the bridge.

Project state:

- [`PLAN.md`](PLAN.md): current milestone, open tasks, distance from release
- [`COPS.md`](COPS.md) / [`cops.json`](cops.json): every cop, default
  enablement, measured cost, port status (generated from each cop's file in
  `src/cops/`; CI regenerates them on `main`)
- [`DECISIONS.md`](DECISIONS.md): pinned RuboCop version, speedup target,
  architectural decisions
- [`DIVERGENCES.md`](DIVERGENCES.md): accepted differences from upstream
- [`docs/spike-findings.md`](docs/spike-findings.md): milestone 0 write-up
- [`docs/bridge-protocol.md`](docs/bridge-protocol.md): Ruby worker protocol

## Building

Install the Blood toolchain that `package.blood` pins and a C compiler. The
vendored C libraries (Prism, Oniguruma, libyaml) build with the project.

```sh
blood build --release -o target/release/rubocop-native
blood test --skip-tag integration   # unit tests
blood test --tag integration        # runs target/release/rubocop-native
```

## Usage

```sh
blood build --release -o target/release/rubocop-native
cd some/project
/path/to/target/release/rubocop-native [rubocop options] [files]
```

Environment:

- `RUBOCOP_NATIVE_BRIDGE_ONLY=1`: run every cop in the Ruby bridge (no
  native cops), for differential testing.
- `RUBOCOP_NATIVE_STATS=1`: print the bridge's share of the wall time, the
  first worker's boot time and where the bridge's time went on stderr.
- `RUBOCOP_NATIVE_WORKERS=N`: bridge workers (default: number of cores).
- `RUBOCOP_NATIVE_WORKER=path`: use this `worker.rb` instead of the
  embedded one (development).
- `RUBOCOP_NATIVE_CONFIG_HELPER=path`: the `config_helper.rb` to use. By
  default it is looked for in `ruby/` beside the executable or a directory
  above it, then above the working directory.
- `RUBOCOP_NATIVE_ISEQ_CACHE=dir`: where workers cache compiled Ruby
  (default `~/.cache/rubocop-native/iseq`, or under `$XDG_CACHE_HOME`);
  empty turns the cache off.

## Differential harness

```sh
bench/prepare_corpus.sh                     # pinned corpus + plugin gems
blood build --release -o target/release/rubocop-native
ruby bench/difftest.rb                      # every repo, src + default config, bridge + native
ruby bench/difftest.rb --repos sinatra --variants default --modes bridge
```

Upstream runs as `rubocop _1.92.3_ --format progress --format json -P`
with a fresh cache root and is cached under `$CORPUS/upstream-cache`; per
run details land in `tmp/difftest/<repo>-<variant>-<mode>/diffs.txt`.

`bench/bench_cold.sh` times upstream cold runs; with
`NATIVE=target/release/rubocop-native` (and `BRIDGE_ONLY=1`) it times
rubocop-native.

## Spike commands

```sh
blood build --release -o target/release/rubocop-native
bench/prepare_corpus.sh                     # clone the pinned corpus
(cd /home/user/corpus/default/rails && rubocop -L | sed "s|^|$PWD/|") > files.txt
export RUBOCOP_NATIVE_SPIKE=1
target/release/rubocop-native parse  --files-from files.txt
target/release/rubocop-native native --cop Style/StringLiterals --files-from files.txt
target/release/rubocop-native bridge --cop @enabled --workers 4 --files-from files.txt
ruby bench/diff_offenses.rb upstream.json native.json --root DIR
ruby bench/cop_cost.rb cost.json .          # upstream per-cop cost, run in a repo
ruby bench/cops_table.rb [COST_DIR]         # regenerate COPS.md / cops.json
ruby bench/cops_scaffold.rb [--check]       # one stub file per core cop in src/cops/
bench/bench_cold.sh                         # upstream cold wall times
```
