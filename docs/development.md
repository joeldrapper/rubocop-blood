# Developing rubocop-blood

- [`PLAN.md`](../PLAN.md): milestones and open tasks
- [`COPS.md`](../COPS.md) / [`cops.json`](../cops.json): every cop, default
  enablement, measured cost, port status (generated from each cop's file in
  `src/cops/`; CI regenerates them on `main`)
- [`DECISIONS.md`](../DECISIONS.md): pinned RuboCop version, speedup target,
  architectural decisions
- [`DIVERGENCES.md`](../DIVERGENCES.md): accepted differences from RuboCop
- [`blood-style.md`](blood-style.md): how the code is written
- [`bridge-protocol.md`](bridge-protocol.md): how the program talks to its Ruby workers
- [`spike-findings.md`](spike-findings.md): milestone 0 write-up

## Building

Install the Blood toolchain that `package.blood` pins and a C compiler. The
vendored C libraries (Prism, Oniguruma, libyaml) build with the project.

```sh
blood build --release -o target/release/rubocop-blood
blood test --skip-tag integration   # unit tests
blood test --tag integration        # runs target/release/rubocop-blood
```

## Environment

- `RUBOCOP_BLOOD_BRIDGE_ONLY=1`: run every cop in the Ruby bridge (no
  native cops), for differential testing.
- `RUBOCOP_BLOOD_STATS=1`: print the bridge's share of the wall time, the
  first worker's boot time and where the bridge's time went on stderr.
- `RUBOCOP_BLOOD_WORKERS=N`: bridge workers (default: number of cores).
- `RUBOCOP_BLOOD_FORK=0` starts independent Ruby workers. By default
  rubocop-blood forks them from the configuration helper after discovery
  when it can, so RuboCop and the project's extensions load once. Use
  `RUBOCOP_BLOOD_STATS=1` to see how many workers forked. The bridge
  breakdown sums times across workers, so it can exceed wall time.
- `RUBOCOP_BLOOD_WORKER=path`: use this `worker.rb` instead of the
  embedded one (development).
- `RUBOCOP_BLOOD_CONFIG_HELPER=path`: the `config_helper.rb` to use. By
  default it is looked for in `ruby/` beside the executable or a directory
  above it, then above the working directory.
- `RUBOCOP_BLOOD_ISEQ_CACHE=dir`: where workers cache compiled Ruby
  (default `~/.cache/rubocop-blood/iseq`, or under `$XDG_CACHE_HOME`);
  empty turns the cache off.

## Differential harness

```sh
bench/prepare_corpus.sh                     # pinned corpus + plugin gems
blood build --release -o target/release/rubocop-blood
ruby bench/difftest.rb                      # every repo, src + default config, bridge + native
ruby bench/difftest.rb --repos sinatra --variants default --modes bridge
```

Upstream runs as `rubocop _1.92.3_ --format progress --format json -P`
with a fresh cache root and is cached under `$CORPUS/upstream-cache`; per
run details land in `tmp/difftest/<repo>-<variant>-<mode>/diffs.txt`.

`bench/bench_cold.sh` times upstream cold runs; with
`NATIVE=target/release/rubocop-blood` (and `BRIDGE_ONLY=1`) it times
rubocop-blood.

## Other tools

```sh
ruby bench/diff_offenses.rb upstream.json native.json --root DIR
ruby bench/cop_cost.rb cost.json .          # upstream per-cop cost, run in a repo
ruby bench/cops_table.rb [COST_DIR]         # regenerate COPS.md / cops.json
ruby bench/cops_scaffold.rb [--check]       # one stub file per core cop in src/cops/
bench/bench_cold.sh                         # upstream cold wall times
```

## Releasing the gem

The version is in `lib/rubocop/blood/version.rb`: RuboCop's, and a number for
the releases that reproduce it. There is a gem for each platform, with the
compiled program in it:

```sh
ruby script/build_gem.rb arm64-darwin   # into pkg/
```

Pushing a tag `v1.92.3.1` runs `.github/workflows/release.yml`, which builds and
tries all of them and publishes them with RubyGems' trusted publishing.
