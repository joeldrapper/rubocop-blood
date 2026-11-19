# rubocop-native

A Rust drop-in replacement for the `rubocop` CLI: same config files, same
offenses, same autocorrect output, same exit codes, much faster. Cops that
aren't native yet run in RuboCop itself through a pool of Ruby workers; a
project using only core RuboCop with default config will never start Ruby.

Status: **milestone 0 (spike)**, internal. Nothing here is usable as a
`rubocop` replacement yet.

Project state:

- [`PLAN.md`](PLAN.md): current milestone, open tasks, distance from release
- [`COPS.md`](COPS.md) / [`cops.json`](cops.json): every cop, default
  enablement, measured cost, port status
- [`DECISIONS.md`](DECISIONS.md): pinned RuboCop version, speedup target,
  architectural decisions
- [`DIVERGENCES.md`](DIVERGENCES.md): accepted differences from upstream
- [`docs/spike-findings.md`](docs/spike-findings.md): milestone 0 write-up
- [`docs/bridge-protocol.md`](docs/bridge-protocol.md): Ruby worker protocol

## Spike commands

```sh
cargo build --release
bench/prepare_corpus.sh                     # clone the pinned corpus
(cd /home/user/corpus/default/rails && rubocop -L | sed "s|^|$PWD/|") > files.txt
target/release/rubocop-native spike parse  --files-from files.txt
target/release/rubocop-native spike native --cop Style/StringLiterals --files-from files.txt
target/release/rubocop-native spike bridge --cop @enabled --workers 4 --files-from files.txt
ruby bench/diff_offenses.rb upstream.json native.json --root DIR
ruby bench/cop_cost.rb cost.json .          # upstream per-cop cost, run in a repo
ruby bench/cops_table.rb COST_DIR           # regenerate COPS.md / cops.json
bench/bench_cold.sh                         # upstream cold wall times
```
