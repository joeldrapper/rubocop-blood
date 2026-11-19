#!/usr/bin/env bash
# Cold-run wall time of upstream rubocop on each benchmark corpus repo with
# default config: parallel (as `rubocop` runs by default), empty cache dir.
#   bench/bench_cold.sh [runs]     (default 3; prints median per repo)
# Run on an otherwise idle machine. Corpus: bench/prepare_corpus.sh.
set -euo pipefail
CORPUS=${CORPUS:-/home/user/corpus}
RUNS=${1:-3}
HERE=$(cd "$(dirname "$0")" && pwd)
total=0
for name in $(grep -v '^#' "$HERE/corpus.txt" | awk '$4 == "bench" {print $1}'); do
  times=()
  for _ in $(seq "$RUNS"); do
    cache=$(mktemp -d)
    s=$(date +%s.%N)
    (cd "$CORPUS/default/$name" && rubocop -P --cache-root "$cache" --format quiet . >/dev/null 2>&1) || true
    e=$(date +%s.%N)
    rm -rf "$cache"
    times+=("$(echo "$e - $s" | bc)")
  done
  med=$(printf '%s\n' "${times[@]}" | sort -n | sed -n "$(( (RUNS + 1) / 2 ))p")
  total=$(echo "$total + $med" | bc)
  echo "$name cold median ${med}s (runs: ${times[*]})"
done
echo "total cold (sum of medians): ${total}s"
