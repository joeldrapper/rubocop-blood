#!/usr/bin/env bash
# Cold-run wall time of upstream rubocop on each benchmark corpus repo with
# default config: parallel (as `rubocop` runs by default), empty cache dir.
#   bench/bench_cold.sh [runs]     (default 3; prints median per repo)
# NATIVE=target/release/rubocop-native times rubocop-native instead (its
# RUBOCOP_NATIVE_STATS line goes to stderr; BRIDGE_ONLY=1 for every cop
# through the bridge).
# Run on an otherwise idle machine. Corpus: bench/prepare_corpus.sh.
set -euo pipefail
CORPUS=${CORPUS:-/home/user/corpus}
RUNS=${1:-3}
HERE=$(cd "$(dirname "$0")" && pwd)
if [ -n "${NATIVE:-}" ]; then
  RUBOCOP=("$(cd "$(dirname "$NATIVE")" && pwd)/$(basename "$NATIVE")")
  export RUBOCOP_NATIVE_STATS=1
  [ "${BRIDGE_ONLY:-}" = 1 ] && export RUBOCOP_NATIVE_BRIDGE_ONLY=1
else
  RUBOCOP=(rubocop)
fi
total=0
for name in $(grep -v '^#' "$HERE/corpus.txt" | awk '$4 == "bench" {print $1}'); do
  times=()
  for _ in $(seq "$RUNS"); do
    cache=$(mktemp -d)
    s=$(date +%s.%N)
    # Exit 0 = no offenses, 1 = offenses; anything else is a failed run and
    # must not be recorded as a timing sample.
    status=0
    (cd "$CORPUS/default/$name" && "${RUBOCOP[@]}" -P --cache-root "$cache" --format quiet . >/dev/null 2>"$cache.err") || status=$?
    e=$(date +%s.%N)
    if [ "$status" -gt 1 ]; then
      echo "$name: rubocop exited $status; aborting" >&2
      cat "$cache.err" >&2
      exit 1
    fi
    [ -n "${NATIVE:-}" ] && grep -h 'bridge' "$cache.err" | sed "s/^/  $name: /" >&2
    rm -rf "$cache" "$cache.err"
    times+=("$(echo "$e - $s" | bc)")
  done
  med=$(printf '%s\n' "${times[@]}" | sort -n | sed -n "$(( (RUNS + 1) / 2 ))p")
  total=$(echo "$total + $med" | bc)
  echo "$name cold median ${med}s (runs: ${times[*]})"
done
echo "total cold (sum of medians): ${total}s"
