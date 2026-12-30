#!/usr/bin/env bash
# Full regression check: reruns the deep check each cop got once, when it was
# verified, against the current build. PR CI only covers sinatra; this covers
# the whole corpus (bench/corpus.txt, own and default config, bridge and
# native modes) and the four spec suites (docs/spec-corpus.md), for offenses,
# `-a` and `-A`, plus the token stream. Release gate for milestone 4
# (PLAN.md): a release needs a clean run on the commit it ships.
#
#   bench/regression.sh            # everything (prepares what is missing)
#   SKIP_PREPARE=1 bench/regression.sh
#
# Env: CORPUS (default /home/user/corpus), NATIVE (default
# target/release/rubocop-native, built here unless SKIP_BUILD=1), OUT (diff
# details, default tmp/regression). Upstream outputs are cached in
# $CORPUS/upstream-cache, so reruns mostly time the native side. On a 4-core
# box a run takes one to two hours (most of it upstream when its cache is cold).
#
# Exit status 1 if any gating step found a diff. The Ruby 2.7 token test
# (Parser's lexer) only reports: on 2026-12-16 it differed on 4 of 18,184
# files (`"#$-1"` read as one tSTRING; escaped backslashes in a heredoc's
# tSTRING_CONTENT).
#
# .github/workflows/regression.yml runs this on demand (workflow_dispatch).
set -uo pipefail
cd "$(dirname "$0")/.."
export CORPUS=${CORPUS:-/home/user/corpus}
OUT=${OUT:-tmp/regression}
SPECS=rubocop,rubocop-performance,rubocop-rails,rubocop-rspec
NATIVE=${NATIVE:-target/release/rubocop-native}
# difftest.rb's work dirs live under TMPDIR: keep parallel runs apart.
TMPDIR=$(mktemp -d)
export TMPDIR

if [ "${SKIP_PREPARE:-}" != 1 ]; then
  bench/prepare_corpus.sh || exit 1
  for suite in ${SPECS//,/ }; do
    if [ ! -f "$CORPUS/specs/$suite.manifest.jsonl" ]; then
      bench/specs/extract.sh || exit 1
      break
    fi
  done
fi
if [ "${SKIP_BUILD:-}" != 1 ]; then
  mkdir -p target/release && blood build --release -o target/release/rubocop-native || exit 1
fi

failed=()
step() {
  local name=$1
  shift
  echo "== $name"
  "$@" || failed+=("$name")
}
step offenses ruby bench/difftest.rb --native "$NATIVE" --specs "$SPECS" --out "$OUT/offenses"
step autocorrect-a ruby bench/difftest.rb --native "$NATIVE" --specs "$SPECS" --autocorrect a --out "$OUT/a"
step autocorrect-A ruby bench/difftest.rb --native "$NATIVE" --specs "$SPECS" --autocorrect A --out "$OUT/A"
step tokens-3.4 ruby bench/tokens/difftest.rb --native "$NATIVE" --ruby 3.4 "$CORPUS"/src/*
echo "== tokens-2.7 (reported, not gating)"
ruby bench/tokens/difftest.rb --native "$NATIVE" --ruby 2.7 "$CORPUS"/src/* || echo "tokens-2.7: diffs (not gating)"

if [ ${#failed[@]} -gt 0 ]; then
  echo "FAILED: ${failed[*]} (details in $OUT)"
  exit 1
fi
echo "Full regression: no diffs."
