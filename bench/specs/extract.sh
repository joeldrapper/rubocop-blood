#!/usr/bin/env bash
# Builds the spec-suite corpus from scratch (see docs/spec-corpus.md):
#
#   $CORPUS/specs-src/<suite>    spec sources at the tags in sources.txt
#   $CORPUS/specs-gems           plugin + rspec gems from gems.txt (GEM_HOME)
#   $CORPUS/specs-work/<suite>.jsonl   raw records captured from the specs
#   $CORPUS/specs/<suite>/...    the corpus: one dir tree per suite
#   $CORPUS/specs/<suite>.{manifest.jsonl,skipped.jsonl,summary.json,validation.json}
#
# Usage: bench/specs/extract.sh [STEP...]   STEP: fetch gems capture generate validate
#        (default: all of them, in that order)
# Env:   CORPUS (default /home/user/corpus), SUITES (default: all four),
#        JOBS (parallel suites while capturing, default 2),
#        PARALLEL_PROCESSOR_COUNT (rubocop -P workers when validating, default 2)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
CORPUS=${CORPUS:-/home/user/corpus}
SUITES=${SUITES:-rubocop rubocop-performance rubocop-rails rubocop-rspec}
JOBS=${JOBS:-2}
export PARALLEL_PROCESSOR_COUNT=${PARALLEL_PROCESSOR_COUNT:-2}
SRC=$CORPUS/specs-src
WORK=$CORPUS/specs-work
OUT=$CORPUS/specs
# shellcheck source=env.sh
. "$HERE/env.sh"

steps=("$@")
[ ${#steps[@]} -eq 0 ] && steps=(fetch gems capture generate validate)

fetch() {
  mkdir -p "$SRC"
  grep -v '^#' "$HERE/sources.txt" | while read -r name repo tag sha _gem; do
    [ -z "$name" ] && continue
    case " $SUITES " in *" $name "*) ;; *) continue ;; esac
    dst="$SRC/$name"
    if [ "$(cat "$dst/.source-sha" 2>/dev/null || true)" = "$sha" ]; then
      echo "fetch: $name at $tag already present"
      continue
    fi
    tmp=$(mktemp -d "$SRC/.fetch-$name.XXXXXX")
    git clone -q --depth 1 --branch "$tag" "https://github.com/$repo" "$tmp/checkout"
    got=$(git -C "$tmp/checkout" rev-parse HEAD)
    if [ "$got" != "$sha" ]; then
      echo "fetch: $name $tag is $got, expected $sha" >&2
      exit 1
    fi
    rm -rf "${dst:?}"
    mkdir -p "$dst"
    (cd "$tmp/checkout" && tar --exclude-vcs -cf - .) | (cd "$dst" && tar -xf -)
    echo "$sha" > "$dst/.source-sha"
    rm -rf "${tmp:?}"
    echo "fetch: $name $tag ($sha)"
  done
}

gems() {
  mkdir -p "$GEM_HOME"
  grep -v '^#' "$HERE/gems.txt" | while read -r name version; do
    [ -z "$name" ] && continue
    if [ -d "$GEM_HOME/gems/$name-$version" ]; then continue; fi
    gem install --install-dir "$GEM_HOME" --ignore-dependencies --no-document "$name" -v "$version"
  done
}

capture_one() {
  local suite=$1 src="$SRC/$1"
  find "$src/spec/rubocop/cop" -name '*_spec.rb' | LC_ALL=C sort > "$WORK/$suite.files"
  # shellcheck disable=SC2046
  ruby "$HERE/capture.rb" "$suite" "$src" "$WORK/$suite.jsonl" $(cat "$WORK/$suite.files") \
    > "$WORK/$suite.capture.log" 2>&1
  tail -1 "$WORK/$suite.capture.log"
}

capture() {
  mkdir -p "$WORK"
  export -f capture_one
  export HERE SRC WORK
  printf '%s\n' $SUITES | xargs -P "$JOBS" -I{} bash -c 'capture_one {}'
}

generate() {
  mkdir -p "$OUT"
  for suite in $SUITES; do
    ruby "$HERE/generate.rb" "$suite" "$WORK/$suite.jsonl" "$OUT" 2> "$WORK/$suite.generate.log"
  done
}

validate() {
  for suite in $SUITES; do
    ruby "$HERE/validate.rb" "$suite" "$OUT"
  done
}

for step in "${steps[@]}"; do
  case $step in
    fetch|gems|capture|generate|validate) echo "== $step"; $step ;;
    *) echo "unknown step: $step" >&2; exit 2 ;;
  esac
done
