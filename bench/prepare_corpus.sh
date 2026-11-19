#!/usr/bin/env bash
# Clones the pinned corpus into $CORPUS (default /home/user/corpus) and builds
# $CORPUS/default/<name>: a copy with every .rubocop*.yml removed, so rubocop
# runs with pure default configuration ("default config" benchmark).
set -euo pipefail
CORPUS=${CORPUS:-/home/user/corpus}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$CORPUS/src" "$CORPUS/default"
grep -v '^#' "$HERE/corpus.txt" | while read -r name repo sha role; do
  [ -z "$name" ] && continue
  dst="$CORPUS/src/$name"
  if [ ! -d "$dst/.git" ]; then
    git init -q "$dst"
    git -C "$dst" remote add origin "https://github.com/$repo"
  fi
  if [ "$(git -C "$dst" rev-parse HEAD 2>/dev/null || true)" != "$sha" ]; then
    git -C "$dst" fetch -q --depth 1 origin "$sha"
    git -C "$dst" checkout -q --detach FETCH_HEAD
  fi
  rm -rf "$CORPUS/default/$name"
  mkdir -p "$CORPUS/default/$name"
  (cd "$dst" && tar --exclude=.git -cf - .) | (cd "$CORPUS/default/$name" && tar -xf -)
  find "$CORPUS/default/$name" -name '.rubocop*.yml' -delete
done
