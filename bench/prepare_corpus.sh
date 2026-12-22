#!/usr/bin/env bash
# Clones the pinned corpus into $CORPUS (default /home/user/corpus; ONLY=name
# for a single repo) and builds
# $CORPUS/default/<name>: a copy with every .rubocop*.yml removed, so rubocop
# runs with pure default configuration ("default config" benchmark).
#
# For the repos' own configs ($CORPUS/src/<name>) it also installs the
# plugin gems they load (bench/plugins.txt; skip with SKIP_PLUGINS=1), and
# builds rubocop-rspec's own (unreleased) plugin from its checkout into
# $CORPUS/gems/rubocop-rspec, which bench/difftest.rb puts on GEM_PATH for
# that repo, as Bundler's `gemspec` would.
set -euo pipefail
CORPUS=${CORPUS:-/home/user/corpus}
HERE=$(cd "$(dirname "$0")" && pwd)
# RuboCop and its dependencies at the pinned versions, before the plugins,
# whose installation would bring in the newest ones.
ruby "$HERE/pinned_gems.rb" --install
mkdir -p "$CORPUS/src" "$CORPUS/default"
grep -v '^#' "$HERE/corpus.txt" | while read -r name repo sha role; do
  [ -z "$name" ] && continue
  # ONLY=name prepares one repo (CI).
  [ -n "${ONLY:-}" ] && [ "$name" != "$ONLY" ] && continue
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

if [ "${SKIP_PLUGINS:-}" != 1 ]; then
  grep -v '^#' "$HERE/plugins.txt" | while read -r gem version; do
    [ -z "$gem" ] && continue
    gem list -i "^$gem\$" -v "$version" >/dev/null || gem install --no-document --conservative "$gem:$version"
  done
  if [ -d "$CORPUS/src/rubocop-rspec" ] && [ ! -d "$CORPUS/gems/rubocop-rspec/gems" ]; then
    tmp=$(mktemp -d)
    (cd "$CORPUS/src/rubocop-rspec" && gem build rubocop-rspec.gemspec -o "$tmp/rubocop-rspec.gem")
    gem install --local --no-document --ignore-dependencies \
      --install-dir "$CORPUS/gems/rubocop-rspec" "$tmp/rubocop-rspec.gem"
    rm -rf "$tmp"
  fi
fi
