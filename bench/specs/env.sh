# Source this to run upstream RuboCop (or the extraction scripts) with the
# plugin gems the spec corpus needs:  . bench/specs/env.sh
# Plugins live in $CORPUS/specs-gems, layered over the system gems.
CORPUS=${CORPUS:-/home/user/corpus}
SPECS_SYSTEM_GEMS=${SPECS_SYSTEM_GEMS:-$(env -u GEM_HOME -u GEM_PATH ruby -e 'print Gem.default_dir')}
export GEM_HOME="$CORPUS/specs-gems"
export GEM_PATH="$GEM_HOME:$SPECS_SYSTEM_GEMS"
