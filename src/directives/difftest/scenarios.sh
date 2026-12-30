#!/bin/bash
# Runs upstream once per option/config scenario (raw with
# --ignore-disable-comments, then final) and the CLI differential test
# (src/directives/difftest_cli_tests.blood) with matching knobs.
#
# H: a scratch directory with opt.txt (absolute paths of the files to check)
#    and the scenario configs s1.yml..s5.yml (see below).
#   s1.yml: AllCops: DisabledByDefault: true; Style/For, Style/NumericLiterals,
#           Style/StringLiterals enabled
#   s2.yml: like s1 with Lint/RedundantCopDisableDirective enabled instead
#           of Style/NumericLiterals
#   s3.yml: Style/DisableCopsWithinSourceCodeDirective: Enabled: true
#   s4.yml: Lint/RedundantCopDisableDirective: Exclude: ["**/e3.rb"]
#   s5.yml: Lint/RedundantCopDisableDirective: Enabled: false
# BLOOD: the `blood` to run the test with (default: the one on PATH).
H=${H:?set H to the scratch directory}
W=$(cd "$(dirname "$0")/../../.." && pwd)
FILES=$(cat "$H/opt.txt")

run() {
  name=$1; shift
  args=$1; shift
  (cd "$H" && rubocop _1.92.3_ --cache false --format json --ignore-disable-comments $args $FILES > "sc_${name}_raw.json" 2>/dev/null)
  (cd "$H" && rubocop _1.92.3_ --cache false --format json $args $FILES > "sc_${name}_final.json" 2>/dev/null)
  echo "== $name ($args) $*"
  (cd "$W" && env "$@" DIRECTIVES_CLI_RAW="$H/sc_${name}_raw.json" DIRECTIVES_CLI_FINAL="$H/sc_${name}_final.json" \
    BLOOD_NO_VERDICT_CACHE=1 "${BLOOD:-blood}" test -k 'directives cli differential' --show-output --timeout 600 2>&1 |
    grep -E "^(MISMATCH|  only|[0-9]+ files|refused|  fail|error|panic)" | cut -c1-600 | head -12)
}

run except "--force-default-config --except Style/StringLiterals,Layout" DIRECTIVES_CLI_EXCEPT=Style/StringLiterals,Layout
run except_redundant "--force-default-config --except Lint/RedundantCopDisableDirective" DIRECTIVES_CLI_EXCEPT=Lint/RedundantCopDisableDirective
run only "--force-default-config --only Style/For,Style/NumericLiterals" DIRECTIVES_CLI_ONLY=Style/For,Style/NumericLiterals
run dbd "-c $H/s1.yml" DIRECTIVES_CLI_DISABLED_BY_DEFAULT=1 DIRECTIVES_CLI_SET=Lint/Syntax=true,Style/For=true,Style/NumericLiterals=true,Style/StringLiterals=true
run dbd_redundant "-c $H/s2.yml" DIRECTIVES_CLI_DISABLED_BY_DEFAULT=1 DIRECTIVES_CLI_SET=Lint/Syntax=true,Style/For=true,Lint/RedundantCopDisableDirective=true,Style/StringLiterals=true
run prevent "-c $H/s3.yml" DIRECTIVES_CLI_SET=Style/DisableCopsWithinSourceCodeDirective=true
run excluded "-c $H/s4.yml" DIRECTIVES_CLI_EXCLUDED_FILE=e3.rb
run disabled "-c $H/s5.yml" DIRECTIVES_CLI_SET=Lint/RedundantCopDisableDirective=false
