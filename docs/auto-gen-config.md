# `--auto-gen-config`

A specification for the native version. Not built yet: the options parse, and
the run stops with "not supported yet" (`src/runner/mod.blood`). Upstream's
code is `cli/command/auto_generate_config.rb`,
`formatter/disabled_config_formatter.rb`, `cop/exclude_limit.rb` and
`cop/mixin/configurable_enforced_style.rb` in RuboCop 1.92.3.

The contract: the same `.rubocop_todo.yml` and `.rubocop.yml`, byte for byte
but for the timestamp, the same stdout, stderr and exit status.

## What a run does

1. Creates or empties `.rubocop_todo.yml` in the working directory.
2. Adds it to `inherit_from` in `.rubocop.yml`, or in the file given with
   `--config`, unless it is listed. This is text editing, not YAML: two regexps
   replace the existing entry, a new one goes after a leading `---`, and
   comments and layout stay. Prints "Added inheritance from ...".
3. Phase 1: runs `Layout/LineLength` alone, writes the todo file from it, keeps
   that text and loads the configuration again, so that cops that use the line
   length see the new `Max`. It is skipped, with a reason in yellow, for
   `--only`, `--auto-gen-only-exclude`, a disabled cop and a `Max` that is not
   the default.
4. Phase 2: runs all cops, writes the todo file and appends phase 1's text.
5. Exits 0 if no cop raised, whatever the offenses.

The formatter runs beside the user's own (`progress` by default). It can be
combined with `-a`, `-A`, `--only`, `--except` and plugins, not with `--diff`.
`--regenerate-todo` takes its options from the second line of the todo file,
which `src/cli/options.blood` does already.

## The todo file

A heading with the command and the options that matter, the timestamp unless
`--no-auto-gen-timestamp`, then an entry for each cop with offenses, by name,
without `Lint/Syntax`:

- Comments: the offense count, whether autocorrection is safe, the names of the
  cop's parameters in the order of the default configuration, and the values of
  its array parameters.
- One of these settings, the first that applies:
  1. `Max`, `Min` or `MinDigits` from the largest value a cop recorded, unless
     the user has set `Max` or passed `--no-exclude-limit`. With
     `--auto-gen-only-exclude` only above the exclude limit.
  2. `EnforcedStyle: other` when all code follows one other style, unless
     `--no-auto-gen-enforced-style`.
  3. `Exclude` with the files, after the ones the user's configuration has
     (with a warning) unless `inherit_mode` or `Preview` merges them.
  4. `Enabled: false` for more files than `--exclude-limit` (15).

## What cops have to record

This is most of the work. Offenses alone are not enough:

- **Limits (12 cops).** The metrics cops, `Layout/LineLength`,
  `Style/NumberedParametersLimit` and `Style/NumericLiterals` record a number
  for an offense, which they have at hand to build the message.
- **Styles (at most 41 cops).** They call `correct_style_detected` for code
  *without* an offense too, where ours return as early as they can. A cop's result is
  the intersection of the styles each place allows; an empty one means
  `Enabled: false` or `Exclude`. Of the 120 cops with an `EnforcedStyle` the
  others record nothing and get an `Exclude`.
- **Exceptions.** `PercentArray` cops also record sizes for `MinSize`.
  `Layout/SpaceBeforeBlockBraces` sets `EnforcedStyleForEmptyBraces` itself.
  `Style/NumericLiterals` gives up on some literals.
- **Where the call is matters.** Inside the block of `add_offense` it does not
  happen on a line where the cop is disabled, nor for a second offense at the
  same range. Outside it does.

## Design

- **A `Detected` value per cop and file**: nothing, a list of styles, "none
  fits", a limit, or a pair of sizes. `FileContext` gets a collector that is
  `None` in every other run, so a cop pays one test, and none where it returns
  before looking at correct code.
- **Merge by file order.** Intersection that keeps the first list's order is
  associative and "none fits" absorbs, so files can be inspected in parallel and
  merged in order. Upstream always runs this command on one core. The two
  exceptions depend on earlier files in more than that and need care.
- **Plugin cops.** The Ruby worker clears
  `DisabledConfigFormatter.config_to_allow_offenses`, `detected_styles` and the
  `ExcludeLimit` directory before each file and returns what the file added: a
  new optional field in the bridge protocol.
- **New files**: `src/runner/auto_gen_config.blood` (the phases and the edit of
  `.rubocop.yml`) and `src/formatter/disabled_config.blood`.

## Steps

1. The command, the edit of `.rubocop.yml`, the formatter with counts, comments,
   `Exclude` and `Enabled: false`, and every option. Useful by itself with
   `--no-auto-gen-enforced-style` once limits are in.
2. Limits.
3. The collector and the style cops, in batches.
4. The bridge.
5. `bench/difftest.rb --auto-gen-config`: compares both files, stdout and exit
   status on the corpus with its own and the default configuration, for each
   option, and on RuboCop's specs cop by cop. The specs of these cops check
   `config_to_allow_offenses`, and are the best source of edge cases.

A release should have all of 1 to 4: without 3 the file is valid but not
upstream's, and `--auto-gen-config` would quietly write another configuration
than RuboCop does.
