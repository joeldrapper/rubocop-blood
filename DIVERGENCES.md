# Divergences

Intentional or accepted behavioural differences from upstream RuboCop (the
pinned version in `DECISIONS.md`). Every entry needs a reason and Joel's
sign-off. A diff that is not listed here is a bug.

Upstream bugs are reproduced, not fixed; they are listed under
"Upstream bugs reproduced" so nobody "fixes" them by accident.

## Accepted divergences

- **No Ruby backtrace for a native cop's reproduced error under `-d`.**
  When a native cop reproduces an upstream exception (`FileContext::cop_error`,
  e.g. `Layout/EmptyLineBetweenDefs` with no newline after the first def),
  the error line, summary and exit status match upstream, but `-d` prints
  the exception without upstream's Ruby backtrace: those frames are
  upstream's own source paths and line numbers, which the native cop does
  not run.
  Signed off by Joel, 2026-11-19 ("Accept the -d gap").

- **No project index.** With `AllCops: UseProjectIndex` and the `rubydex`
  gem installed, upstream builds a project-wide index that changes what
  several Lint cops report. rubocop-native always behaves as upstream does
  without `rubydex` and prints the same warning. No corpus repo has
  `rubydex`. Accepted for now, until the index-aware Lint cops go native
  (then port the index). Signed off by Joel, 2026-11-19 ("Accept for now").

- **Regexp Unicode tables are 16.0, Ruby 3.3.6's are 15.0.** Regexps from
  config (`AllowedPatterns`, `Include` regexps, ...) and from upstream cops'
  source run on Oniguruma 6.9.10 (`src/config/regex.blood`), whose property
  tables are Unicode 16.0. About 5k code points assigned in Unicode 15.1 and
  16.0 (e.g. U+0897 ARABIC PEPET, CJK Extension I) match `[[:alpha:]]`,
  `[[:word:]]`, `\b`, `\p{...}` or case folding there and not in Ruby. No
  corpus file contains one. Hand-written checks use `src/unicode`, which is
  generated from Ruby 3.3.6 and matches exactly. The alternative is
  regenerating the vendored tables from Ruby. Signed off by Joel,
  2026-11-19 ("log it").

- **A crash's backtrace stops at the Commissioner.** When a bridged cop's
  investigation raises out of `Commissioner#investigate` (e.g. rubocop-ast's
  traversal on `begin; else; end` under `TargetRubyVersion: 2.5`), upstream
  aborts the run: `CLI#run` prints the message and the whole backtrace and
  exits 2. rubocop-native does the same, with the same stdout and exit
  status, but the backtrace it prints ends at the Commissioner frame.
  Upstream's remaining frames (`Team`, `Runner`, `CLI`, `exe/rubocop` and the
  binstub) belong to code the native runner replaces, and their paths depend
  on how RuboCop was installed.
  Signed off by Joel, 2026-11-21 ("Accept the shorter backtrace").

- **Lint/ShadowedException: constants loaded by an autoload in an earlier
  file.** Upstream resolves rescued class names with `Kernel.const_get` in its
  own long-lived process, so an autoload triggered by an earlier rescue (e.g.
  `Bundler` loading thor) makes constants such as `Bundler::Thor::Error`
  visible to later files in the same run. The native cop's constant table
  models every autoload from RuboCop's boot state, so it misses constants that
  exist only through such a side effect. Repro: in one file, a rescue that
  triggers the Bundler autoload, then `rescue Bundler::Thor::Error, Object`:
  upstream flags it, native doesn't.
  Signed off by Joel, 2026-11-21 ("Ship it, I don't care how").
- **Lint/ShadowedException: whole-run aborts become a cop error.** Upstream
  does not rescue `LoadError` (`rescue Digest::Foo`, via `Digest.const_missing`)
  or `SystemExit` (`rescue Prism::Translation::RubyParser`) raised while
  resolving a rescued constant, so its whole run dies. The native cop reports a
  cop error for that file and carries on.
  Signed off by Joel, 2026-11-21 ("Ship it, I don't care how").

- **Files nested too deeply for Ruby's stack.** Upstream dies with
  "stack level too deep"; so do we, at about the depth where Ruby 3.4.13 does
  with its default stack, and without the backtrace. Where upstream stops
  earlier (1,000 nested `begin`s), we report offenses. The exact depth depends
  on the machine's stack.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

- **System errors.** The message and the exit status are upstream's, with these
  exceptions, mostly because no Ruby runs at that point:
  - Ruby's backtraces are not printed, but for the frames of a file loaded with
    `-r`, `require:` or `plugins:`. An unreadable `Gemfile.lock` lacks the
    `file:line` before the message.
  - An unmatched quote in `.rubocop` or `RUBOCOP_OPTS` is worded as in Ruby
    3.3.6, and a failed `chmod` names the reference Ruby and platform.
  - `-r bad.rb --bogus` reports the option, not the file.
  - The warning about a cache that can't be written names the directory without
    its checksum part, and is not given when there are such directories already.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

- **`--auto-gen-config` is not supported yet**
  ([#484](https://github.com/joeldrapper/rubocop-native/issues/484)): it is a project of
  its own, specified in `docs/auto-gen-config.md`.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

- **The `C` locale and names that are not ASCII.** Upstream aborts when it is
  given arguments in a directory with such a name, inspects `é.rb` twice for
  `rubocop . é.rb`, and with json 3 raises when `--format json` reports such a
  file's name. We inspect it, once, and print the report. ISO-8859-1 locales
  differ too. Crashing or repeating a file helps nobody.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

- **`alias :a %s()` for Ruby 2.7** is a syntax error upstream only. Real code
  does not have it.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

- **`Style/RedundantFormat` on binary strings follows Ruby 3.3.** On Ruby 3.4
  upstream's cop raises `Encoding::CompatibilityError` for some `format` calls
  in a binary source, or with a `__FILE__` that is not ASCII in the `C` locale.
  On the reference Ruby 3.3.6 it does not, and neither do we.
  Signed off by Joel, 2026-12-30 ("Yep, I accept them").

## Upstream bugs reproduced

- **Lint/ShadowedException depends on what the process has loaded.** It
  resolves rescued constants with `Kernel.const_get` at run time, so
  `rescue Timeout::Error, RuntimeError` is an offense only once `timeout`
  is loaded. That is true of upstream's parallel run (the default) and not
  of a serial one (`--cache false`, one file). The worker loads `timeout`
  as the default run does (discourse, default config).
- **Duplicate offenses collapse to the first.** `Runner` returns
  `offenses.uniq`, and `Offense#==` ignores where an offense ends, so of
  `Style/MultilineBlockChain`'s offenses for one chain (same start,
  different ends) only the first is reported. rubocop-native does the same.
- **A non-string correction replacement.** `Lint/UselessTimes` passes an
  Array to `corrector.replace` for `1.times(&:something)`, and
  upstream's `--format json` prints the object as the edit's `replacement`
  (`["something"]`); applying it raises. The worker sends the object's JSON
  and the formatter prints it verbatim; the edit is never applied. Upstream
  prints a String instead (`"[:something]"`, `Array#to_s`) when the offense
  comes from its result cache, which `CachedData` serializes with `to_s`;
  rubocop-native has no result cache yet, so it matches upstream's fresh
  (and the harness's cold-cache) runs. The result cache has to reproduce the
  `to_s` form.
- **Style/ConditionalAssignment drops the leading `::` of a nested absolute
  constant.** For `::A::B = 1` in every branch, `lhs_for_casgn` calls
  `const_name` on the namespace `(const (cbase) :A)`, which returns `"A"`,
  so the correction assigns `A::B = if ...` (a possibly different constant).
  The native cop builds the same correction.
- **Layout/MultilineMethodCallIndentation shifts `=begin`/`=end` lines in a
  block body.** `correct_block` corrects each block line as its own range,
  so `AlignmentCorrector`'s document-comment guard never sees the whole
  comment, and an indenting correction moves `=begin` off column 0 (the
  comment stops being one). The native cop makes the same edits.
- **Layout/EndAlignment and a UTF-8 BOM on the first line.** The
  keyword and variable corrections build their indentation from the raw
  column, which counts the BOM, so they misalign `end` by one and
  `rubocop -a` stops with an infinite-loop error. Under `start_of_line`,
  a construct on the first line is compared from byte 0, so a correctly
  placed `end` is flagged and the message quotes the BOM. The native cop
  does the same.
- **Layout/DotPosition leaves a blank line for a lone `&.`.**
  `removed_dot_range` removes the operator's whole line only when the
  stripped line is `'.'`, so moving a `&.` that sits alone on its line
  removes just the `&.` and leaves its indentation and newline behind.
  The native cop makes the same edit.
