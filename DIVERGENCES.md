# Divergences

Intentional or accepted behavioural differences from upstream RuboCop (the
pinned version in `DECISIONS.md`). Every entry needs a reason and Joel's
sign-off. A diff that is not listed here is a bug.

Upstream bugs are reproduced, not fixed; they are listed under
"Upstream bugs reproduced" so nobody "fixes" them by accident.

## Accepted divergences

None.

## Proposed (awaiting sign-off)

Found by the differential harness in milestone 1 (`bench/difftest.rb`). The
real-world corpus has no diffs; these come from the spec-suite corpus
(`docs/spec-corpus.md`) or are known gaps with no corpus diff.

1. **Ranges that end past the end of the buffer report a shorter `length`.**
   Upstream `Layout/EndOfLine` builds its range from the raw line
   (`"x=0\r\n".length`) over the CRLF-normalised buffer, and
   `Layout/LineLength` with tabs from the tab-expanded width, so the range
   ends past the buffer's end. The JSON `length` is `end_pos - begin_pos`
   with that overflow (5 for `x=0\r\n`); the worker maps positions onto the
   file's bytes, which clamps them (4). 7 offenses in the core spec suite,
   none in the real-world corpus. Proposal: fix rather than accept. The
   worker sends the overflow past the last byte, and the formatters compute
   `length`/`last_column` from it as Parser does. This is the source-position
   module's job (step 1).
2. **Correction edits that depend on a directive-disabled offense.** The
   worker runs cops with `ignore_disable_comments`, so a cop whose correction
   of one offense depends on whether an earlier offense was corrected
   (`Style/CombinableLoops` next to `# rubocop:disable Style/CombinableLoops`)
   builds different edits (`" end"` vs `"}"`, 4 offenses in the core spec
   suite). Offenses are identical; only `--format json`'s `correction`
   differs. Proposal: send the worker the disabled line ranges per cop for
   the file, so `Base#enabled_line?` sees what upstream's does (protocol
   addition). Needed before autocorrect (milestone 2) anyway.
3. **A non-string correction replacement.** `Lint/UselessTimes` passes an
   array to `corrector.replace` in one spec case; upstream's JSON prints it
   (`["something"]`) and the bridge turns it into `""`. One offense in the
   core spec suite. Proposal: accept. Applying that correction raises
   upstream; reproducing an `Array#to_s`-shaped replacement buys nothing.
4. **No project index.** With `AllCops: UseProjectIndex` and the `rubydex`
   gem installed, upstream builds a project-wide index that changes what
   several Lint cops report. rubocop-native always behaves as upstream does
   without `rubydex` and prints the same warning. No corpus repo has
   `rubydex`. Proposal: accept for milestone 1; port the index when those
   cops go native.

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
