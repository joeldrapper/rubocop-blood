# Lint/Syntax for TargetRubyVersion below 3.3

2026-11-19, RuboCop 1.92.3, Prism 2.1.0. Spike risk 1, measured.

Upstream parses targets below 3.3 with the Parser gem's grammar for that
version, and targets 3.3 and up with Prism's translation layer. With no
version file the target is 2.7. Prism's oldest grammar is 3.3.

## Measurements (default-config corpus copies, `--only Lint/Syntax`)

| Repo | Files | Inferred target: Lint/Syntax files | Forced 2.7: Lint/Syntax files (offenses) |
|---|---:|---:|---:|
| rails | 3,597 | 0 | 105 (584) |
| mastodon | 3,391 | 0 | 234 (679) |
| discourse | 13,578 | 0 | 2,358 (11,751) |
| sinatra | 162 | 0 | 0 |
| rubocop-rspec | 299 | 0 | 0 |

Prism rejects 4 files that upstream accepts at the inferred target (top-level
`yield` in `.builder`/`.rabl` templates in rails and sinatra).

When the Parser gem rejects newer syntax it does not report one error per
construct: it reports a cascade from its error recovery, ~5 offenses per file
on average, 26 distinct messages, mostly `unexpected token tCOMMA` /
`tRPAREN` / `kEND` / `tEQL` / `$end`. That output is a property of Parser's
LALR grammar for the target version; it cannot be reproduced from Prism's AST.

## Consequences for a fully native run

1. *Which files are syntax errors* can be decided natively: a version gate on
   Prism's AST for the finite list of constructs added in 2.8-3.3 (endless
   methods, hash shorthand, anonymous block/rest forwarding, `=>`/`in`
   one-line patterns, `it`, …), verified on the corpus to flag exactly the
   files upstream flags. This matters most, because upstream runs no other
   cop on such a file.
2. *The Lint/Syntax offenses themselves* (messages, count, positions) can only
   come from the Parser gem, i.e. from Ruby.
3. Files Prism rejects but Parser accepts (rare: 4 of 21k) can only be
   inspected by Ruby.

## Options

- **A. Bridge for syntax-error files only.** Native gate flags the file; it
  and any Prism-rejected file go to a Ruby worker (Lint/Syntax only, or all
  cops for Prism-rejected files). Zero divergences. Ruby starts only in
  projects that have such files, which breaks "no Ruby with default config"
  for a default-config project whose code is newer than its target.
- **B. Never Ruby.** Native gate plus one Lint/Syntax offense per flagged
  construct with our own message. Accept a logged divergence in Lint/Syntax
  messages and counts; Prism-rejected files report Prism's error.

## Implementation (2026-12-21, option A)

`src/runner/old_syntax.blood` decides targets 2.7 to 3.2. A file skips the
bridge when Prism parses it cleanly at Ruby 3.3 (UTF-8 source, no other
encoding named by a magic comment, no plugin loaded), its tree uses no
construct newer than the target (endless methods, `=>`, find patterns and
`def f(a, ...)` need 3.0; hash shorthand, `&` forwarding, pinned
expressions, bare one-line patterns, `def f ...` and endless commands need
3.1; `*`/`**` forwarding and `_1 -x`-style arguments need 3.2), nothing the
Parser gem rejects in every version (`def ({}).f`, `Foo::Bar {}`,
`a.b (x;)`, `def f = not x`, `\U` and non-Unicode `\u` escapes, control
characters after `\c`/`\M-`, a regexp interpolating only literals), and
no regexp or symbol the runner's `RegexpCheck` doubts. Every other file
goes to a Ruby worker as before. Targets 2.0 to 2.6 are not decided: those grammars also
differ in lexer states, not only in constructs.

Checked against upstream's own `ProcessedSource#valid_syntax?` at each of
2.7, 3.0, 3.1 and 3.2, with no file upstream rejects let through: the
default-config corpus (21,027 files), the spec corpus (46,946), Ruby 3.3's
standard library and installed gems (5,055) and the 958 code snippets of
the Parser gem's `test_parser.rb`. Up to about 2% of the files the Parser gem
accepts still go to the bridge.
