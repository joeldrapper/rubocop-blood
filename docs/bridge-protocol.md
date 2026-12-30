# Ruby bridge protocol

Status: **v8, not frozen.** Any change to anything on this page bumps the
version, and client and worker must agree on it exactly (see
[Versioning](#versioning)). v1 (milestone 2) added autocorrect: cop sets
registered with `autocorrect`, the inspect request's `others`, and the
response's `st`, `correctors` and `others` (see [Autocorrect](#autocorrect)).
v2 added the config document's `registry` (the run's cop selection and
options, see [Config document](#config-document)).
v3 added the `cops` request's `stdin`.
v4 added the `inspect` response's `crash` (see [Errors](#errors)).
v5 added the `config` request's `evict`.
v6 added the `cops` response's `crash` (a `RuboCop::Error` from config
validation ends the run).
v7 sends a corrector replacement that is not a String with its class
(see [Autocorrect](#autocorrect)).
v8 added the `inspect` and `parse` requests' `path_bytes`.

Cops that rubocop-blood does not implement run in RuboCop itself, in a pool of
long-lived Ruby worker processes (`ruby ruby/worker.rb`). The native process
talks to each worker over the worker's stdin and stdout. Workers start lazily,
only once a file needs a non-native cop, and live for the whole run.

The split of responsibilities:

| Native (client) | Ruby (worker) |
| --- | --- |
| finding files, config resolution, which cops are enabled for a file | building a `RuboCop::Config` from the resolved hash it is given |
| reading sources | parsing (`RuboCop::ProcessedSource`), running the requested cops through RuboCop's `Commissioner` (with their forces) |
| `rubocop:disable` / `rubocop:todo` handling, `Lint/RedundantCopDisableDirective` | returning offenses and corrections as data |
| merging and applying corrections, the autocorrect loop, writing files | returns each cop's corrector as data; never writes files, never reads disable comments (the client sends each file's disabled line ranges) |
| formatters, cop-name prefixes, exit status | |

## Framing

Every message is a **header**: one line of JSON (UTF-8, no raw newlines,
terminated by `\n`). A request header with `"len": N` is followed by exactly
**N raw bytes**, the payload: a file's source or a config document. The
payload is not escaped or encoded in any way, so a source in any encoding
(`# encoding: shift_jis`, invalid UTF-8) arrives byte for byte. Responses are
one header line and never have a payload.

Requests carry `"op"` and a client-chosen integer `"seq"`; the response
echoes `"seq"`. A worker handles one request at a time, in order, and answers
every request exactly once, so a client may pipeline requests; the reference
client sends one and waits.

For measurement only, a request may instead carry the source as a JSON string
in `"source"` (no `len`). It can't carry non-UTF-8 bytes, costs an escape and
an unescape, and is 4-6x slower from 64 KB up (echo round trip, 1 MB: 1.0 ms
binary vs 5.6 ms JSON; 8 MB: 9 ms vs 56 ms; at the median rails file size
both are ~47 µs), so binary is the format.

## Messages

### `hello` (worker -> client, unsolicited)

Sent once, as soon as RuboCop is loaded. Receiving it is "ready".

```json
{"op":"hello","protocol":3,"rubocop_version":"1.92.3","ruby_version":"3.3.6",
 "ruby_engine":"ruby","yjit":false,"pid":1234,"boot_us":431000}
```

`boot_us` is the worker's own time from the top of `worker.rb` to the hello
(mostly `require 'rubocop'`); it excludes starting the VM. The client must
refuse a worker whose `protocol` differs from its own.

### `config`: register a resolved config

```json
{"op":"config","seq":1,"config":1,"len":156000}
<payload: the config document>
```

`config` is a client-chosen id that later requests use; re-registering an id
replaces it. The payload is the config document (below). Response:
`{"ok":true,"seq":1,"t":{...}}`. Configs are ~150 KB, so they are sent once
per worker, never per file.

`evict` (optional) lists config ids the worker drops, with their cop sets,
before registering this one: `{"op":"config","seq":9,"config":40,"evict":[7],"len":...}`.
The client keeps each worker to its most recently used configs
(`RUBOCOP_BLOOD_WORKER_CONFIGS`, default 32), and registers an evicted
config again if it needs it later.

#### Config document

Produced by `ruby/dump_config.rb DIR` for the spike; milestone 1's native config
resolution will produce the same shape.

```json
{
  "rubocop_blood_config": 0,
  "rubocop_version": "1.92.3",
  "dir": "/path/to/project",
  "loaded_path": "/…/rubocop-1.92.3/config/default.yml",
  "pinned": {
    "base_dir_for_path_parameters": "/path/to/project",
    "target_ruby_version": 3.3,
    "parser_engine": "parser_prism",
    "target_rails_version": 8.2,
    "gem_versions_in_target": {"railties": "8.2.0.alpha", "...": "..."},
    "path_sourced_gems_in_target": ["..."]
  },
  "requires": [],
  "enabled_cops": ["Bundler/DuplicatedGem", "..."],
  "registry": {"names": ["Bundler/DuplicatedGem", "..."], "only": null, "safe": false,
               "disable_pending_cops": false, "enable_pending_cops": false, "preview": null},
  "config": { "AllCops": {"TargetRubyVersion": 3.3, "ParserEngine": "parser_prism", "...": "..."},
              "Style/StringLiterals": {"Enabled": true, "EnforcedStyle": "single_quotes", "...": "..."} }
}
```

- `config` is the fully resolved hash (`RuboCop::Config#to_h`: defaults,
  inheritance and the user's files merged; AllCops `Exclude` already absolute).
  `AllCops.TargetRubyVersion` and `AllCops.ParserEngine` are pinned to the
  values upstream resolves (`ParserEngine: default` is normalised, since its
  meaning depends on the Ruby version).
- `pinned` holds everything else the worker would otherwise derive from the
  filesystem: the directory Include/Exclude patterns are relative to, the
  lockfile's gem versions (`requires_gem`, `Lint/NameTypo`), the Rails version.
  The worker installs these on the `Config` and never looks for `.rubocop.yml`,
  `.ruby-version`, `Gemfile.lock` or gemspecs.
- `requires`: features to `require` (`ConfigLoader.loaded_features`), a
  relative one (`./x`, `../x`) already joined to its config file's directory
  as `FeatureLoader` does; `a-b` falls back to `a/b`.
- `plugins`: plugin names (`ConfigLoader.loaded_plugins`) or, for a bundled
  plugin, a RuboCop plugin mapping with its absolute `require_path` and
  `plugin_class_name`. The worker integrates them with
  `Plugin.integrate_plugins` so their cops register and their defaults join
  `ConfigLoader.default_configuration`, which cops read through
  `default_cop_config` (their settings are already merged into `config`).
- `enabled_cops`: what a plain `rubocop` run would mobilise
  (`Registry#enabled`). The client uses it for `--cop @enabled`; the worker
  ignores it.
- `registry` (optional): the run's cop selection, from which the worker
  builds `ProcessedSource#registry` as `Runner#mobilized_cop_classes(config)`
  does: `names`, the mobilized cops (after `--only`, `--except`,
  `StyleGuideCopsOnly`), and the options `Registry#enabled_cop_name?` and
  `Config#preview?` read: `only` (qualified, or `null`), `safe`,
  `disable_pending_cops`, `enable_pending_cops`, `preview` (`true`/`false`
  for `--preview`/`--no-preview`, `null` for neither; the cops get it too).
  `CommentConfig` takes the config-disabled cops from this registry (it
  matters where the worker reads directives itself, i.e. Markdown files),
  and `Lint/MissingCopEnableDirective` and `Style/HashLookupMethod` ask it
  whether another cop is enabled. Without it the worker uses every
  registered cop and no options.
- Values JSON can't express are tagged: `{"!sym": "name"}`,
  `{"!regexp": "source", "options": 0}`, `{"!float": "Infinity"}`, and
  `{"!hash": [[key, value], ...]}` for a hash with non-string keys. (The
  default config has all four: `Style/InverseMethods` uses symbols as keys and
  values, `Lint/MissingCopEnableDirective` an infinite `MaxRangeSize`, several
  cops regexps.)

### `cops`: register a cop set

```json
{"op":"cops","seq":2,"config":1,"set":1,"names":["Style/StringLiterals","Layout/LineLength"]}
```

Response: `{"ok":true,"seq":2,"unknown":[]}`; `unknown` lists names the
registry doesn't know (they are dropped from the set). Cop sets are per config
because cops are instantiated with their config. The worker instantiates the
cops once and validates their config (`validate_config`), like `Cop::Team`.

For an autocorrecting run the set carries the run's autocorrect options,
which the cops are instantiated with (`options[:autocorrect]`,
`:safe_autocorrect` for `-a`, `:autocorrect_all` for `-A`,
`:disable_uncorrectable`):

```json
{"op":"cops","seq":2,"config":1,"set":1,"names":["..."],
 "autocorrect":{"safe":true,"disable_uncorrectable":false}}
```

With `--stdin` the set carries `"stdin":true`: the cops get
`options[:stdin]`, set to each `inspect` request's source (upstream holds
the stdin source there and updates it after every correction pass;
`Lint/ScriptPermission` checks that the key is present).

### `inspect`: run cops on one file

```json
{"op":"inspect","seq":3,"path":"/abs/path/app/models/user.rb","config":1,"cops":1,
 "disabled":{"Style/For":[[3,9]],"Layout/LineLength":[[12,null]]},"len":5120}
<payload: the file's bytes>
```

- `path` is absolute (cops match Include/Exclude and some look at file names);
  it is not read. The client keeps the path as the user gave it for output.
- `path_bytes` (v8): present when the path is not valid UTF-8, which a JSON
  string cannot hold: the path's bytes as an array of integers. The worker
  uses them, as a UTF-8 string (as upstream's `Dir.glob` gives the path),
  instead of `path`, which is then lossy.
- The worker runs the cop set's cops that are relevant to the file, filtered
  the way `Team#roundup_relevant_cops` filters (per-cop Include/Exclude, target
  Ruby/Rails version support) but **not** by `Enabled`: the client already
  chose the cops.
- `disabled` (optional; added in v0 without a bump): the file's
  `CommentConfig#cop_disabled_line_ranges` as the client computed them from
  its directives and config, `{cop name: [[first, last], ...]}` with 1-based
  inclusive lines and `null` for an open end (`Float::INFINITY`), for every
  cop, not only the requested ones: cops ask about other cops' lines too
  (`Style/IfUnlessModifier` about `Layout/LineLength`). The worker answers
  the file's `comment_config.cop_enabled_at_lines?` (and so
  `cop_enabled_at_line?`) from them and runs cops without
  `ignore_disable_comments`, so `Base#enabled_line?` and `enabled_lines?`
  answer as upstream's do: an offense on a disabled line gets no correction,
  and a correction that stops at a disabled neighbour
  (`Style/CombinableLoops`) stops there. `cop_disabled_line_ranges` itself
  stays RuboCop's own analysis, because cops that inspect directives
  (`Style/DirectiveScope`, `Lint/MissingCopEnableDirective`) need its
  `DirectiveRange` objects. Absent, every line is enabled (the
  client sends none under `--ignore-disable-comments`). A Markdown document
  (rubocop-md) ignores it and uses RuboCop's own analysis of the Ruby made
  from it, since its directives are only known once that Ruby exists (see
  `processed`).

Response:

```json
{"ok":true,"seq":3,
 "offenses":[
   {"cop":"Style/StringLiterals","sev":"convention",
    "msg":"Prefer single-quoted strings when you don't need string interpolation or special symbols.",
    "b":39,"e":69,"correctable":true,
    "safe":true,"edits":[[39,69,"'active_support/benchmarkable'"]]}],
 "errors":[],
 "valid":true,
 "t":{"parse_us":812,"cops_us":2390,"convert_us":12,"ran":1,"total_us":3220}}
```

- `b`/`e`: the offense's range as **byte offsets into the payload**, half-open.
- `sev`: `info`, `refactor`, `convention`, `warning`, `error`, `fatal`.
- `msg`: the bare message, before `MessageAnnotator`: no `Cop/Name:`
  prefix, no `Details`, no style guide URLs. The client annotates every
  message (native cops' too) with the run's options (`-D`, `-E`, `-S`, the
  JSON formatter rule) and the config (`DisplayCopNames`, `ExtraDetails`,
  `DisplayStyleGuide`). A string when the message is plain UTF-8 text;
  otherwise (protocol 7) `{"b64": bytes, "enc": "ASCII-8BIT"|"UTF-8"|...,
  "cr": "7bit"|"valid"|"broken"}`: the exact bytes, the Ruby encoding and
  the coderange Ruby has cached for the string (`format` of a binary string
  flags the result 7-bit). A cop that quotes a `# encoding: binary` source
  gives such messages, and upstream's formatters print them or raise
  depending on all three (see `src/rstring.blood`).
- `global`: present (`true`) for an `add_global_offense` offense, which has
  no location (`b` = `e` = 0); formatters print no source line for it.
- `sev` already reflects the cop's `Severity` override.
- `correctable`: `Offense#correctable?` as RuboCop reports it without
  `--autocorrect`.
- `edits` (absent when the cop offers no correction, or its config says
  `AutoCorrect: false`): `[begin, end, replacement]` byte-range replacements,
  in the payload's byte offsets; `safe` is `Offense#correction_safe`. Edits of
  one offense never overlap one another; edits of different offenses may, and
  merging them (and `autocorrect_incompatible_with`) is the client's job.
  A replacement that is not valid UTF-8 (possible only for a
  `# encoding: binary` source) is sent scrubbed, with its exact bytes in a
  fourth element, base64 (`null` when the replacement is valid UTF-8 but
  the edit has a fifth element).
  A replacement that is not a String at all (a cop bug: `Lint/UselessTimes`
  passes an Array to `corrector.replace`) is sent as `[begin, end, "", null,
  json]`, where `json` is the object's `to_json`: upstream's JSON formatter
  prints the object, so the client prints that text verbatim. Such an edit
  cannot be applied (upstream raises when it tries).
  A String replacement that is not plain UTF-8 text (protocol 7) carries a
  sixth element, `{"enc": ..., "cr": ...}` as for `msg` (the fourth and
  fifth are `null` when they don't apply): `--format json` copies or
  rejects the replacement's bytes depending on that state.
- Offenses are not sorted. Offenses on lines `disabled` covers come back like
  the others, without edits (`Offense#status` `:disabled`); marking them
  disabled, and their justification, is the client's job.
- `valid`: `ProcessedSource#valid_syntax?` with the target Ruby's parser.
  When it is false upstream runs no cop but `Lint/Syntax` on the file, so
  the client drops its native cops' offenses for it.
- `processed` (only for a file a plugin turns into Ruby: rubocop-md's
  Markdown): `{"source": "...", "comments": [[b, e], ...]}`, the Ruby that
  was parsed (`buffer.source`) and `ProcessedSource#comments` as byte ranges
  into it (rubocop-md narrows a `<!-- # rubocop:... -->` line to the
  directive). Its lines are the file's lines. The client reads directives
  from these, as upstream does; offense positions are in the file's own
  bytes (rubocop-md's `range_for_original`).
- `errors`: exceptions cops raised, caught by the Commissioner, classified like
  `Team#process_errors`:
  `{"kind":"error"|"warning","cop":"Lint/Foo","line":12,"column":4,"class":"NoMethodError","message":"...","backtrace":[...]}`.
  The other cops' offenses are still returned.
- `t`: the worker's own time, in µs. `parse_us` is `ProcessedSource.new`
  (Prism/Parser plus the AST; token conversion is deferred and lands in
  `cops_us` if a cop needs tokens), `cops_us` is cop instantiation for the file
  plus the Commissioner, `convert_us` the offset conversion, `total_us`
  everything from having read the request to before writing the response.
  `ran` is the number of cops that were relevant to the file.

### Autocorrect

The worker never applies a correction. For a cop set registered with
`autocorrect`, `inspect` does what `Team#investigate_with_corrector` does
and returns the correctors for the client's single corrector to merge:

- The correcting cops (`autocorrect?`, or
  `skipped_unsafe_correction_with_disable_uncorrectable?`) run first. The
  other cops run only if none of them corrected anything (the client runs
  another pass otherwise, as upstream does) and the request does not say
  `"others":"skip"`. The client sends `skip` when its native cops already
  corrected something; the worker ignores it for a file with invalid syntax
  (the client drops native results for such files).
- Every offense has `"st"`, its `Offense#status`: `corrected`,
  `corrected_with_todo`, `uncorrected`, `unsupported` or `disabled`.
- `"others"`: whether the non-correcting cops ran.
- `"correctors"`: each cop's corrector (`Base#current_corrector`, the merge
  of its offenses' corrections), non-empty ones only, in the order the cops
  ran, with the class's `autocorrect_incompatible_with` when it has any:

```json
"correctors":[
  {"cop":"Style/StringLiterals","nodes":[[39,69,"","'x'",""]]},
  {"cop":"Layout/ExtraSpacing","incompatible":["Layout/RedundantLineBreak"],
   "nodes":[[5,9,"",null,"",[[6,7,"","",""]]]]}]
```

A corrector is sent as its action tree (Parser's `TreeRewriter::Action`),
not as replacements, because merging is where conflicts are decided and the
tree decides it (two insertions at one position combine, two different
replacements of one range clobber). `nodes` are the root's children, each
`[begin, end, insert_before, replacement, insert_after, children]` in
payload byte offsets; `replacement` is `null` for none and `children` is
left out when empty. Text that is not valid UTF-8 is `{"b64": "..."}`. A
replacement that is not a String (a cop bug: `corrector.replace(range,
:sym)`) is `{"class": "Symbol", "text": "..."}` (or `"b64"` for the text),
the text as Parser writes it (`[replacement].join`): the client applies it
to a Ruby file as that text, never takes it for an equal String
replacement when merging, and ends the run on a Markdown file, where
rubocop-md's `Document#corrected_source` raises `NoMethodError` on it. For
a Markdown file the text is left as the cop gave it (not mapped).

The client merges the cops' correctors (its native cops' and these) in team
order, skipping a cop incompatible with one already applied and dropping one
that clobbers (`Team#collate_corrections`), rewrites the source, and runs the
next pass on the result, until a pass corrects nothing. It writes the file
(or prints the `--stdin` source) itself.

### `parse`, `echo`, `shutdown`

- `parse` (`path`, `config`, payload): parse only, no cops. `{"ok":true,"valid":true,"t":{"parse_us":...}}`.
- `echo` (payload): no parse. `{"ok":true,"len":N}`. For measuring the framing.
- `shutdown`: the worker answers `{"ok":true}` and exits 0. EOF on stdin also
  makes it exit.

## Errors

- **A cop raises**: returned in `errors` of that file's response, as above.
- **A request fails** (unknown config or cop set id, a crash outside cops,
  `SystemStackError`, a `LoadError` from a cop's lazy load): the response is
  `{"ok":false,"seq":N,"error":{"class":...,"message":...,"backtrace":[...]}}`
  and the worker carries on with the next request.
- **An investigation raises past the Commissioner** (`StandardError`,
  `SyntaxError` or `LoadError` while parsing or investigating a file, e.g.
  rubocop-ast's traversal on a node it doesn't expect): upstream's run aborts
  there (`CLI#run` prints the error and exits 2), so the `inspect` response is
  `{"ok":false,"seq":N,"crash":true,"error":{"class":...,"message":...,"backtrace":[...]}}`,
  with the backtrace cut before the worker's own frames. The client ends the
  run the same way. The worker carries on with the next request.
- **The stream is unusable** (a header that isn't JSON, a short payload): the
  worker can't know where the next message starts, so it writes a line to
  stderr and exits with status 3. The client sees EOF, reports the file it was
  inspecting as failed, and starts a fresh worker for the remaining files.
- The worker's stdout is the protocol channel only: before loading RuboCop it
  moves its own `$stdout` (fd 1) to stderr and `$stdin` to `/dev/null`, so a
  cop that prints or reads can't corrupt the stream. Worker stderr is passed
  through to the client's stderr.
- Not handled in v0: a cop that never returns. The client has no per-request
  timeout yet; it would have to kill the worker and report the file.

## Offsets

RuboCop's ranges (`Parser::Source::Range#begin_pos`) are **character** offsets
into `buffer.source`, which is the file after two transformations:

1. a magic comment (`# encoding: shift_jis`, `# -*- coding: latin-1 -*-`)
   makes Parser transcode the source to UTF-8 (a BOM means UTF-8; `binary` /
   `ascii-8bit` keeps bytes as characters);
2. every `\r\n` becomes `\n` (a lone `\r` stays).

The worker converts every offset (offense ranges and edit ranges) back to a
**byte offset into the payload as sent**:

- Fast path: a payload that is ASCII and has no `\r` maps unchanged.
- Otherwise by line: lines are the same in both views (only `\n` ends a line,
  and CRLF only loses its CR), and a line's first *k* characters are the same
  characters in the original encoding as in the transcoded text. So a position
  decomposes into (line, character column) in the buffer, and maps to the
  payload's byte offset of that line plus the byte length of the line's first
  *k* characters, decoded in the file's encoding. A position at the end of a
  CRLF line (on the `\n` of the normalised text) maps to the `\r`; a range
  that covers the line break covers both bytes.
- A position past the end of the buffer (upstream ranges can end there:
  `Layout/EndOfLine` builds a range from a raw CRLF line's
  length, or `Layout/LineLength` from tab-expanded widths) maps to the
  payload's length plus the overflow in characters, so the client can count
  `length`, `last_line` and `last_column` as upstream does.
- A source RuboCop can't decode (invalid UTF-8) has no buffer; its only
  offense is `Lint/Syntax` at 0...0.

`ruby/test_offsets.rb CONFIG.json` checks this on CRLF, multi-byte UTF-8, BOM,
ISO-8859-1, Shift_JIS (with and without CRLF), binary and invalid UTF-8
sources: for every offense the payload bytes in `b...e`, decoded as Parser
would, are exactly upstream's range text, and applying the edits to the raw
bytes gives exactly upstream's corrected text (except non-ASCII replacements
into a non-UTF-8 source, the first gap below).

How the client applies corrections: upstream rewrites the buffer's source,
so a corrected file comes out as UTF-8 (a Shift_JIS file keeps its magic
comment and becomes UTF-8) with every CRLF turned into LF. The client does
the same: the unchanged runs between replacements are converted the way
Parser's buffer has them (`SourceFile::buffer_bytes`), and replacements,
which are buffer text already, are written as they are.

Known gaps, for the client side:
- `rn.source.LineIndex` (used for the JSON output's lines and columns)
  counts UTF-8 characters in raw bytes, so its `length`/`last_column` are off
  for ranges that span a CRLF, and its columns are off for non-UTF-8 files.
  The byte offsets themselves are right.

## Versioning

`protocol` is a single integer. Until it is frozen the protocol is unstable: any
change to a message, field, framing or semantics bumps it, there is no
negotiation, and a client refuses a worker with a different number (they ship
together: `worker.rb` lives in this repository). Once frozen, additive changes
(new optional fields, new ops) will keep the number and be advertised in
`hello`, and anything else will bump it.

## Lifecycle and caching

- A worker is spawned when a pool thread gets its first file and is kept for
  the run; `--workers N` starts at most N (never more than there are files).
  Files are handed out one at a time from a shared queue.
- Per worker, `config` and `cops` are sent once (again only after an
  eviction); per file only the path, the ids and the bytes.
- What the worker caches per (config, cop set): the `Config` (and its
  per-cop config memo), the cop classes, one set of instances with validated
  config. What it can't cache: instances across files. Like `Team#be_ready`, it
  calls `Cop::Base#ready` between files, which returns a **fresh instance**
  unless the cop declares `support_multiple_source?` (no core cop does), and
  the Commissioner and forces are rebuilt per file, as `Team` does.
