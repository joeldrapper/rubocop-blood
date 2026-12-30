# Project index (`AllCops: UseProjectIndex`)

> Written before the project moved to Blood. Its plan to use the `rubydex`
> crate needs revisiting (DECISIONS.md, 2026-12-30).

Status: research and proposal, 2026-11-19. Nothing here is implemented yet.
Pinned target: RuboCop 1.92.3 (see `DECISIONS.md`).

## Summary

- **rubydex is a Rust library.** The `rubydex` gem is a thin Ruby wrapper over
  the `rubydex-sys` C FFI crate, which wraps the `rubydex` crate. All three
  live in [Shopify/rubydex](https://github.com/Shopify/rubydex), are MIT
  licensed, and ship in lockstep (0.4.4 for gem and both crates, 2026-10-28).
  The gem's native platform builds contain the compiled Rust.
- **The crate is usable directly.** A scratch binary depending on
  `rubydex = "=0.4.4"` and our `ruby-prism = "2.1.0"` builds, shares one
  `ruby-prism` (rubydex asks for `^2.0.0`), and its `Graph` is `Send + Sync`.
  Two costs: it needs Rust 1.99.1 (we build with 1.97), and it adds 62 crates
  to our tree, including `clap`, `cypher-parser`, `ruby-rbs-sys` (a C build of
  RBS), `toml`, and `url` with ICU. That makes it a heavyweight dependency, so
  adding it is Joel's decision.
- **The index is opt-in and off by default** (`UseProjectIndex: false`). The
  release gate is measured with default config, so the index is not on the
  critical path to release. It matters for drop-in fidelity for projects that
  turn it on.
- **17 cops consult the index**, 8 of them enabled by default. For those 8 the
  index only adds or removes cross-file cases; with the index off they behave
  file-locally, which is what milestone 3 ports.
- **Recommendation:** port milestone 3 cops file-locally; route index-aware
  cops to the bridge when a project enables the index; later, build the index
  natively with the `rubydex` crate, pinned to an exact version, and port the
  index paths cop by cop. Details and the decisions needed are below.

## What upstream does

`AllCops` has two keys (`config/default.yml`):

| Key | Default | Effect |
| --- | --- | --- |
| `UseProjectIndex` | `false` | Build a `Rubydex::Graph` before inspecting and hand it to every cop. |
| `ProjectIndexIncludesGems` | `false` | Also index `lib/**/*.rb` of every gem in the bundle (`Bundler.load.specs`). No effect outside Bundler. |

The flow (`lib/rubocop/runner.rb`, `lib/rubocop/project_index_loader.rb`):

1. `Runner#run` finds target files, then calls `build_project_index` before
   inspecting anything.
2. The index is enabled only if `UseProjectIndex` is true in the config for
   the working directory **and** `require 'rubydex'` succeeds on Ruby >= 3.2.
   Otherwise RuboCop prints a yellow warning once and carries on file-locally.
   The gem is not a RuboCop dependency, so a project only gets the index if it
   has `rubydex` in its bundle (or installed globally when not using Bundler).
3. The indexed files are always the whole project, not just the targets:
   `find_target_files([base_dir_for_path_parameters])` unioned with the
   targets, minus `.rbs` files, plus bundled gem sources when
   `ProjectIndexIncludesGems` is on, sorted. This keeps offenses the same for a
   single-file run and a full run.
4. `Rubydex::Graph.new`, `index_all(paths)`, `resolve`. A build error warns
   and continues without an index.
5. Every cop in every team gets `cop.project_index = graph`. Cops treat
   `nil` as "no index". With `--parallel`, the graph is built in the parent
   before forking (parallel is turned off on Windows when the index is on).
6. `ProjectIndexHelp#external_dependency_checksum` adds a SHA1 over every
   indexed file to the result cache key, so a change in any file invalidates
   cached results for index-aware cops.
7. The LSP server builds the index once and drops it on file changes
   (`reset_project_index`); it does not update incrementally.

Shared helpers live in `lib/rubocop/cop/mixin/project_index_help.rb` and
`lib/rubocop/cop/mixin/indexed_method_arity.rb`: resolving a constant node
through its lexical nesting (`resolve_constant_in_index`), finding a
namespace's singleton class (`Foo::<Foo>`), "is the whole ancestry resolved"
(no unresolved superclass or mixin reference), "does an ancestor define this
method" (`overrides_inherited_method?`), definitions in other files sorted by
path and line, and reducing a method signature to `[min, max, has_keywords]`.

## Cops that use the index

Enabled by default (on the release gate's list; the index path adds or
suppresses offenses only when the index is on):

| Cop | What the index changes |
| --- | --- |
| `Lint/DuplicateMethods` | Also reports a method whose other definition is in another file (`Foo#bar()` definitions, `AllowedCrossFilePaths`). |
| `Lint/MissingSuper` | Skips a constructor offense when the whole ancestry resolves and no ancestor defines `initialize`. |
| `Lint/InheritException` | Also reports indirect inheritance from `Exception` through project classes (no autocorrect). |
| `Style/Documentation` | Skips a reopened class or module when another definition site has a doc comment. |
| `Style/MissingRespondToMissing` | Accepts `respond_to_missing?` defined in another definition of the same namespace. |
| `Style/ClassAndModuleChildren` | Resolves whether the outer parent is a class or a module; skips compacting when it is not defined elsewhere. |
| `Naming/AccessorMethodName` | Skips methods that override an ancestor's method. |
| `Naming/PredicatePrefix` | Same as `AccessorMethodName`. |

Pending:

| Cop | What the index changes |
| --- | --- |
| `Lint/ConstantReassignment` | Also reports reassignment whose earlier definition is in another file. |
| `Lint/ArgumentMismatch` | Index-only. Arity check for `Foo.bar(...)` against the indexed signature. |
| `Lint/SuperArgumentMismatch` | Index-only. Arity check for `super(...)` against the overridden method. |
| `Lint/DeprecatedReference` | Index-only. Reports references to constants and methods whose definitions have a YARD `@deprecated` comment. |
| `Lint/NameTypo` | Index-only. Suggests a similarly named constant or method for unknown names on resolvable receivers. |
| `Style/RedundantConstantBase` | Also reports `::Foo` inside a namespace when nothing in the nesting shadows `Foo`. |

Disabled by default:

| Cop | What the index changes |
| --- | --- |
| `Lint/UnusedPrivateMethod` | Index-only. Uses `method_references` across the project. |
| `Lint/ConstantResolution` | Reports only constants that resolve differently through the nesting than fully qualified. |
| `Style/StaticClass` | Skips classes that have subclasses anywhere in the project. |

The Rubydex API surface these use: `Graph#[]` (lookup by fully qualified
name, such as `Foo::Bar`, `Foo#bar()`, `Foo::<Foo>`), `resolve_constant(name,
nesting)`, `documents`, `method_references`; on declarations `name`,
`ancestors`, `descendants`, `member`, `find_member`, `definitions`, `owner`;
on definitions `location`, `comments`, `superclass`, `mixins`, `signatures`.

## Measurements

Scratch binary on the cloud box (4 cores), `rubydex` 0.4.4 crate, release
build without the `jemalloc` feature, `collect_file_paths` + `index_files` +
`Resolver::resolve`, warm file cache:

| Repo | Files | Index | Index + resolve | Gem (`index_all` + `resolve`) |
| --- | ---: | ---: | ---: | ---: |
| rails | 3,509 | 0.25 s | 0.69 to 0.79 s | 0.61 s |
| mastodon | 3,372 | 0.10 s | 0.16 s | 0.17 s |
| discourse | 13,533 | 1.00 s | 1.43 to 1.47 s | not run |

The crate is already multi-threaded (per-file local graphs merged as they
arrive). The gem being slightly faster on rails is probably its `jemalloc`
build; not verified. For scale, our release budget for the whole bench corpus
is 5.4 s, so a project that opts in pays the same fixed index cost upstream
does, which narrows its speedup but does not touch the release gate.

## Proposal

### Phase A: now, alongside milestone 3 (no new dependency)

1. **Port index-aware cops file-locally.** Milestone 3 ports the 8 default
   cops above with the "no index" behaviour, which is exactly what upstream
   does with default config. Each such native cop is flagged
   `uses_project_index` in the cop registry.
2. **Detect "upstream would have an index".** If `UseProjectIndex` is true in
   the working-directory config, decide availability exactly as upstream
   does: by running `require 'rubydex'` (and the Ruby >= 3.2 check) in the
   Ruby environment the bridge workers run in. Workers inherit our
   environment (`RUBYOPT`, `BUNDLE_GEMFILE`, `GEM_PATH`), so under
   `bundle exec` they see the project's bundle, as upstream would. A
   `Gemfile.lock` entry is not a substitute: outside `bundle exec` a locked
   gem may be missing from the active `GEM_PATH`, and an unlocked global
   install may still load. The worker reports the result (and
   `Rubydex::VERSION`) when it handles the `index` op below. This starts
   Ruby only for projects that opted in, so the release gate is unaffected.
   If unavailable, print upstream's warning text and run file-locally.
3. **Bridge the index-aware cops when the index is available.** Every cop
   flagged `uses_project_index` runs in the bridge for that run, even if it is
   native, and the workers get an index. Each worker builds its own
   `Rubydex::Graph` with the user's gem from the file list Rust computed (the
   rule in step 3 of "What upstream does"), once per run, at boot. Workers
   build in parallel, so wall time grows by about one index build; memory grows
   by one graph per worker. This needs a bridge protocol addition: a new
   `index` op, sent once per worker before the first `inspect`, carrying the
   sorted path list (see `docs/bridge-protocol.md`; the protocol is v0 and
   not frozen yet). It should go in before the protocol is frozen at the end
   of milestone 1, or come to Joel as a protocol change after.
4. **Result cache:** when we add the cache (milestone 5), index-aware cops
   include a digest of every indexed file in their key, as upstream does.

This gives zero diffs for opted-in projects without porting any index logic,
and keeps default-config runs free of Ruby. It also retires the "No project
index" entry in `DIVERGENCES.md`, which Joel accepted on 2026-11-19 as a
stopgap.

### Phase B: after release (milestone 5), native index

1. **Build the graph in Rust** with the `rubydex` crate, pinned to an exact
   version (`=0.4.4` today) that is recorded in `DECISIONS.md` next to the
   RuboCop pin and upgraded only deliberately. Start it on its own threads as
   soon as discovery finishes, and run cops that don't use the index while it
   builds; only index-aware cops wait for it.
2. **Expose it to native cops** as `Option<&ProjectIndex>` on the cop context.
   `ProjectIndex` wraps the graph and ports the `ProjectIndexHelp` and
   `IndexedMethodArity` helpers, calling the crate the same way `rubydex-sys`
   does so results match the gem (for example `resolve_constant` goes through
   `name_from_nesting_names` and `Resolver::resolve_constant`). Lexical nesting
   comes from Prism ancestors at the call site.
3. **Concurrency.** Lookups are `&Graph`, but constant resolution needs
   `&mut Graph` because it temporarily interns the queried names. Wrap the
   graph in an `RwLock` (write lock only for `resolve_constant`) and memoize
   `(name, nesting) -> declaration` per run. These cops are a small share of
   run time, so contention should be low; measure before doing more.
4. **Port index paths cop by cop**, in cost order, verified against the bridge
   with the index on (the differential harness runs the corpus with
   `UseProjectIndex: true` and `rubydex` installed). A cop drops its bridge
   routing once its index path is verified.
5. **Availability and version.** Upstream uses whichever `rubydex` its Ruby
   process can load, and results can change between 0.x releases (RuboCop's
   own Gemfile excludes 0.4.3 for a `Lint/DeprecatedReference` bug). The
   native path still needs the same answer, so it runs one small probe in
   the workers' Ruby environment (`require 'rubydex'`, print
   `Rubydex::VERSION`); once the result cache exists, the answer can be
   cached keyed on that environment and the lockfile. If the loadable version
   differs from our pinned crate, route index-aware cops to the bridge
   instead of using the native index. This keeps fidelity at the price of
   speed for those projects.
6. **`ProjectIndexIncludesGems`.** Gem source paths come from
   `Bundler.load.specs`. Rather than reimplement Bundler's path resolution,
   ask Ruby once per run (`bundle list --paths` or an equivalent one-liner)
   when this option is on, or keep those projects on the bridge.

### Alternatives considered

- **Write our own index.** Rejected. Rubydex's resolution logic is about
  2,100 lines with about 6,000 lines of tests, and the cops' behaviour is
  defined by what Rubydex resolves. A reimplementation would be a permanent
  source of diffs.
- **Use `rubydex-sys` or the gem from Rust.** No benefit over the plain crate,
  which is what both wrap.
- **Trim the crate's dependencies.** `clap` and `cypher-parser` only serve its
  CLI and query language, and the RBS indexer is unused by RuboCop (it drops
  `.rbs` files). A small upstream PR to Shopify/rubydex making those optional
  cargo features would cut most of the 62 crates. Worth proposing when Phase B
  starts; until then we could vendor with a patch.

## Decisions needed from Joel

1. ~~Add the `rubydex` crate~~ Decided by Joel, 2026-11-19: yes, pinned to an
   exact version, when Phase B starts (see `DECISIONS.md`).
2. **Bridge protocol:** add an `index` op for Phase A before the
   milestone 1 protocol freeze. Recommended.
3. **Version mismatch policy:** bridge when the project's loadable `rubydex`
   differs from our pinned crate (recommended), versus always using our pinned
   version and logging a divergence.

None of these block milestone 2 or 3.
