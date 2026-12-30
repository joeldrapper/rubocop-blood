# rubocop-blood

[RuboCop](https://github.com/rubocop/rubocop), compiled. The same cops,
configuration, offenses and corrections, in a fraction of the time.

| Project | RuboCop | rubocop-blood |
|---|---:|---:|
| Discourse | 30.5 s | 0.85 s |
| Rails | 10.1 s | 0.38 s |
| Mastodon | 4.8 s | 0.29 s |
| Sinatra | 1.2 s | 0.22 s |

<sub>Default configuration on a 16-core Apple Silicon Mac. RuboCop 1.92.3 ran with `--parallel` and an empty cache. rubocop-blood has no cache: every run is this fast. Installed as a gem it takes about 0.05 s more, to start Ruby.</sub>

## Getting started

```sh
gem install rubocop-blood
```

or in your `Gemfile`:

```ruby
gem "rubocop-blood", require: false
```

Then run `rubocop-blood` where you would run `rubocop`:

```sh
rubocop-blood                  # check the project
rubocop-blood -a               # and correct what is safe to correct
rubocop-blood app/models       # check a directory
rubocop-blood --only Style     # check with some of the cops
```

It reads the `.rubocop.yml` you have. There is nothing to set up, and you can go
back to `rubocop` at any time: it is installed too.

You need Ruby 4.0 or later and macOS 14.4 or later (Apple Silicon or Intel) or
Linux (x86-64 or ARM). The program comes compiled, so there is nothing to build.
The code you check can be for an older Ruby, as with RuboCop.

## Does it do what RuboCop does?

That is the point: RuboCop 1.92.3's output is the specification. Checking Rails,
Mastodon, Discourse, rubocop-rspec and Sinatra gives the same offenses as RuboCop,
more than 700,000 of them, and `-a` and `-A` leave the same files. The few
known differences are listed in [DIVERGENCES.md](DIVERGENCES.md).

The first three parts of the version identify the matching RuboCop release.
The fourth counts rubocop-blood revisions, so rubocop-blood 1.92.3.1 still
targets RuboCop 1.92.3.

## Plugins and your own cops

Keep your existing `.rubocop.yml`. RuboCop runs your custom cops and plugins
such as rubocop-rails and rubocop-rspec in Ruby alongside the compiled cops.
When possible, workers fork from the process that loaded your plugins. With
the pinned Prism parser, workers also wait until a cop asks for tokens before
building the token list. Each run checks the files again, so a custom cop can
use information from outside the file.

On Rails (about 3,600 files), a full check took 1.6 s with one custom cop and
2.3 s with rubocop-rails, rubocop-performance and rubocop-rspec together. Both
figures are medians of seven runs of the compiled CLI on a 16-core Mac,
including startup. Set `RUBOCOP_BLOOD_STATS=1` to see how much time your
project spends in Ruby.

The gem includes a [shared AST extension](docs/development.md#shared-ast-extension).
Compatible workers automatically reuse the native parse tree to build the
Ruby objects that cops expect. If the extension can't load or can't translate
the whole file, RuboCop parses it as usual.

### A quick local check

Use `--native-only` (or `--native`) to skip checks that need a Ruby worker.
Keep the full command in CI.

```sh
rubocop-blood --native-only    # local, partial check
rubocop-blood                  # full check, including Ruby cops
```

This option is specific to rubocop-blood. It still loads your configuration
and plugins, which can run Ruby code.
If it cannot verify syntax, it warns on stderr and runs other native checks
where possible. Autocorrect leaves those files untouched. As with `--only`,
it leaves disable comments alone because a skipped cop may need them.
The exit status only covers the checks that ran.

## Not supported yet

- `--auto-gen-config` and `--regenerate-todo`
- `--diff`, `--show-cops`, `--show-docs-url` and `--explain`
- the server, `--lsp` and `--mcp`

Use `rubocop` for these.

## Thanks

The cops, their messages and the default configuration are the work of
[RuboCop's authors and contributors](https://github.com/rubocop/rubocop/graphs/contributors).
rubocop-blood ports them to [Blood](https://github.com/anomalyco/blood), and depends
on RuboCop to run plugins. It is a separate project: please report problems with
`rubocop-blood` here, not to RuboCop. For what each cop does, see
[RuboCop's documentation](https://docs.rubocop.org).

It also builds on [Prism](https://github.com/ruby/prism),
[Oniguruma](https://github.com/kkos/oniguruma) and
[libyaml](https://github.com/yaml/libyaml). Their licences are in
[THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md); rubocop-blood itself is under the
[MIT licence](LICENSE).

To work on rubocop-blood itself, start with [docs/development.md](docs/development.md).
