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

The first three parts of the version are RuboCop's: rubocop-blood 1.92.3.0 does
what RuboCop 1.92.3 does.

## Plugins and your own cops

You can use all 52 cops from rubocop-performance 1.27.0 without installing
that gem. Load the plugin as usual in `.rubocop.yml`.

```yaml
plugins:
  - rubocop-performance
```

A `Performance` section or an individual cop section such as
`Performance/Size` also loads the plugin. Its usual defaults apply.
All 52 bundled cops [run in Blood](src/cops/performance/). If your Ruby
environment already includes rubocop-performance, that gem takes
precedence and its cops run in Ruby.

Other plugins such as rubocop-rails and rubocop-rspec, and cops you wrote
yourself, run in Ruby on the real RuboCop, next to the compiled ones.
They take the time they always took, so a project with many of them gains
less. With its own configuration, Discourse takes 8.1 s instead of 13.7 s.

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
