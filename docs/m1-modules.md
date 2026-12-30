# Milestone 1 module contract

> Written when the project was in Rust, and kept as a record: the signatures
> below are the Rust ones. The Blood modules have the same names and jobs.

Milestone 1 is built in parallel by several workers, each owning a disjoint
set of files, then integrated by the lead into one runner (`src/runner.rs`,
`src/main.rs`). This page is the contract between them. Upstream behaviour
is RuboCop **1.92.3** (installed gem:
`$(gem contents rubocop -v 1.92.3 | head -1 | xargs dirname)`, i.e.
`/opt/rbenv/versions/3.3.6/lib/ruby/gems/3.3.0/gems/rubocop-1.92.3`). Run it
as `rubocop _1.92.3_ …`.

General rules for every module:

- Byte offsets into the file's raw bytes internally; lines are 0-based
  internally, 1-based only in output.
- Port upstream's logic, including its quirks. If upstream has a bug,
  reproduce it and note it in the module's doc comment ("upstream quirk").
- No panics on user input: return errors as values with upstream's message
  text.
- Unit tests beside the code; differential checks against `rubocop _1.92.3_`
  on small inputs and on corpus subsets (`/home/user/corpus/src/<repo>` and
  `/home/user/corpus/default/<repo>`; repos: rails, mastodon, discourse,
  sinatra, rubocop-rspec). The machine has 4 cores shared by several workers:
  no full-corpus runs, keep subsets to a few hundred files.
- You may add `mod x;` to `src/main.rs` and dependencies to `Cargo.toml`;
  anything else outside your files belongs to someone else.

## `source` (src/source.rs) and `offense` (src/offense.rs)

```rust
pub struct SourceFile { pub path: PathBuf, pub raw: Vec<u8>, /* encoding, line index … */ }
impl SourceFile {
    pub fn read(path: &Path) -> io::Result<SourceFile>;
    pub fn from_bytes(path: PathBuf, raw: Vec<u8>) -> SourceFile;
    pub fn line_index(&self) -> &LineIndex;      // RuboCop line/column convention
    pub fn line_text(&self, line0: usize) -> Cow<str>;  // UTF-8, as upstream shows it
}
impl LineIndex {
    pub fn line_of(&self, byte: usize) -> usize;          // 0-based
    pub fn line_start(&self, line0: usize) -> usize;
    pub fn line_col(&self, byte: usize) -> (usize, usize);  // (1-based line, 0-based char col)
    pub fn char_len(&self, begin: usize, end: usize) -> usize;
    pub fn line_count(&self) -> usize;
}
```

`Offense` keeps its existing fields (`cop_name`, `severity`, `message`,
`begin`, `end`, `correctable`, `edits`); fields may be added.

## `formatter` (src/formatter/)

```rust
pub trait Formatter {
    fn started(&mut self, target_files: &[PathBuf]) -> io::Result<()>;
    fn file_started(&mut self, path: &Path) -> io::Result<()>;
    fn file_finished(&mut self, path: &Path, source: &SourceFile, offenses: &[Offense]) -> io::Result<()>;
    fn finished(&mut self, inspected_files: &[PathBuf]) -> io::Result<()>;
}
```

The runner calls these in target-file order (it buffers parallel results).
Offenses arrive filtered (no disabled ones) and sorted as upstream sorts them.

## `config` (src/config/) and `discovery` (src/discovery.rs)

```rust
pub struct ConfigStore;      // like RuboCop::ConfigStore: one Config per directory, cached
impl ConfigStore {
    pub fn new(opts: ConfigOptions) -> Result<ConfigStore, ConfigError>;  // -c, --force-default-config, cwd …
    pub fn for_file(&self, path: &Path) -> Result<Arc<Config>, ConfigError>;
    pub fn for_dir(&self, dir: &Path) -> Result<Arc<Config>, ConfigError>;
    pub fn for_pwd(&self) -> Result<Arc<Config>, ConfigError>;
}
impl Config {
    pub fn cop_names(&self) -> impl Iterator<Item = &str>;   // every known cop, config order
    pub fn department_names(&self) -> …;
    pub fn for_cop(&self, cop: &str) -> Option<&CopConfig>;  // resolved params
    pub fn cop_enabled(&self, cop: &str, opts: &RegistryOptions) -> bool;  // Registry#enabled? (pending, NewCops, --only, --safe)
    pub fn cop_relevant_file(&self, cop: &str, path: &Path) -> bool;      // Cop::Base#relevant_file?/excluded_file?
    pub fn target_ruby_version(&self) -> f64;  pub fn target_rails_version(&self) -> Option<f64>;
    pub fn file_to_include(&self, path: &Path) -> bool;  pub fn file_to_exclude(&self, path: &Path) -> bool;
    pub fn bridge_document(&self) -> Vec<u8>;   // what ruby/dump_config.rb printed; ruby/worker.rb must accept it
}
pub fn find_target_files(store: &ConfigStore, args: &[PathBuf], opts: &DiscoveryOptions) -> Result<Vec<PathBuf>, …>;
```

## `directives` (src/directives/)

```rust
pub struct Comment { pub begin: usize, pub end: usize }   // byte range of one comment, Parser's comment list
pub fn comments(parse: &ruby_prism::ParseResult) -> Vec<Comment>;
pub trait CopRegistry {   // implemented by config::Config at integration
    fn cop_exists(&self, name: &str) -> bool;
    fn department_exists(&self, name: &str) -> bool;
    fn qualified_cop_name(&self, name: &str) -> String;  // as Registry#qualified_cop_name
    fn cops_in_department(&self, dept: &str) -> Vec<&str>;
}
pub struct CommentConfig;   // RuboCop::CommentConfig + DirectiveComment
impl CommentConfig {
    pub fn new(src: &SourceFile, comments: &[Comment], registry: &dyn CopRegistry) -> CommentConfig;
    pub fn cop_enabled_at_line(&self, cop: &str, line0: usize) -> bool;
    pub fn cop_opted_in(&self, cop: &str) -> bool;
}
// Lint/RedundantCopDisableDirective, run after all cops (upstream Runner#add_redundant_disables)
pub fn redundant_disables(…all offenses incl. disabled ones…) -> Vec<Offense>;
```

## `cli` (src/cli/)

```rust
pub struct Options { … every rubocop 1.92.3 flag … }
pub fn parse(args: &[OsString]) -> Result<Options, CliExit>;  // CliExit: text to print, stream, exit code
```
