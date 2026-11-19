//! `RuboCop::Version` and `CLI::Command::Version` (`-v`, `-V`).
//!
//! TODO(-V without Ruby): the verbose line names versions that live on the
//! Ruby side: the `parser` gem, Prism (the gem upstream loads, not our
//! `ruby-prism` crate), `rubocop-ast`, and `RUBY_ENGINE`, `RUBY_VERSION`,
//! `RUBY_PLATFORM`. To print it without starting Ruby, either record them
//! at build time (a build script running `ruby -e` against the pinned gem
//! set), or have the bridge cache them in its handshake and store them with
//! the result cache, refreshing when `ruby -v` or the gem lockfile changes.
//! Extension versions (`  - rubocop-rspec 3.x`) come from the loaded
//! plugins' `about.version` and `RuboCop::<Ext>::Version::STRING`, which
//! needs the config's plugin list plus the same kind of cache.

use super::options::Options;

/// `RuboCop::Version::STRING`.
pub const STRING: &str = "1.92.3";

/// `MINIMUM_PARSABLE_PRISM_VERSION`.
const MINIMUM_PARSABLE_PRISM_VERSION: f64 = 3.3;

/// Ruby-side facts that `-V` reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RubyRuntime {
    /// `Parser::VERSION`, e.g. `3.3.14.0`.
    pub parser_version: String,
    /// `Prism::VERSION`, e.g. `2.1.0`.
    pub prism_version: String,
    /// `RuboCop::AST::Version::STRING`, e.g. `1.53.0`.
    pub rubocop_ast_version: String,
    /// `RUBY_ENGINE`, e.g. `ruby`.
    pub ruby_engine: String,
    /// `RUBY_VERSION`, e.g. `3.3.6`.
    pub ruby_version: String,
    /// `RUBY_PLATFORM`, e.g. `x86_64-linux`.
    pub ruby_platform: String,
}

/// Config-side facts that `-V` reports, for the working directory.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct VersionContext {
    /// The config's target Ruby version (`TargetRuby#version`), e.g. 2.7.
    pub target_ruby_version: f64,
    /// `AllCops: ParserEngine` as written in the *project's* config file
    /// (`ConfigLoader.load_yaml_configuration`), if any.
    pub parser_engine: Option<String>,
    /// `AllCops: UseProjectIndex` and the index library available.
    pub rubydex: bool,
    /// A RuboCop server is running for this project.
    pub server_running: bool,
    /// `"<name> <version>"` for each loaded extension, in upstream's order
    /// (plugins, then legacy `require`d features, sorted).
    pub extensions: Vec<String>,
}

/// Ruby's `Float#to_s` for the version numbers configs use.
fn float_to_s(f: f64) -> String {
    format!("{f:?}")
}

/// `RuboCop::Version.verbose(env:)`. Without extensions this has no
/// trailing newline (`puts` adds one); with them it ends in one.
pub fn verbose(rt: &RubyRuntime, ctx: &VersionContext) -> String {
    let trv = float_to_s(ctx.target_ruby_version);
    let parser = if ctx.target_ruby_version >= MINIMUM_PARSABLE_PRISM_VERSION {
        let engine = ctx
            .parser_engine
            .as_deref()
            .map(|e| format!(", {e}"))
            .unwrap_or_default();
        format!(
            "Parser {}, Prism {}{engine}",
            rt.parser_version, rt.prism_version
        )
    } else {
        format!("Parser {}", rt.parser_version)
    };
    let line = format!(
        "{STRING} (using {parser}, rubocop-ast {}, analyzing as Ruby {trv}, running on {} {}){}{} [{}]",
        rt.rubocop_ast_version,
        rt.ruby_engine,
        rt.ruby_version,
        if ctx.rubydex { " +Rubydex" } else { "" },
        if ctx.server_running { " +server" } else { "" },
        rt.ruby_platform,
    );
    if ctx.extensions.is_empty() {
        line
    } else {
        let ext: Vec<String> = ctx.extensions.iter().map(|e| format!("  - {e}")).collect();
        format!("{line}\n{}\n", ext.join("\n"))
    }
}

/// Ruby's `puts`.
fn puts(s: &str) -> String {
    if s.ends_with('\n') {
        s.to_string()
    } else {
        format!("{s}\n")
    }
}

/// What `CLI::Command::Version#run` prints on stdout. `verbose_text` is
/// only called for `-V`.
pub fn command_output(opts: &Options, verbose_text: impl FnOnce() -> String) -> String {
    let mut out = String::new();
    if opts.version {
        out.push_str(&puts(STRING));
    }
    if opts.verbose_version {
        out.push_str(&puts(&verbose_text()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rt() -> RubyRuntime {
        RubyRuntime {
            parser_version: "3.3.14.0".into(),
            prism_version: "2.1.0".into(),
            rubocop_ast_version: "1.53.0".into(),
            ruby_engine: "ruby".into(),
            ruby_version: "3.3.6".into(),
            ruby_platform: "x86_64-linux".into(),
        }
    }

    #[test]
    fn verbose_lines() {
        let mut ctx = VersionContext {
            target_ruby_version: 2.7,
            ..Default::default()
        };
        assert_eq!(
            verbose(&rt(), &ctx),
            "1.92.3 (using Parser 3.3.14.0, rubocop-ast 1.53.0, analyzing as Ruby 2.7, running on ruby 3.3.6) [x86_64-linux]"
        );
        ctx.target_ruby_version = 3.4;
        ctx.parser_engine = Some("parser_prism".into());
        ctx.server_running = true;
        ctx.extensions = vec!["rubocop-rspec 3.6.0".into()];
        assert_eq!(
            verbose(&rt(), &ctx),
            "1.92.3 (using Parser 3.3.14.0, Prism 2.1.0, parser_prism, rubocop-ast 1.53.0, analyzing as Ruby 3.4, running on ruby 3.3.6) +server [x86_64-linux]\n  - rubocop-rspec 3.6.0\n"
        );
    }
}
