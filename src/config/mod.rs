//! Configuration resolution: a port of RuboCop 1.92.3's ConfigLoader,
//! ConfigLoaderResolver, ConfigFinder, ConfigStore, Config, ConfigValidator,
//! ConfigObsoletion, TargetRuby, PathUtil and FileFinder.
//!
//! Rust resolves every configuration itself. Ruby (`ruby/config_helper.rb`,
//! one process per store) is started only for what needs it: ERB with Ruby
//! code in it, `inherit_gem` (locating the gem), `require`, `plugins`, and
//! `--require`/`--plugin`. A default or plain configuration never starts it.

// The runner (integration) is the consumer of most of this API.
#![allow(dead_code, unused_imports)]

pub mod bridge;
#[allow(clippy::module_inception)]
mod config;
mod context;
mod error;
pub mod fnmatch;
mod helper;
mod libyaml;
mod loader;
mod lockfile;
mod obsoletion;
pub mod pathutil;
pub mod regex;
mod registry;
mod target_ruby;
mod validator;
pub mod value;
mod version;
pub mod yaml;

#[cfg(test)]
mod difftest;
#[cfg(test)]
mod fixture_tests;

pub use config::{Config, CopConfig, CopFilter, PathPatterns, RegistryOptions};
pub use context::{Color, ConfigOptions, OutputSink, RubyCommand, Stream};
pub use error::{ConfigError, ConfigErrorKind};
pub use loader::{CliLoad, ConfigStore};
pub use registry::{Badge, Registry};
pub use target_ruby::TargetRuby;
pub use value::{Hash, Value};
