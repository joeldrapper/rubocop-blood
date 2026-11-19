//! Errors from configuration loading, carrying upstream's message text.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConfigErrorKind {
    /// `RuboCop::ConfigNotFoundError`.
    NotFound,
    /// `RuboCop::ValidationError`.
    Validation,
    /// `RuboCop::Cop::AmbiguousCopName`.
    AmbiguousCopName,
    /// A YAML syntax error or a value Psych refuses to load.
    Yaml,
    /// Something this port does not do yet (remote `inherit_from`).
    Unsupported,
    /// Any other exception upstream would raise, by Ruby class name
    /// (also errors the Ruby helper reports).
    Other(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigError {
    pub kind: ConfigErrorKind,
    pub message: String,
}

impl ConfigError {
    pub fn validation(message: impl Into<String>) -> ConfigError {
        ConfigError {
            kind: ConfigErrorKind::Validation,
            message: message.into(),
        }
    }

    pub fn not_found(message: impl Into<String>) -> ConfigError {
        ConfigError {
            kind: ConfigErrorKind::NotFound,
            message: message.into(),
        }
    }

    pub fn other(class: &str, message: impl Into<String>) -> ConfigError {
        ConfigError {
            kind: ConfigErrorKind::Other(class.to_string()),
            message: message.into(),
        }
    }

    /// The Ruby exception class upstream raises.
    pub fn class_name(&self) -> &str {
        match &self.kind {
            ConfigErrorKind::NotFound => "RuboCop::ConfigNotFoundError",
            ConfigErrorKind::Validation => "RuboCop::ValidationError",
            ConfigErrorKind::AmbiguousCopName => "RuboCop::Cop::AmbiguousCopName",
            ConfigErrorKind::Yaml => "Psych::Exception",
            ConfigErrorKind::Unsupported => "NotImplementedError",
            ConfigErrorKind::Other(c) => c,
        }
    }
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ConfigError {}
