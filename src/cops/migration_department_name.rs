//! `Migration/DepartmentName`, on the comment list.
//!
//! Upstream (rubocop 1.92.3) looks at every comment whose text matches
//! `\A(# *rubocop *: *((dis|en)able|todo) +)(.*)` and scans the rest with
//! `/[^,]+|\W+/`. Each piece, stripped (`String#strip`: ASCII whitespace and
//! NUL), is fine when it has a non-word character (`\W` is ASCII-only, so
//! anything non-ASCII), contains `all` anywhere (the unanchored
//! `[A-Za-z]+/[A-Za-z]+|all`), or is a registered department name
//! (`Registry.global.department?`); otherwise it is an offense. The scan
//! stops after the first piece (stripped or not) holding a character outside
//! `[A-Za-z/, ]`.
//!
//! Quirks reproduced: the offense starts where the *unstripped* piece starts
//! and is as long as the stripped one, so a leading tab shifts the range
//! (`\tAbcSize` reports `\tAbcSiz`), and a whitespace-only first piece gives
//! an empty range. Only ASCII is ever inside a reported range, and pieces
//! are cut at ASCII bytes, so byte offsets equal upstream's character
//! offsets relative to the comment.
//!
//! Correction (the block runs whenever the offense's line is enabled, with or
//! without autocorrect): `Registry.global.qualified_cop_name(name, nil,
//! warn: false)` (badge camel-casing, namespace correction on); when that has
//! no `/`, the first `ConfigObsoletion.legacy_cop_names` entry whose second
//! `/` part equals the name; with neither, `replace(range, nil)` leaves the
//! corrector empty, so the offense is not correctable. A bare name in more
//! than one department (`SelfAssignment`) raises `AmbiguousCopName` from the
//! block: the cop error is recorded (no line, as `on_new_investigation`
//! errors have none) and the investigation stops there, keeping the earlier
//! offenses. The registry and obsoletion rules are the run's (plugins
//! included), read from the configuration's globals.

use crate::config::{Config, CopConfig, Registry};
use crate::offense::{Edit, Offense, Severity};
use std::sync::Arc;

pub const COP_NAME: &str = "Migration/DepartmentName";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DepartmentName),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (corpus + spec mini corpus), fixtures \
            (plain/-a/-A, default/plugin configs) for disable/enable/todo, bare/wrongly-qualified/renamed/removed/unknown/\
            plugin names, departments, all, comma/space/tab lists, -- reasons, trailing and multiple directives, strings/\
            heredocs/=begin/__END__, CRLF, latin-1 and invalid bytes, disabled offense lines, AmbiguousCopName cop error",
};

const MSG: &str = "Department name is missing.";

pub struct DepartmentName;

impl super::NativeCop for DepartmentName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let globals = config.ctx.globals();
        Ok(Box::new(Cfg {
            registry: globals.registry.clone(),
            legacy: globals
                .obsoletion
                .legacy_cop_names()
                .map(str::to_string)
                .collect(),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg {
    registry: Arc<Registry>,
    /// `ConfigObsoletion.legacy_cop_names`, in order.
    legacy: Vec<String>,
}

/// `\W`: anything but ASCII `[A-Za-z0-9_]` (non-ASCII bytes included).
fn non_word(b: u8) -> bool {
    !(b.is_ascii_alphanumeric() || b == b'_')
}

/// What `String#strip` removes.
fn strip_byte(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | 0)
}

/// The length of `# *rubocop *: *((dis|en)able|todo) +` at the start of
/// `t`, if it matches.
fn header_len(t: &[u8]) -> Option<usize> {
    let spaces = |i: usize| i + t[i..].iter().take_while(|&&b| b == b' ').count();
    if t.first() != Some(&b'#') {
        return None;
    }
    let mut i = spaces(1);
    i += t[i..].starts_with(b"rubocop").then_some(7)?;
    i = spaces(i);
    i += (t.get(i) == Some(&b':')).then_some(1)?;
    i = spaces(i);
    let rest = &t[i..];
    i += if rest.starts_with(b"disable") {
        7
    } else if rest.starts_with(b"enable") {
        6
    } else if rest.starts_with(b"todo") {
        4
    } else {
        return None;
    };
    if t.get(i) != Some(&b' ') {
        return None;
    }
    Some(spaces(i))
}

impl Cfg {
    /// `valid_content_token?` for a stripped piece.
    fn valid(&self, token: &[u8]) -> bool {
        token.iter().any(|&b| non_word(b))
            || token.windows(3).any(|w| w == b"all")
            || std::str::from_utf8(token).is_ok_and(|s| self.registry.is_department(s))
    }

    /// The correction's replacement: `Ok(None)` for an empty corrector,
    /// `Err` with `AmbiguousCopName`'s message.
    fn qualify(&self, name: &str) -> Result<Option<String>, String> {
        let q = self
            .registry
            .qualified_cop_name(name, "", None, true)
            .map_err(|e| e.0)?;
        if q.contains('/') {
            return Ok(Some(q));
        }
        Ok(self
            .legacy
            .iter()
            .find(|l| {
                l.split('/')
                    .nth(1)
                    .is_some_and(|p| !p.is_empty() && p == name)
            })
            .cloned())
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let raw = &file.source.raw;
        let mut offenses = vec![];
        for comment in crate::directives::comments(file.parse) {
            let text = comment.text(raw);
            let Some(header) = header_len(text) else {
                continue;
            };
            let rest = &text[header..];
            let mut pos = 0;
            while pos < rest.len() {
                // `/[^,]+|\W+/`
                let len = if rest[pos] != b',' {
                    rest[pos..].iter().take_while(|&&b| b != b',').count()
                } else {
                    rest[pos..].iter().take_while(|&&b| non_word(b)).count()
                };
                let name = &rest[pos..pos + len];
                let lead = name.iter().take_while(|&&b| strip_byte(b)).count();
                let trail = name[lead..]
                    .iter()
                    .rev()
                    .take_while(|&&b| strip_byte(b))
                    .count();
                let trimmed = &name[lead..name.len() - trail];
                if !self.valid(trimmed) {
                    let begin = comment.begin + header + pos;
                    let end = begin + trimmed.len();
                    let mut o = Offense {
                        cop_name: COP_NAME.to_string(),
                        severity: Severity::Convention,
                        message: MSG.to_string(),
                        begin,
                        end,
                        ..Offense::default()
                    };
                    if file.enabled_lines(COP_NAME, begin, end) {
                        // Only ASCII bytes are in the range (see the module docs).
                        let cop_name = String::from_utf8_lossy(&raw[begin..end]);
                        match self.qualify(&cop_name) {
                            Ok(Some(replacement)) => {
                                o.correctable = true;
                                o.edits.push(Edit {
                                    begin,
                                    end,
                                    replacement: replacement.into_bytes(),
                                    replacement_json: None,
                                });
                            }
                            Ok(None) => {}
                            Err(message) => {
                                file.cop_error(super::CopError {
                                    cop: COP_NAME,
                                    line: None,
                                    column: None,
                                    class: "RuboCop::Cop::AmbiguousCopName".into(),
                                    message,
                                });
                                return offenses;
                            }
                        }
                    }
                    offenses.push(o);
                }
                if name
                    .iter()
                    .any(|&b| !(b.is_ascii_alphabetic() || matches!(b, b'/' | b',' | b' ')))
                {
                    break;
                }
                pos += len;
            }
        }
        offenses
    }
}
